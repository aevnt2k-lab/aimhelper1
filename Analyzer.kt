package com.example.aimhelper

import android.graphics.Color
import java.nio.ByteBuffer
import kotlin.math.PI
import kotlin.math.abs
import kotlin.math.atan2
import kotlin.math.ceil
import kotlin.math.cos
import kotlin.math.floor
import kotlin.math.hypot
import kotlin.math.max
import kotlin.math.min
import kotlin.math.roundToInt
import kotlin.math.sin
import kotlin.math.sqrt

// kind: 0 = cue ball path, 1 = object ball path, 2 = potted, 3 = blocked
class Seg(val x1: Float, val y1: Float, val x2: Float, val y2: Float, val kind: Int)
class Circ(val x: Float, val y: Float, val r: Float, val kind: Int)
class Result(val w: Int, val h: Int, val segs: List<Seg>, val circs: List<Circ>, val status: String)
class Cand(val x: Float, val y: Float, val sc: Float)
class Hit(val t: Float, val idx: Int)

object Analyzer {
    // Pocket capture size in ball radii. Raise if pots are missed, lower if too generous.
    private const val CORNER_K = 2.0f
    private const val SIDE_K = 1.5f

    // Draws what the app detects (orange circles = balls, cyan = cue ball). Set false when tuned.
    private const val DEBUG = true

    private val hsv = FloatArray(3)

    private var lastGood: Result? = null
    private var lastGoodTime = 0L
    private var smValid = false
    private var smDx = 0f
    private var smDy = 0f
    private var smCx = 0f
    private var smCy = 0f
    private var smTime = 0L

    private fun axisT(p: Float, d: Float, lo: Float, hi: Float): Float {
        return if (d > 1e-6f) (hi - p) / d else if (d < -1e-6f) (lo - p) / d else Float.MAX_VALUE
    }

    private fun hitBall(
        px: Float, py: Float, dx: Float, dy: Float,
        bx: FloatArray, by: FloatArray, skip: Int, dd: Float
    ): Hit? {
        var bt = Float.MAX_VALUE
        var bi = -1
        for (i in bx.indices) {
            if (i == skip) continue
            val fx = px - bx[i]
            val fy = py - by[i]
            val b = fx * dx + fy * dy
            val c = fx * fx + fy * fy - dd * dd
            val disc = b * b - c
            if (disc < 0f) continue
            val t = -b - sqrt(disc)
            if (t > 0.01f && t < bt) {
                bt = t
                bi = i
            }
        }
        return if (bi >= 0) Hit(bt, bi) else null
    }

    // A ball goes in if its centre line passes close to a pocket centre and
    // the cushion hit point is near that pocket.
    private fun pocketHit(
        ox: Float, oy: Float, dx: Float, dy: Float, tw: Float, tLimit: Float,
        pk: Array<FloatArray>, pr: FloatArray, wr: Float
    ): Int {
        var best = -1
        var bt = Float.MAX_VALUE
        val wx = ox + dx * tw
        val wy = oy + dy * tw
        for (i in pk.indices) {
            val tf = (pk[i][0] - ox) * dx + (pk[i][1] - oy) * dy
            if (tf <= 0f || tf >= tLimit) continue
            val qx = ox + dx * tf
            val qy = oy + dy * tf
            if (hypot(pk[i][0] - qx, pk[i][1] - qy) < pr[i] &&
                hypot(pk[i][0] - wx, pk[i][1] - wy) < wr && tf < bt
            ) {
                bt = tf
                best = i
            }
        }
        return best
    }

    // Keeps the last good result for a moment if one frame fails, so lines don't flicker.
    fun analyze(buf: ByteBuffer, W: Int, H: Int, rowStride: Int, pixStride: Int): Result {
        val t0 = System.nanoTime()
        val r = analyzeRaw(buf, W, H, rowStride, pixStride)
        val ms = (System.nanoTime() - t0) / 1000000L
        val now = System.currentTimeMillis()
        if (r.status.startsWith("OK")) {
            val out = Result(r.w, r.h, r.segs, r.circs, r.status + " " + ms + "ms")
            lastGood = out
            lastGoodTime = now
            return out
        }
        val g = lastGood
        if (g != null && now - lastGoodTime < 600L && g.w == r.w && g.h == r.h) {
            return Result(g.w, g.h, g.segs, g.circs, "hold: " + r.status)
        }
        return Result(r.w, r.h, r.segs, r.circs, r.status + " " + ms + "ms")
    }

    private fun analyzeRaw(buf: ByteBuffer, W: Int, H: Int, rowStride: Int, pixStride: Int): Result {
        val s = max(1, (W + 999) / 1000)
        val pw = W / s
        val ph = H / s
        fun empty(msg: String) = Result(pw, ph, emptyList(), emptyList(), msg)
        if (pw < 100 || ph < 100) return empty("Screen too small")

        fun loadHsv(x: Int, y: Int) {
            val o = (y * s) * rowStride + (x * s) * pixStride
            Color.RGBToHSV(
                buf.get(o).toInt() and 0xFF,
                buf.get(o + 1).toInt() and 0xFF,
                buf.get(o + 2).toInt() and 0xFF,
                hsv
            )
        }
        fun hd(a: Float, b: Int): Float {
            val d = abs(a - b)
            return if (d > 180f) 360f - d else d
        }

        // ---- 1. find the cloth colour (most common saturated hue in the centre)
        val x0 = pw * 3 / 10
        val x1 = pw * 7 / 10
        val y0 = ph * 3 / 10
        val y1 = ph * 7 / 10
        val hueHist = FloatArray(360)
        for (y in y0 until y1) for (x in x0 until x1) {
            loadHsv(x, y)
            if (hsv[1] >= 0.3f && hsv[2] >= 0.25f) {
                hueHist[hsv[0].toInt() % 360] += 1f
            }
        }
        var bestH = 0
        var bestSum = 0f
        for (h in 0 until 360) {
            var sum = 0f
            for (d in -8..8) sum += hueHist[(h + d + 360) % 360]
            if (sum > bestSum) {
                bestSum = sum
                bestH = h
            }
        }
        if (bestSum < 200f) return empty("Table not found")
        var sSum = 0f
        var sCnt = 0
        for (y in y0 until y1) for (x in x0 until x1) {
            loadHsv(x, y)
            if (hsv[1] >= 0.3f && hsv[2] >= 0.25f && hd(hsv[0], bestH) <= 15f) {
                sSum += hsv[1]
                sCnt++
            }
        }
        val s0 = if (sCnt > 0) sSum / sCnt else 0.5f

        // ---- 2. masks: cloth, white-ish (cue ball), pure white (aim line)
        val cloth = BooleanArray(pw * ph)
        val white = BooleanArray(pw * ph)
        val pure = BooleanArray(pw * ph)
        val colCnt = IntArray(pw)
        val rowCnt = IntArray(ph)
        for (y in 0 until ph) {
            for (x in 0 until pw) {
                loadHsv(x, y)
                val i = y * pw + x
                val v = hsv[2]
                val sat = hsv[1]
                if (v >= 0.72f && sat <= 0.30f) {
                    white[i] = true
                    if (v >= 0.93f && sat <= 0.10f) pure[i] = true
                } else if (v >= 0.45f && sat >= 0.5f * s0 && hd(hsv[0], bestH) <= 22f) {
                    cloth[i] = true
                    colCnt[x]++
                    rowCnt[y]++
                }
            }
        }
        val maxCol = colCnt.maxOrNull() ?: 0
        val maxRow = rowCnt.maxOrNull() ?: 0
        var left = 0
        while (left < pw - 1 && colCnt[left] < 0.3f * maxCol) left++
        var right = pw - 1
        while (right > 0 && colCnt[right] < 0.3f * maxCol) right--
        var top = 0
        while (top < ph - 1 && rowCnt[top] < 0.3f * maxRow) top++
        var bottom = ph - 1
        while (bottom > 0 && rowCnt[bottom] < 0.3f * maxRow) bottom--
        val clothW = (right - left).toFloat()
        val clothH = (bottom - top).toFloat()
        if (clothW < pw * 0.3f || clothH < ph * 0.2f) return empty("Table not found")
        if (clothW < clothH) return empty("Rotate to landscape")
        val br = clothW / 70f

        // measure where the cushion meets the cloth (a dark shadow line) on each side
        val band = max(4, (0.04f * clothW).toInt())
        val defInset = 0.0215f * clothW
        fun measureEdge(side: Int): Float {
            val found = FloatArray(9)
            var cnt = 0
            for (k in 0 until 9) {
                val frac = 0.35f + 0.3f * k / 8f
                var bestV = 2f
                var bestD = -1
                for (d in 1..band) {
                    var x = 0
                    var y = 0
                    if (side == 0) {
                        x = left + d
                        y = (top + frac * (bottom - top)).toInt()
                    } else if (side == 1) {
                        x = right - d
                        y = (top + frac * (bottom - top)).toInt()
                    } else if (side == 2) {
                        x = (left + frac * (right - left)).toInt()
                        y = top + d
                    } else {
                        x = (left + frac * (right - left)).toInt()
                        y = bottom - d
                    }
                    if (x < 0 || y < 0 || x >= pw || y >= ph) continue
                    loadHsv(x, y)
                    if (hsv[2] < bestV) {
                        bestV = hsv[2]
                        bestD = d
                    }
                }
                if (bestD > 0 && bestV < 0.55f) {
                    found[cnt] = bestD.toFloat()
                    cnt++
                }
            }
            if (cnt < 4) return defInset
            val srt = found.copyOf(cnt)
            srt.sort()
            val med = srt[cnt / 2]
            return if (med < 0.5f * defInset || med > 2.2f * defInset) defInset else med
        }
        val insL = measureEdge(0)
        val insR = measureEdge(1)
        val insT = measureEdge(2)
        val insB = measureEdge(3)

        fun isWhite(x: Float, y: Float): Boolean {
            val xi = x.roundToInt()
            val yi = y.roundToInt()
            return xi >= 0 && yi >= 0 && xi < pw && yi < ph && white[yi * pw + xi]
        }
        fun isPure(x: Float, y: Float): Boolean {
            val xi = x.roundToInt()
            val yi = y.roundToInt()
            return xi >= 0 && yi >= 0 && xi < pw && yi < ph && pure[yi * pw + xi]
        }
        fun isCloth(x: Float, y: Float): Boolean {
            val xi = x.roundToInt()
            val yi = y.roundToInt()
            return xi >= 0 && yi >= 0 && xi < pw && yi < ph && cloth[yi * pw + xi]
        }
        val ca = FloatArray(12) { cos(it * 2f * PI.toFloat() / 12f) }
        val sa = FloatArray(12) { sin(it * 2f * PI.toFloat() / 12f) }

        fun inner(cx: Float, cy: Float, r: Float, w: Boolean, f1: Float, f2: Float): Float {
            var n = 0
            var t = 1
            if (if (w) isWhite(cx, cy) else !isCloth(cx, cy)) n++
            for (k in 0 until 12) {
                t += 2
                val ax1 = cx + ca[k] * f1 * r
                val ay1 = cy + sa[k] * f1 * r
                val ax2 = cx + ca[k] * f2 * r
                val ay2 = cy + sa[k] * f2 * r
                if (if (w) isWhite(ax1, ay1) else !isCloth(ax1, ay1)) n++
                if (if (w) isWhite(ax2, ay2) else !isCloth(ax2, ay2)) n++
            }
            return n.toFloat() / t
        }
        fun ring(cx: Float, cy: Float, r: Float, w: Boolean, f: Float): Float {
            var n = 0
            for (k in 0 until 12) {
                val ax = cx + ca[k] * f * r
                val ay = cy + sa[k] * f * r
                if (if (w) isWhite(ax, ay) else isCloth(ax, ay)) n++
            }
            return n / 12f
        }
        fun refine(cx: Float, cy: Float, r: Float): FloatArray {
            var sx = 0f
            var sy = 0f
            var n = 0
            val xa = floor(cx - r).toInt()
            val xb = ceil(cx + r).toInt()
            val ya = floor(cy - r).toInt()
            val yb = ceil(cy + r).toInt()
            for (yy in ya..yb) for (xx in xa..xb) {
                if (xx < 0 || yy < 0 || xx >= pw || yy >= ph) continue
                val ddx = xx - cx
                val ddy = yy - cy
                if (ddx * ddx + ddy * ddy > r * r) continue
                if (!cloth[yy * pw + xx]) {
                    sx += xx.toFloat()
                    sy += yy.toFloat()
                    n++
                }
            }
            return if (n > 3) floatArrayOf(sx / n, sy / n) else floatArrayOf(cx, cy)
        }

        // ---- 3. find the aim line: longest straight run of pure white (Hough transform)
        var np = 0
        for (y in top..bottom) for (x in left..right) {
            if (pure[y * pw + x]) np++
        }
        if (np < 40) return empty("No aim line (white px: " + np + ")")
        val xsA = IntArray(np)
        val ysA = IntArray(np)
        var q = 0
        for (y in top..bottom) for (x in left..right) {
            if (pure[y * pw + x]) {
                xsA[q] = x
                ysA[q] = y
                q++
            }
        }
        val diag = hypot(pw.toFloat(), ph.toFloat()).toInt() + 2
        val rhoN = 2 * diag + 1
        val acc = IntArray(180 * rhoN)
        val cosT = FloatArray(180) { cos(it * PI.toFloat() / 180f) }
        val sinT = FloatArray(180) { sin(it * PI.toFloat() / 180f) }
        for (i in 0 until np) {
            val fx = xsA[i].toFloat()
            val fy = ysA[i].toFloat()
            for (a in 0 until 180) {
                val rho = (fx * cosT[a] + fy * sinT[a]).roundToInt() + diag
                acc[a * rhoN + rho]++
            }
        }
        var bestA = 0
        var bestR = 0
        var bestV = 0
        for (a in 0 until 180) {
            for (r in 1 until rhoN - 1) {
                val v = acc[a * rhoN + r - 1] + acc[a * rhoN + r] + acc[a * rhoN + r + 1]
                if (v > bestV) {
                    bestV = v
                    bestA = a
                    bestR = r
                }
            }
        }
        if (bestV < 40) return empty("No aim line (weak: " + bestV + ")")

        // refine the line with a least-squares fit of the pixels close to it
        var nxl = cosT[bestA]
        var nyl = sinT[bestA]
        var rho = (bestR - diag).toFloat()
        var mx = 0f
        var my = 0f
        var ux = -nyl
        var uy = nxl
        for (iter in 0 until 3) {
            var n = 0
            var sx = 0f
            var sy = 0f
            for (i in 0 until np) {
                val d = abs(xsA[i] * nxl + ysA[i] * nyl - rho)
                if (d <= 2f) {
                    n++
                    sx += xsA[i].toFloat()
                    sy += ysA[i].toFloat()
                }
            }
            if (n < 10) return empty("No aim line")
            mx = sx / n
            my = sy / n
            var sxx = 0f
            var sxy = 0f
            var syy = 0f
            for (i in 0 until np) {
                val d = abs(xsA[i] * nxl + ysA[i] * nyl - rho)
                if (d <= 2f) {
                    val ddx = xsA[i] - mx
                    val ddy = ysA[i] - my
                    sxx += ddx * ddx
                    sxy += ddx * ddy
                    syy += ddy * ddy
                }
            }
            val ang = 0.5f * atan2(2f * sxy, sxx - syy)
            ux = cos(ang)
            uy = sin(ang)
            nxl = -uy
            nyl = ux
            rho = mx * nxl + my * nyl
        }

        // longest solid run along the line (the cue stick behind the ball has gaps)
        val tl = FloatArray(np)
        var m = 0
        for (i in 0 until np) {
            val d = abs(xsA[i] * nxl + ysA[i] * nyl - rho)
            if (d <= 2f) {
                tl[m] = (xsA[i] - mx) * ux + (ysA[i] - my) * uy
                m++
            }
        }
        val ts = tl.copyOf(m)
        ts.sort()
        var runStart = 0
        var bestLen = -1f
        var tMin = 0f
        var tMax = 0f
        for (i in 1..m) {
            if (i == m || ts[i] - ts[i - 1] > 4f) {
                val len = ts[i - 1] - ts[runStart]
                if (len > bestLen) {
                    bestLen = len
                    tMin = ts[runStart]
                    tMax = ts[i - 1]
                }
                runStart = i
            }
        }
        if (bestLen < 3f * br) return empty("No aim line (short)")
        val ax = mx + ux * tMin
        val ay = my + uy * tMin
        val bx2 = mx + ux * tMax
        val by2 = my + uy * tMax

        // ---- 4. which end is the cue ball? The far end has a hollow white ring.
        fun ringPure(ex: Float, ey: Float): Float {
            var n = 0
            var t = 0
            for (k in 0 until 12) {
                if (abs(ca[k] * ux + sa[k] * uy) > 0.85f) continue
                t++
                var f = 0.8f
                while (f <= 1.31f) {
                    if (isPure(ex + ca[k] * f * br, ey + sa[k] * f * br)) {
                        n++
                        break
                    }
                    f += 0.1f
                }
            }
            return if (t > 0) n.toFloat() / t else 0f
        }
        fun whiteInner(ex: Float, ey: Float, ox: Float, oy: Float): Float {
            var best = 0f
            var off = -0.3f * br
            while (off <= 1.25f * br) {
                val cx = ex + ox * off
                val cy = ey + oy * off
                best = max(best, inner(cx, cy, br, true, 0.4f, 0.7f))
                off += 1f
            }
            return best
        }
        val scoreA = whiteInner(ax, ay, -ux, -uy) - ringPure(ax, ay)
        val scoreB = whiteInner(bx2, by2, ux, uy) - ringPure(bx2, by2)
        val cueIsA = scoreA >= scoreB
        val ex = if (cueIsA) ax else bx2
        val ey = if (cueIsA) ay else by2
        val fx2 = if (cueIsA) bx2 else ax
        val fy2 = if (cueIsA) by2 else ay
        val ox = if (cueIsA) -ux else ux
        val oy = if (cueIsA) -uy else uy

        // exact cue ball centre: best white disc along the line, just behind the line's end
        val locS = ArrayList<Float>()
        val locX = ArrayList<Float>()
        val locY = ArrayList<Float>()
        var off2 = -0.3f * br
        while (off2 <= 2.1f * br) {
            val cx = ex + ox * off2
            val cy = ey + oy * off2
            for (fr in floatArrayOf(0.85f, 1.0f, 1.15f)) {
                val r = br * fr
                locS.add(inner(cx, cy, r, true, 0.4f, 0.7f) + ring(cx, cy, r, false, 1.4f))
                locX.add(cx)
                locY.add(cy)
            }
            off2 += 1f
        }
        var locMax = -1f
        for (v in locS) if (v > locMax) locMax = v
        var sumLX = 0f
        var sumLY = 0f
        var cntL = 0
        for (i in locS.indices) {
            if (locS[i] >= locMax - 0.05f) {
                sumLX += locX[i]
                sumLY += locY[i]
                cntL++
            }
        }
        if (cntL == 0 || locMax < 0.9f) {
            return Result(pw, ph, emptyList(), emptyList(), "Aim line found, cue ball not located")
        }
        val tt = (sumLX / cntL - mx) * ux + (sumLY / cntL - my) * uy
        var cx = mx + ux * tt
        var cy = my + uy * tt
        var dx = fx2 - ex
        var dy = fy2 - ey
        val dl = hypot(dx, dy)
        if (dl < 1e-3f) return empty("No aim line")
        dx /= dl
        dy /= dl

        // smooth against the previous frame to remove jitter
        val nowMs = System.currentTimeMillis()
        if (smValid && nowMs - smTime < 500L && dx * smDx + dy * smDy > 0.996f &&
            hypot(cx - smCx, cy - smCy) < 2f * br
        ) {
            val bdx = 0.5f * (dx + smDx)
            val bdy = 0.5f * (dy + smDy)
            val bl = hypot(bdx, bdy)
            if (bl > 1e-3f) {
                dx = bdx / bl
                dy = bdy / bl
            }
            cx = 0.5f * (cx + smCx)
            cy = 0.5f * (cy + smCy)
        }
        smValid = true
        smDx = dx
        smDy = dy
        smCx = cx
        smCy = cy
        smTime = nowMs

        // ---- 5. pockets
        val L = left.toFloat()
        val Rt = right.toFloat()
        val T = top.toFloat()
        val B = bottom.toFloat()
        val mid = (L + Rt) / 2f
        val pk = arrayOf(
            floatArrayOf(L, T), floatArrayOf(Rt, T),
            floatArrayOf(L, B), floatArrayOf(Rt, B),
            floatArrayOf(mid, T - 0.5f * br), floatArrayOf(mid, B + 0.3f * br)
        )
        val pkR = FloatArray(6) { if (it < 4) CORNER_K * br else SIDE_K * br }

        // ---- 6. object balls: non-cloth discs surrounded by cloth
        val cands = ArrayList<Cand>()
        val st = max(1, (br / 3f).roundToInt())
        val ylo = (top + 0.6f * br).toInt()
        val yhi = (bottom - 0.6f * br).toInt()
        val xlo = (left + 0.6f * br).toInt()
        val xhi = (right - 0.6f * br).toInt()
        var yy = ylo
        while (yy <= yhi) {
            var xx = xlo
            while (xx <= xhi) {
                val gx = xx.toFloat()
                val gy = yy.toFloat()
                var ok = hypot(gx - cx, gy - cy) > 2.2f * br
                if (ok) {
                    for (i in 0 until 6) {
                        val ex2 = if (i < 4) 2.6f * br else 2.0f * br
                        if (hypot(gx - pk[i][0], gy - pk[i][1]) < ex2) ok = false
                    }
                }
                if (ok) {
                    val inn = inner(gx, gy, br, false, 0.5f, 0.8f)
                    if (inn >= 0.85f) {
                        val rg = ring(gx, gy, br, false, 1.35f)
                        if (rg >= 0.25f) cands.add(Cand(gx, gy, inn + rg))
                    }
                }
                xx += st
            }
            yy += st
        }
        cands.sortByDescending { it.sc }
        val bxL = ArrayList<Float>()
        val byL = ArrayList<Float>()
        for (c in cands) {
            if (bxL.size >= 15) break
            var far = true
            for (j in bxL.indices) {
                if (hypot(c.x - bxL[j], c.y - byL[j]) < 1.6f * br) {
                    far = false
                    break
                }
            }
            if (far) {
                val rf = refine(c.x, c.y, br)
                bxL.add(rf[0])
                byL.add(rf[1])
            }
        }
        val bxA = bxL.toFloatArray()
        val byA = byL.toFloatArray()

        // ---- 7. simulate the shot
        val segs = ArrayList<Seg>()
        val circs = ArrayList<Circ>()
        val xl = left + insL + br
        val xr = right - insR - br
        val yt = top + insT + br
        val yb = bottom - insB - br
        val wr = 6.5f * br
        var px = cx
        var py = cy
        for (seg in 0 until 3) {
            val hb = hitBall(px, py, dx, dy, bxA, byA, -1, 2f * br)
            val tx = axisT(px, dx, xl, xr)
            val ty = axisT(py, dy, yt, yb)
            val tw = max(0f, min(tx, ty))
            if (hb != null && hb.t <= tw) {
                val gx = px + dx * hb.t
                val gy = py + dy * hb.t
                if (seg > 0) {
                    segs.add(Seg(px, py, gx, gy, 0))
                    circs.add(Circ(gx, gy, br, 0))
                }
                val tbx = bxA[hb.idx]
                val tby = byA[hb.idx]
                var nx = tbx - gx
                var ny = tby - gy
                val nl = hypot(nx, ny)
                if (nl > 1e-3f) {
                    nx /= nl
                    ny /= nl
                    // object ball path
                    var ox2 = tbx
                    var oy2 = tby
                    var odx = nx
                    var ody = ny
                    for (k in 0 until 3) {
                        val hb2 = hitBall(ox2, oy2, odx, ody, bxA, byA, hb.idx, 2f * br)
                        val tx2 = axisT(ox2, odx, xl, xr)
                        val ty2 = axisT(oy2, ody, yt, yb)
                        val tw2 = max(0f, min(tx2, ty2))
                        val tLim = if (hb2 != null) hb2.t else Float.MAX_VALUE
                        val pid = pocketHit(ox2, oy2, odx, ody, tw2, tLim, pk, pkR, wr)
                        if (pid >= 0) {
                            segs.add(Seg(ox2, oy2, pk[pid][0], pk[pid][1], 2))
                            circs.add(Circ(pk[pid][0], pk[pid][1], pkR[pid], 2))
                            break
                        }
                        val te = if (hb2 != null) min(tw2, hb2.t) else tw2
                        val exx = ox2 + odx * te
                        val eyy = oy2 + ody * te
                        if (hb2 != null && hb2.t <= tw2) {
                            segs.add(Seg(ox2, oy2, exx, eyy, 3))
                            break
                        }
                        segs.add(Seg(ox2, oy2, exx, eyy, 1))
                        if (tx2 <= ty2) odx = -odx else ody = -ody
                        ox2 = exx
                        oy2 = eyy
                    }
                    // cue ball deflection (no spin)
                    val dot = dx * nx + dy * ny
                    val tdx = dx - dot * nx
                    val tdy = dy - dot * ny
                    val tlen = hypot(tdx, tdy)
                    if (tlen > 0.1f) {
                        val len = 4f * br * tlen
                        segs.add(Seg(gx, gy, gx + tdx / tlen * len, gy + tdy / tlen * len, 0))
                    }
                }
                break
            } else {
                val exx = px + dx * tw
                val eyy = py + dy * tw
                if (seg > 0) segs.add(Seg(px, py, exx, eyy, 0))
                if (tx <= ty) dx = -dx else dy = -dy
                px = exx
                py = eyy
            }
        }
        if (DEBUG) {
            circs.add(Circ(cx, cy, br, 0))
            for (i in bxA.indices) circs.add(Circ(bxA[i], byA[i], br, 3))
            for (i in 0 until 6) circs.add(Circ(pk[i][0], pk[i][1], pkR[i], 3))
            val ex1 = left + insL
            val ex2 = right - insR
            val ey1 = top + insT
            val ey2 = bottom - insB
            segs.add(Seg(ex1, ey1, ex2, ey1, 3))
            segs.add(Seg(ex2, ey1, ex2, ey2, 3))
            segs.add(Seg(ex2, ey2, ex1, ey2, 3))
            segs.add(Seg(ex1, ey2, ex1, ey1, 3))
        }
        return Result(pw, ph, segs, circs, "OK " + bxA.size + " balls [" + left + "," + top + "," + right + "," + bottom + "/" + pw + "x" + ph + "]")
    }
}
