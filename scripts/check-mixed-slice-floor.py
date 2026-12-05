#!/usr/bin/env python3
"""Numeric check of the mixed slice's `sqrt(delta)` floor against a SIRK run.

The Lean side (`BookProof/Qym/ChapterYangMillsTransverseChart.lean`) proves, for the
chart with `n` packet modes and `k` orthonormal gauge directions:

  * `gaugeOverlap_rankKTilt` : the overlap is `C * C^T`,
  * `projectedVolume_rankKTilt` : `det G = det (1 - C^T C)`,
  * `mixTilt_volume_uniform` : for `k = 1`, `sqrt(delta) <= sqrt(det G) <= 1`
    on the slice `sum_i sin^2(theta_i) <= 1 - delta`.

This script rebuilds a small chart from its ambient vectors (it does not read the
Lean definitions), forms the gauge projection numerically, and then:

  1. checks `sqrt(det G)` against the closed form and against the `sqrt(delta)`
     floor at the tight point `sum_i sin^2(theta_i) = 1 - delta`;
  2. runs the SIRK recurrence at zero shift, `u_{k+1} ~ G^{-1} u_k`, on the same
     projected Gram matrix, and checks the smallest Ritz value it returns is at
     least `delta` (the squared floor) and matches `1 - sum_i sin^2(theta_i)` for
     the rank-one slice;
  3. checks the SIRK budget identity `volume * (1 - S)^(-1/2) = 1`;
  4. for the rank-two family, checks `det (1 - C C^T) = det (1 - C^T C)` and that
     the volume is the square root of the `k x k` determinant.

Run:  python3 scripts/check-mixed-slice-floor.py
"""

import math

ok = True


def check(name, lhs, rhs, tol=1e-12):
    global ok
    good = abs(lhs - rhs) <= tol
    ok = ok and good
    print(f"[{'OK ' if good else 'FAIL'}] {name}: {lhs:.12g} ~= {rhs:.12g}")


def check_le(name, lhs, rhs, tol=1e-12):
    global ok
    good = lhs <= rhs + tol
    ok = ok and good
    print(f"[{'OK ' if good else 'FAIL'}] {name}: {lhs:.12g} <= {rhs:.12g}")


# ---------------------------------------------------------------- linear algebra
def solve(a, b):
    """Gauss-Jordan solve of a dense small system with partial pivoting."""
    n = len(a)
    m = [list(row) + [b[i]] for i, row in enumerate(a)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(m[r][col]))
        if abs(m[piv][col]) < 1e-14:
            raise ZeroDivisionError("singular chart Gram matrix")
        m[col], m[piv] = m[piv], m[col]
        pv = m[col][col]
        for r in range(n):
            if r == col:
                continue
            f = m[r][col] / pv
            if f:
                for c in range(col, n + 1):
                    m[r][c] -= f * m[col][c]
    return [m[i][n] / m[i][i] for i in range(n)]


def det(a):
    """Determinant by Gaussian elimination with partial pivoting."""
    n = len(a)
    m = [list(row) for row in a]
    out = 1.0
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(m[r][col]))
        if abs(m[piv][col]) < 1e-14:
            return 0.0
        if piv != col:
            m[col], m[piv] = m[piv], m[col]
            out = -out
        out *= m[col][col]
        pv = m[col][col]
        for r in range(col + 1, n):
            f = m[r][col] / pv
            if f:
                for c in range(col, n):
                    m[r][c] -= f * m[col][c]
    return out


def sirk_min_ritz(g, iters=120):
    """SIRK recurrence at zero shift: u_{k+1} ~ G^{-1} u_k.

    The returned Rayleigh quotient is the smallest Ritz value of `G`, i.e. the
    squared volume factor's floor direction.
    """
    n = len(g)
    v = [1.0 / math.sqrt(n)] * n
    for _ in range(iters):
        w = solve(g, v)
        nw = math.sqrt(sum(x * x for x in w))
        v = [x / nw for x in w]
    gv = [sum(g[i][j] * v[j] for j in range(n)) for i in range(n)]
    return sum(v[i] * gv[i] for i in range(n))


# ------------------------------------------------------------------ chart model
def gauge_projection(vec, n):
    """Project onto the gauge span, the second standard copy of R^n x R^n."""
    out = [0.0] * (2 * n)
    for i in range(n):
        basis = [0.0] * (2 * n)
        basis[2 * i + 1] = 1.0
        coeff = sum(basis[k] * vec[k] for k in range(2 * n))
        for k in range(2 * n):
            out[k] += coeff * basis[k]
    return out


def chart(n, columns):
    """Overlap and projected Gram from ambient packet columns."""
    proj = [gauge_projection(col, n) for col in columns]
    overlap = [[sum(columns[i][k] * proj[j][k] for k in range(2 * n)) for j in range(n)]
               for i in range(n)]
    gram = [[(1.0 if i == j else 0.0) - overlap[i][j] for j in range(n)]
            for i in range(n)]
    return overlap, gram


def rank_one_columns(n, u, thetas):
    cols = []
    for i, th in enumerate(thetas):
        col = [0.0] * (2 * n)
        col[2 * i] = math.cos(th)
        for k in range(2 * n):
            col[k] += math.sin(th) * u[k]
        cols.append(col)
    return cols


def rank_two_columns(n, dirs, coeffs, thetas):
    cols = []
    for i, th in enumerate(thetas):
        col = [0.0] * (2 * n)
        col[2 * i] = math.cos(th)
        for j, u in enumerate(dirs):
            for k in range(2 * n):
                col[k] += coeffs[i][j] * u[k]
        cols.append(col)
    return cols


# ------------------------------------------------------------------------ checks
def tight_thetas(n, delta):
    """Profile with sum_i sin^2(theta_i) = 1 - delta, the tight point of the floor."""
    s = math.sqrt((1.0 - delta) / n)
    return [math.asin(s)] * n


def main():
    n = 3
    root2 = math.sqrt(2.0)
    # A genuinely mixed gauge direction across two copies, as `mixedGauge`.
    u = [0.0] * (2 * n)
    u[1] = 1.0 / root2
    u[2 * 1 + 1] = 1.0 / root2

    print("Rank-one mixed slice, n = 3, u = (e_01 + e_11)/sqrt(2)")
    print(f"{'delta':>8} {'sum sin^2':>12} {'volume':>16} {'SIRK lambda_min':>18} "
          f"{'sqrt(delta)':>14}")
    for delta in (0.5, 0.2, 0.1, 0.05, 0.02, 0.01):
        thetas = tight_thetas(n, delta)
        cols = rank_one_columns(n, u, thetas)
        _, gram = chart(n, cols)

        removed = sum(math.sin(t) ** 2 for t in thetas)
        vol = math.sqrt(det(gram))
        ritz = sirk_min_ritz(gram)
        floor = math.sqrt(delta)

        if delta == 0.1:
            print(f"{delta:8.3f} {removed:12.9f} {vol:16.12g} {ritz:18.12g} "
                  f"{floor:14.12g}")

        check(f"delta={delta}: overlap is the sine outer product",
              gram[0][1], -math.sin(thetas[0]) * math.sin(thetas[1]))
        check(f"delta={delta}: det G = 1 - sum sin^2", vol * vol, 1.0 - removed)
        check_le(f"delta={delta}: sqrt(delta) <= volume", floor, vol)
        check_le(f"delta={delta}: volume <= 1", vol, 1.0)
        check(f"delta={delta}: SIRK lambda_min = 1 - sum sin^2", ritz, 1.0 - removed,
              tol=1e-8)
        check_le(f"delta={delta}: SIRK lambda_min >= delta", delta, ritz, tol=1e-10)
        check_le(f"delta={delta}: volume^2 <= SIRK lambda_min", vol * vol, ritz,
                 tol=1e-10)
        check(f"delta={delta}: SIRK budget volume * (1-S)^(-1/2) = 1",
              vol * (1.0 - removed) ** (-0.5), 1.0, tol=1e-10)

    print()
    print("Interior profile, n = 3, sum sin^2 = (1 - delta)/2")
    for delta in (0.2, 0.05):
        s = math.sqrt((1.0 - delta) / (2 * n))
        thetas = [math.asin(s)] * n
        cols = rank_one_columns(n, u, thetas)
        _, gram = chart(n, cols)
        removed = sum(math.sin(t) ** 2 for t in thetas)
        vol = math.sqrt(det(gram))
        check_le(f"delta={delta}: interior profile above the floor", math.sqrt(delta), vol)
        print(f"        sum sin^2 = {removed:.9f}, volume = {vol:.12g}, "
              f"floor = {math.sqrt(delta):.12g}")

    print()
    print("Rank-two mixed family, n = 3, two orthonormal mixed directions")
    v = [0.0] * (2 * n)
    v[1] = 1.0 / root2
    v[2 * 1 + 1] = -1.0 / root2
    dirs = [u, v]
    check("u and v are orthonormal", sum(u[k] * v[k] for k in range(2 * n)), 0.0)
    # Unit coefficient rows: c_i = sin(theta_i) * (cos(phi_i), sin(phi_i)).
    thetas = [0.30, 0.45, 0.20]
    phis = [0.10, 0.80, 1.40]
    coeffs = [[math.sin(t) * math.cos(p), math.sin(t) * math.sin(p)]
              for t, p in zip(thetas, phis)]
    cols = rank_two_columns(n, dirs, coeffs, thetas)
    overlap, gram = chart(n, cols)

    # Direct coefficient Gram: C C^T and C^T C.
    cc = [[sum(coeffs[i][j] * coeffs[i2][j] for j in range(2)) for i2 in range(n)]
          for i in range(n)]
    ctc = [[sum(coeffs[i][j] * coeffs[i][j2] for i in range(n)) for j2 in range(2)]
           for j in range(2)]

    for i in range(n):
        for i2 in range(n):
            check(f"rank2 overlap[{i}][{i2}] = (C C^T)[{i}][{i2}]",
                  overlap[i][i2], cc[i][i2])
    det_n = det([[ (1.0 if i == j else 0.0) - cc[i][j] for j in range(n)]
                 for i in range(n)])
    det_k = det([[ (1.0 if i == j else 0.0) - ctc[i][j] for j in range(2)]
                 for i in range(2)])
    check("rank2 det(1 - C C^T) = det(1 - C^T C)", det_n, det_k)
    check("rank2 volume = sqrt(det of the 2x2 side)", math.sqrt(det(gram)),
          math.sqrt(det_k), tol=1e-10)
    check("rank2 trace debt = sum_i sum_j C_ij^2",
          ctc[0][0] + ctc[1][1], sum(math.sin(t) ** 2 for t in thetas))

    print()
    print("All checks passed." if ok else "At least one check FAILED.")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
