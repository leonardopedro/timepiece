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
     the volume is the square root of the `k x k` determinant;
  5. draws random rank-`k` coefficient matrices with a prescribed spectrum
     `C^T C = Q diag(lambda) Q^T` and random orthonormal gauge directions, and
     checks the same identities plus the dimension-counted floor
     `delta^(k/2) <= sqrt(det (1 - C^T C))` for larger mode counts;
  6. compares the exact rank-`k` density loss `(det (1 - C^T C))^(-1/2)`
     (`rankKDensityLoss`) against the chart's loss
     `chartDensityLoss c L = exp(L / (2 (1 - c)))` at the spectrum's own two
     tests `c = max lambda`, `L = sum lambda`, and at `c = L = sum lambda` when
     that is below one; the tight spectrum additionally checks the equality
     case `delta^(-k/2)` and the floor arithmetic
     `exp(-k (1 - delta) / (2 delta)) <= (sqrt delta)^k`;
  7. checks the concrete constant-spectrum example `C = sqrt(1 - delta) * I_k`
     (`rankKTiltConstantCoefficients`) across `k = 1, ..., 4` and several
     `delta`: its Gram spectrum is constant at `1 - delta`, its determinant is
     `delta^k`, and its volume `delta^(k/2)` attains the floor with equality.

Run:  python3 scripts/check-mixed-slice-floor.py
"""

import math
import random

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


def rank_k_columns(n, dirs, coeffs, thetas):
    """`rankKTilt`: `cos(theta_i)` of packet `i` plus the coefficient row into `dirs`."""
    k = len(dirs)
    cols = []
    for i in range(n):
        col = [0.0] * (2 * n)
        col[2 * i] = math.cos(thetas[i])
        for j in range(k):
            for idx in range(2 * n):
                col[idx] += coeffs[i][j] * dirs[j][idx]
        cols.append(col)
    return cols


def random_orthogonal(k, rng):
    """A random `k x k` orthogonal matrix, Gram-Schmidt on Gaussian vectors."""
    cols = []
    for _ in range(k):
        v = [rng.gauss(0.0, 1.0) for _ in range(k)]
        for w in cols:
            d = sum(v[i] * w[i] for i in range(k))
            v = [v[i] - d * w[i] for i in range(k)]
        nv = math.sqrt(sum(x * x for x in v))
        cols.append([x / nv for x in v])
    return [[cols[j][i] for j in range(k)] for i in range(k)]


def random_gauge_directions(n, k, rng):
    """`k` orthonormal random directions in the gauge sub-copy of `R^n x R^n`."""
    dirs = []
    for _ in range(k):
        v = [0.0] * (2 * n)
        for i in range(n):
            v[2 * i + 1] = rng.gauss(0.0, 1.0)
        for w in dirs:
            d = sum(v[i] * w[i] for i in range(2 * n))
            v = [v[i] - d * w[i] for i in range(2 * n)]
        nv = math.sqrt(sum(x * x for x in v))
        dirs.append([x / nv for x in v])
    return dirs


def random_coefficients(n, k, eigvals, rng):
    """`C` with `C^T C = Q diag(eigvals) Q^T`, so `eigvals` is its spectrum."""
    q = random_orthogonal(k, rng)
    coeffs = [[0.0] * k for _ in range(n)]
    for i in range(k):
        s = math.sqrt(eigvals[i])
        for j in range(k):
            coeffs[i][j] = s * q[j][i]
    return coeffs


def coefficient_row_norms(coeffs):
    return [math.sqrt(sum(c * c for c in row)) for row in coeffs]


def chart_density_loss(c, l):
    """`chartDensityLoss c L = exp(L / (2 * (1 - c)))` from the Lean chart."""
    return math.exp(l / (2.0 * (1.0 - c)))


def rank_k_density_loss(ctc):
    """`rankKDensityLoss C = (det (1 - C^T C))^(-1/2)`, exact."""
    k = len(ctc)
    return det([[ (1.0 if i == j else 0.0) - ctc[i][j] for j in range(k)]
                for i in range(k)]) ** (-0.5)


def chart_sirk_budget(c, l, b):
    """`chartSirkBudget c L B = chartDensityLoss c L * B` from the Lean chart."""
    return chart_density_loss(c, l) * b


def jacobi_eigenvalues(a, sweeps=60, tol=1e-14):
    """Eigenvalues of a symmetric matrix by cyclic Jacobi rotations."""
    n = len(a)
    m = [list(row) for row in a]
    for _ in range(sweeps):
        off = math.sqrt(sum(m[i][j] ** 2 for i in range(n) for j in range(n)
                            if i != j))
        if off < tol:
            break
        for p in range(n - 1):
            for q in range(p + 1, n):
                if abs(m[p][q]) < tol:
                    continue
                theta = (m[q][q] - m[p][p]) / (2.0 * m[p][q])
                t = (1.0 if theta >= 0 else -1.0) / (
                    abs(theta) + math.sqrt(theta * theta + 1.0))
                c = 1.0 / math.sqrt(t * t + 1.0)
                s = t * c
                for k2 in range(n):
                    mkp, mkq = m[k2][p], m[k2][q]
                    m[k2][p] = c * mkp - s * mkq
                    m[k2][q] = s * mkp + c * mkq
                for k2 in range(n):
                    mpk, mqk = m[p][k2], m[q][k2]
                    m[p][k2] = c * mpk - s * mqk
                    m[q][k2] = s * mpk + c * mqk
    return [m[i][i] for i in range(n)]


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
    print("Random rank-k families, prescribed spectrum C^T C = Q diag(lambda) Q^T")
    rng = random.Random(20261205)
    cases = [(n, k) for n in (3, 5, 8, 12) for k in (1, 2, 3, 4) if k <= n]
    delta = 0.05
    for n, k in cases:
        # Random spectrum inside the delta margin, then one tight draw.
        eigvals = [(1.0 - delta) * rng.random() for _ in range(k)]
        for label, lam in (("random", eigvals), ("tight", [1.0 - delta] * k)):
            dirs = random_gauge_directions(n, k, rng)
            coeffs = random_coefficients(n, k, lam, rng)
            thetas = [math.asin(min(1.0, r)) for r in coefficient_row_norms(coeffs)]
            cols = rank_k_columns(n, dirs, coeffs, thetas)
            overlap, gram = chart(n, cols)

            cc = [[sum(coeffs[i][j] * coeffs[i2][j] for j in range(k))
                   for i2 in range(n)] for i in range(n)]
            ctc = [[sum(coeffs[i][j] * coeffs[i][j2] for i in range(n))
                    for j2 in range(k)] for j in range(k)]

            bad = max(abs(overlap[i][i2] - cc[i][i2])
                      for i in range(n) for i2 in range(n))
            check(f"n={n} k={k} {label}: overlap = C C^T (max error)", bad, 0.0, tol=1e-10)

            det_n = det([[ (1.0 if i == j else 0.0) - cc[i][j] for j in range(n)]
                         for i in range(n)])
            det_k = det([[ (1.0 if i == j else 0.0) - ctc[i][j] for j in range(k)]
                         for i in range(k)])
            check(f"n={n} k={k} {label}: det(1 - C C^T) = det(1 - C^T C)",
                  det_n, det_k, tol=1e-9)

            closed = 1.0
            for x in lam:
                closed *= 1.0 - x
            vol2 = det(gram)
            check(f"n={n} k={k} {label}: det G = prod (1 - lambda)",
                  vol2, closed, tol=1e-9)
            check_le(f"n={n} k={k} {label}: delta^(k/2) <= volume",
                     delta ** (k / 2.0), math.sqrt(max(vol2, 0.0)))

            # Every eigenvalue of G is at least `delta`, so `delta/2` is a valid
            # shift for the inverse iteration and makes it converge in a few steps.
            eigs = jacobi_eigenvalues(gram)
            check(f"n={n} k={k} {label}: smallest eigenvalue = 1 - max lambda",
                  min(eigs), 1.0 - max(lam), tol=1e-9)
            check_le(f"n={n} k={k} {label}: smallest eigenvalue >= delta",
                     delta, min(eigs), tol=1e-9)
            check_le(f"n={n} k={k} {label}: volume^2 <= smallest eigenvalue",
                     vol2, min(eigs), tol=1e-9)
            ritz = sirk_min_ritz(gram, iters=200)
            check_le(f"n={n} k={k} {label}: zero-shift SIRK Ritz >= delta",
                     delta, ritz, tol=1e-6)
            check_le(f"n={n} k={k} {label}: SIRK Ritz >= volume^2",
                     vol2, ritz, tol=1e-6)
            total = sum(lam)
            note = "sum lambda exceeds 1 - delta" if total > 1.0 - delta else ""

            # The exact rank-k loss against the chart's density loss, read on the
            # spectrum's own determinant tests.
            vol = math.sqrt(max(vol2, 0.0))
            exact_loss = rank_k_density_loss(ctc)
            check(f"n={n} k={k} {label}: exact loss = 1 / volume",
                  exact_loss * vol, 1.0, tol=1e-9)
            check_le(f"n={n} k={k} {label}: exact loss <= chart loss (c=max, L=sum)",
                     exact_loss, chart_density_loss(max(lam), total), tol=1e-9)
            if total < 1.0:
                check_le(f"n={n} k={k} {label}: exact loss <= chart loss (c=L=sum)",
                         exact_loss, chart_density_loss(total, total), tol=1e-9)
            if label == "tight":
                exact_tight = delta ** (-k / 2.0)
                check(f"n={n} k={k} tight: exact loss = delta^(-k/2)",
                      exact_loss, exact_tight, tol=1e-9)
                check(f"n={n} k={k} tight: log chart loss = k(1-delta)/(2 delta)",
                      math.log(chart_density_loss(max(lam), total)),
                      k * (1.0 - delta) / (2.0 * delta), tol=1e-12)
                check_le(f"n={n} k={k} tight: exp(-k(1-delta)/(2 delta)) <= (sqrt delta)^k",
                         math.exp(-k * (1.0 - delta) / (2.0 * delta)),
                         math.sqrt(delta) ** k)

            print(f"        sum lambda = {total:.6f}, volume = {vol:.6g}, "
                  f"loss = {exact_loss:.6g}, "
                  f"chart = {chart_density_loss(max(lam), total):.6g}, "
                  f"floor = {delta ** (k / 2.0):.6g} {note}")

    print()
    print("Constant-spectrum example, C = sqrt(1 - delta) * I_k")
    for k in (1, 2, 3, 4):
        for delta_c in (0.5, 0.2, 0.1, 0.05):
            coeffs = [[math.sqrt(1.0 - delta_c) if i == j else 0.0
                       for j in range(k)] for i in range(k)]
            ctc = [[sum(coeffs[i][a] * coeffs[j][a] for a in range(k))
                    for j in range(k)] for i in range(k)]
            check(f"k={k} delta={delta_c}: C^T C = (1 - delta) I",
                  max(abs(ctc[i][j] - ((1.0 - delta_c) if i == j else 0.0))
                      for i in range(k) for j in range(k)), 0.0)
            det_k = det([[ (1.0 if i == j else 0.0) - ctc[i][j] for j in range(k)]
                         for i in range(k)])
            vol = math.sqrt(det_k)
            check(f"k={k} delta={delta_c}: det = delta^k", det_k, delta_c ** k)
            check(f"k={k} delta={delta_c}: volume = delta^(k/2)",
                  vol, delta_c ** (k / 2.0))
            check(f"k={k} delta={delta_c}: log loss = -k/2 log delta",
                  math.log(1.0 / vol), -k / 2.0 * math.log(delta_c))
            eigs = jacobi_eigenvalues(ctc)
            check(f"k={k} delta={delta_c}: spectrum constant at 1 - delta",
                  max(abs(e - (1.0 - delta_c)) for e in eigs), 0.0)
            check_le(f"k={k} delta={delta_c}: exact loss <= chart loss",
                     1.0 / vol, chart_density_loss(max(eigs), sum(eigs)), tol=1e-9)
            print(f"        k = {k}, delta = {delta_c}, volume = {vol:.12g}, "
                  f"floor = {delta_c ** (k / 2.0):.12g}")

    print()
    print("Gap spectrum, one eigenvalue at 1 - (delta + eps)")
    for k in (1, 2, 3, 4):
        for delta_c, eps in ((0.05, 0.03), (0.2, 0.1), (0.5, 0.1)):
            if delta_c + eps > 1.0:
                continue
            for i0 in range(k):
                coeffs = [[0.0] * k for _ in range(k)]
                for i in range(k):
                    root = math.sqrt(1.0 - (delta_c + eps)) if i == i0 \
                        else math.sqrt(1.0 - delta_c)
                    coeffs[i][i] = root
                ctc = [[sum(coeffs[i][a] * coeffs[j][a] for a in range(k))
                        for j in range(k)] for i in range(k)]
                diag = [ctc[i][i] for i in range(k)]
                check(f"k={k} i0={i0}: gap Gram is diagonal",
                      max((abs(ctc[i][j]) for i in range(k) for j in range(k)
                           if i != j), default=0.0), 0.0)
                check(f"k={k} i0={i0}: exceptional eigenvalue = 1 - (delta + eps)",
                      diag[i0], 1.0 - (delta_c + eps))
                check(f"k={k} i0={i0}: other eigenvalues = 1 - delta",
                      max((abs(diag[i] - (1.0 - delta_c))
                           for i in range(k) if i != i0), default=0.0), 0.0)
                det_k = det([[ (1.0 if i == j else 0.0) - ctc[i][j]
                              for j in range(k)] for i in range(k)])
                expected = (delta_c ** (k - 1)) * (delta_c + eps)
                check(f"k={k} i0={i0}: det = delta^(k-1) (delta + eps)",
                      det_k, expected)
                vol = math.sqrt(det_k)
                check(f"k={k} i0={i0}: volume = sqrt(delta^(k-1) (delta + eps))",
                      vol, math.sqrt(expected))
                # The gap bound is an equality: compare against delta^(k/2).
                check_le(f"k={k} i0={i0}: gap volume above the delta floor",
                         delta_c ** (k / 2.0), vol)
                check(f"k={k} i0={i0}: exact loss = 1 / volume",
                      rank_k_density_loss(ctc) * vol, 1.0, tol=1e-9)
                check_le(f"k={k} i0={i0}: exact loss <= chart loss",
                         rank_k_density_loss(ctc),
                         chart_density_loss(max(diag), sum(diag)), tol=1e-9)

    print()
    print("Prescribed-angle slice, C = diag(sin theta_i) at sum sin^2 = 1 - delta")
    for k in (1, 2, 3, 4):
        for delta_c in (0.5, 0.2, 0.1, 0.05):
            s = math.sqrt((1.0 - delta_c) / k)
            thetas = [math.asin(s)] * k
            coeffs = [[math.sin(thetas[i]) if i == j else 0.0
                       for j in range(k)] for i in range(k)]
            ctc = [[sum(coeffs[i][a] * coeffs[j][a] for a in range(k))
                    for j in range(k)] for i in range(k)]
            diag = [ctc[i][i] for i in range(k)]
            check(f"k={k} delta={delta_c}: scaled slice row sq = sin^2 theta",
                  max(abs(ctc[i][i] - math.sin(thetas[i]) ** 2) for i in range(k)),
                  0.0)
            check(f"k={k} delta={delta_c}: angle budget = 1 - delta",
                  sum(math.sin(t) ** 2 for t in thetas), 1.0 - delta_c)
            det_k = det([[ (1.0 if i == j else 0.0) - ctc[i][j]
                          for j in range(k)] for i in range(k)])
            product = 1.0
            for t in thetas:
                product *= math.cos(t) ** 2
            check(f"k={k} delta={delta_c}: det = prod cos^2 theta", det_k, product)
            vol = math.sqrt(det_k)
            check(f"k={k} delta={delta_c}: volume = prod |cos theta|",
                  vol, math.sqrt(product))
            check_le(f"k={k} delta={delta_c}: scaled slice meets the floor",
                     delta_c ** (k / 2.0), vol)
            check(f"k={k} delta={delta_c}: exact loss = 1 / volume",
                  rank_k_density_loss(ctc) * vol, 1.0, tol=1e-9)
            check_le(f"k={k} delta={delta_c}: exact loss <= chart loss",
                     rank_k_density_loss(ctc),
                     chart_density_loss(max(math.sin(t) ** 2 for t in thetas),
                                        sum(math.sin(t) ** 2 for t in thetas)),
                     tol=1e-9)
            # SIRK budget: the slice's exact allocation B is recovered by
            # volume * (exact loss * B), and the chart budget prices it
            # (rankKTilt_sirk_budget and rankKTilt_sirk_budget_le_chart).
            c_chart = max(diag)
            l_chart = sum(diag)
            loss = rank_k_density_loss(ctc)
            for b in (0.75, 3.5):
                check(f"k={k} delta={delta_c} B={b}: slice SIRK budget = B",
                      vol * (loss * b), b, tol=1e-9)
                check(f"k={k} delta={delta_c} B={b}: chart budget factor = loss*B",
                      chart_sirk_budget(c_chart, l_chart, b),
                      chart_density_loss(c_chart, l_chart) * b, tol=1e-9)
                check_le(f"k={k} delta={delta_c} B={b}: chart budget prices the slice",
                         b, vol * chart_sirk_budget(c_chart, l_chart, b), tol=1e-9)
                check_le(f"k={k} delta={delta_c} B={b}: slice budget <= chart budget",
                         vol * (loss * b),
                         vol * chart_sirk_budget(c_chart, l_chart, b), tol=1e-9)

    print()
    print("All checks passed." if ok else "At least one check FAILED.")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
