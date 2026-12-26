"""Hermetic exact and numerical illustrations for planar-cycle-gram-rlct-parity.

Pure Python standard library only:
  1. Exact closed-form asymptotic constants for n = 3, 4, 5 (V_3 = 1/4,
     I_4 = 4 asinh(1)^2, V_5 = 5/48), verified against smooth Gauss-Legendre
     quadrature.
  2. Deterministic Fourier-Bessel transfer-operator evaluations of Z_n(t)
     for n in {3, 4, 5} over t in [10^2, 10^5] (and up to 10^5.5), plus
     ordinary least-squares polynomial fits in log(t) for odd n = 3, 5.
  3. Exact finite shell-geometry checks (cost identity, minimizer counts,
     face dimensions, and angular closure) for 3 <= n <= 8.

None of these computations is used in any proof; they illustrate the proved
theorems and generate numbers.json for the manuscript and figure scripts.
"""

# Standard Library
from collections import Counter
from fractions import Fraction
from itertools import product
import json
from math import asinh, comb, cos, log, pi, sqrt
from pathlib import Path

# First Party
from ouropen_emit import Emitter

HERE = Path(__file__).resolve().parent


def gl_nodes_weights(k):
    """Gauss-Legendre nodes and weights on [-1, 1] in pure Python."""
    xs, ws = [], []
    m = (k + 1) // 2
    for i in range(m):
        x = cos(pi * (i + 0.75) / (k + 0.5))
        for _ in range(15):
            p0, p1 = 1.0, x
            for j in range(2, k + 1):
                p0, p1 = p1, ((2 * j - 1) * x * p1 - (j - 1) * p0) / j
            dp = k * (x * p1 - p0) / (x * x - 1.0)
            dx = p1 / dp
            x -= dx
            if abs(dx) < 1e-15:
                break
        w = 2.0 / ((1.0 - x * x) * dp * dp)
        xs.append(-x)
        ws.append(w)
        if i != k - 1 - i:
            xs.append(x)
            ws.append(w)
    pairs = sorted(zip(xs, ws))
    return [p[0] for p in pairs], [p[1] for p in pairs]


def ive_all(z, m_max):
    """Compute [exp(-z)*I_0(z), ..., exp(-z)*I_{m_max}(z)] via Miller's recurrence."""
    if z == 0.0:
        out = [0.0] * (m_max + 1)
        out[0] = 1.0
        return out
    # Tail of exp(-z) I_k(z) ~ exp(-k^2 / (2z)) / sqrt(2 pi z) is < 1e-16 once k > sqrt(80 z) + 30.
    k_tail = int(sqrt(85.0 * z)) + 35
    m_start = max(m_max + 25, k_tail + 20)
    m_keep = min(m_max, k_tail)
    inv_z2 = 2.0 / z
    f_next = 0.0
    f_curr = 1e-200
    vals = [0.0] * (m_keep + 1)
    norm_sum = 0.0
    for k in range(m_start, 0, -1):
        f_prev = (k * inv_z2) * f_curr + f_next
        f_next, f_curr = f_curr, f_prev
        if f_curr > 1e100:
            scale = 1e-100
            f_curr *= scale
            f_next *= scale
            norm_sum *= scale
            if k - 1 <= m_keep:
                for j in range(k, m_keep + 1):
                    vals[j] *= scale
        if k - 1 <= m_keep:
            vals[k - 1] = f_curr
        norm_sum += 2.0 * f_curr if k - 1 > 0 else f_curr
    inv_norm = 1.0 / norm_sum
    out = [0.0] * (m_max + 1)
    for j in range(m_keep + 1):
        out[j] = vals[j] * inv_norm
    return out


def solve_linear(a_mat, b_vec):
    """Gaussian elimination with partial pivoting in pure Python."""
    n = len(b_vec)
    aug = [list(row) + [rhs] for row, rhs in zip(a_mat, b_vec)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(aug[r][col]))
        aug[col], aug[piv] = aug[piv], aug[col]
        diag = aug[col][col]
        for r in range(col + 1, n):
            factor = aug[r][col] / diag
            for c in range(col, n + 1):
                aug[r][c] -= factor * aug[col][c]
    sol = [0.0] * n
    for r in range(n - 1, -1, -1):
        val = aug[r][n] - sum(aug[r][c] * sol[c] for c in range(r + 1, n))
        sol[r] = val / aug[r][r]
    return sol


def poly_ols_leading(xs, ys, deg):
    """Centered, scaled OLS polynomial fit returning the leading coefficient."""
    mu = sum(xs) / len(xs)
    scale = max(abs(x - mu) for x in xs) or 1.0
    us = [(x - mu) / scale for x in xs]
    m = deg + 1
    ata = [[0.0] * m for _ in range(m)]
    atb = [0.0] * m
    for u, y in zip(us, ys):
        pows = [u ** (deg - j) for j in range(m)]
        for i in range(m):
            atb[i] += pows[i] * y
            for j in range(m):
                ata[i][j] += pows[i] * pows[j]
    sol = solve_linear(ata, atb)
    return sol[0] / (scale ** deg)


def edges_sum(x):
    return tuple(a + b for a, b in zip(x, x[1:] + x[:1]))


def rational_rank(rows):
    basis = {}
    for row in rows:
        vals = [Fraction(v) for v in row]
        for j in range(len(vals)):
            pivot = vals[j]
            if not pivot:
                continue
            if j not in basis:
                basis[j] = [v / pivot for v in vals]
                break
            vals = [v - pivot * b for v, b in zip(vals, basis[j])]
    return len(basis)


def check_shell_geometry():
    """Verify shell-cost identity, minimizers, faces, and closure for 3<=n<=8."""
    expected_counts = {3: 7, 4: 1, 5: 46, 6: 1, 7: 260, 8: 1}
    results = {}
    for n in range(3, 9):
        best = None
        optima = set()
        predicted = set()
        for x in product(range(3), repeat=n):
            b = edges_sum(x)
            y = tuple(max(0, 2 - v) for v in b)
            cost = 2 * sum(x) + sum(y) - min(y)
            excess = sum(max(0, v - 2) for v in b)
            if cost != 2 * n + excess - min(y):
                raise AssertionError(('cost_identity', n, x))
            p = max(b)
            for k, v in enumerate(b):
                if v == p:
                    power = -2 * sum(x) + sum(b[:k] + b[k + 1:])
                    if power != -p:
                        raise AssertionError(('radial_cancel', n, x, k))
            if n % 2 and min(y) > 0:
                continue
            if p == (2 if n % 2 else 0):
                predicted.add(x)
            if best is None or cost < best:
                best = cost
                optima.clear()
            if cost == best:
                optima.add(x)
        if best != 2 * (n - 1 + n % 2):
            raise AssertionError(('min_cost', n, best))
        if optima != predicted or len(optima) != expected_counts[n]:
            raise AssertionError(('minimizers', n, len(optima)))

        rows = [tuple(int(j in (i, (i + 1) % n)) for j in range(n))
                for i in range(n)]
        if rational_rank(rows) != n - 1 + n % 2:
            raise AssertionError(('incidence_rank', n))

        face_dims = Counter()
        if n % 2 == 1:
            grid = [(u, edges_sum(u)) for u in optima]
            for mask in range(1, 1 << n):
                active = [i for i in range(n) if mask & (1 << i)]
                dim = n - rational_rank([rows[i] for i in active])
                if dim != n - len(active):
                    raise AssertionError(('face_rank', n, mask))
                pts = [u for u, v in grid if all(v[i] == 2 for i in active)]
                diffs = [tuple(a - c for a, c in zip(u, pts[0]))
                         for u in pts[1:]]
                if not pts or rational_rank(diffs) != dim:
                    raise AssertionError(('affine_dim', n, mask))
                face_dims[dim] += 1
            if dict(face_dims) != {j: comb(n, j) for j in range(n)}:
                raise AssertionError(('face_counts', n, face_dims))

        sin2 = (0, 1, 2, 1)
        cos2 = (2, 1, 0, 1)
        reached = set()
        for inc in product(range(-2, 2), repeat=n - 1):
            ang = 0
            path = []
            for step in inc:
                ang = (ang + 2 + step) % 4
                path.append(ang)
            reached.add(tuple(path))
            last = (-ang - 2) % 4
            exp_val = (cos2 if n % 2 else sin2)[sum(inc) % 4]
            if sin2[last] != exp_val:
                raise AssertionError(('closure', n, inc))
        if len(reached) != 4 ** (n - 1):
            raise AssertionError(('path_bijection', n))

        results[n] = dict(
            grid=3 ** n,
            min_cost=best // 2,
            minimizers=len(optima),
            paths=len(reached),
        )
    return results


def z_fourier_bessel(n, t, gl_k=80, tol=1e-12):
    """Evaluate Z_n(t) via s = x^4 Gauss-Legendre transfer operator + Bessel sum."""
    tau = t / (2.0 * n)
    gx, gw = gl_nodes_weights(gl_k)
    s, sw = [], []
    for u, w in zip(gx, gw):
        x = 0.5 * (u + 1.0)
        dx = 0.5 * w
        s.append(x ** 4)
        sw.append(sqrt(4.0 * (x ** 3) * dx))
    sz = len(s)
    max_m = max(40, int(6.0 * sqrt(max(tau, 1.0))) + 35)
    m_list = [[[0.0] * sz for _ in range(sz)] for _ in range(max_m + 1)]
    first_nz = [sz] * (max_m + 1)
    for i in range(sz):
        si, swi = s[i], sw[i]
        for j in range(i, sz):
            z = 0.5 * tau * si * s[j]
            w_ij = swi * sw[j]
            iv = ive_all(z, max_m)
            for m, val in enumerate(iv):
                if val < 1e-18:
                    break
                v = w_ij * val
                m_list[m][i][j] = v
                m_list[m][j][i] = v
                if i < first_nz[m]:
                    first_nz[m] = i
    total = 0.0
    for m in range(max_m + 1):
        i0 = first_nz[m]
        if i0 >= sz:
            break
        amat = m_list[m]
        sub_sz = sz - i0
        sub = [row[i0:] for row in amat[i0:]]
        m2 = [[0.0] * sub_sz for _ in range(sub_sz)]
        for i in range(sub_sz):
            ai = sub[i]
            m2i = m2[i]
            for j in range(i, sub_sz):
                aj = sub[j]
                acc = sum(ai[k] * aj[k] for k in range(sub_sz))
                m2i[j] = acc
                m2[j][i] = acc
        if n == 3:
            tr = sum(m2[i][j] * sub[i][j]
                     for i in range(sub_sz) for j in range(sub_sz))
        elif n == 4:
            tr = sum(m2[i][j] * m2[i][j]
                     for i in range(sub_sz) for j in range(sub_sz))
        elif n == 5:
            tr = 0.0
            for i in range(sub_sz):
                m2i = m2[i]
                for j in range(sub_sz):
                    aj = sub[j]
                    bij = sum(m2i[k] * aj[k] for k in range(sub_sz))
                    tr += bij * m2i[j]
        else:
            raise ValueError(f'unsupported cycle length n={n}')
        term = tr if m == 0 else 2.0 * ((-1) ** (m * n)) * tr
        total += term
        if m >= 10 and abs(term) < tol * max(abs(total), 1e-300):
            break
    return total


def main() -> None:
    em = Emitter()

    # 1. Exact closed forms for n = 3, 4, 5
    v3 = Fraction(1, 4)
    v5 = Fraction(5, 48)
    sum_v3 = 3 * v3  # 3/4
    sum_v5 = 5 * v5  # 25/48
    i4 = 4.0 * asinh(1.0) ** 2

    c3 = (6.0 ** 1.5) * (pi ** -0.5) * float(sum_v3)
    c4 = (2.0 ** 4) * (pi ** -1.5) * (8.0 ** 1.5) * i4
    c5 = (10.0 ** 2.5) * (pi ** -1.5) * float(sum_v5)

    # Cross-check exact closed forms via smooth Gauss-Legendre quadrature
    gx, gw = gl_nodes_weights(20)
    u = [0.5 * (x + 1.0) for x in gx]
    wu = [0.5 * w for w in gw]
    # I_4 = (2 int_0^{pi/4} sec(theta) dtheta)^2
    i4_quad = (2.0 * sum((pi / 4.0) * w / cos((pi / 4.0) * x)
                         for x, w in zip(u, wu))) ** 2
    em.check('I_4 closed form matches quadrature', abs(i4 - i4_quad) < 1e-12)

    # V_5 = 2 int_0^{1/2} int_0^s (int_0^a (1-a) dc + int_a^{1-s} (1-c) dc) da ds
    v5_quad = 0.0
    for s_u, ws_u in zip(u, wu):
        s_val = 0.5 * s_u
        ws = 0.5 * ws_u
        for a_u, wa_u in zip(u, wu):
            a_val = s_val * a_u
            wa = s_val * wa_u
            part1 = sum((a_val * wc_u) * (1.0 - a_val) for wc_u in wu)
            span2 = (1.0 - s_val) - a_val
            part2 = sum((span2 * wc_u) * (1.0 - (a_val + span2 * c_u))
                        for c_u, wc_u in zip(u, wu))
            v5_quad += 2.0 * ws * wa * (part1 + part2)
    em.check('V_5 = 5/48 matches quadrature', abs(float(v5) - v5_quad) < 1e-14)

    em.emit('v3_num', v3.numerator, note='Numerator of exact section volume V_k = 1/4 for n = 3')
    em.emit('v3_den', v3.denominator, note='Denominator of exact section volume V_k = 1/4 for n = 3')
    em.emit('v5_num', v5.numerator, note='Numerator of exact section volume V_k = 5/48 for n = 5')
    em.emit('v5_den', v5.denominator, note='Denominator of exact section volume V_k = 5/48 for n = 5')
    em.emit('i4_val', i4, fmt='.4f', note='Exact even-cycle radial integral I_4 = 4 asinh(1)^2')
    em.emit('c3_exact', c3, fmt='.4f', note='Exact leading constant C_3 = 9 sqrt(6) / (2 sqrt(pi))')
    em.emit('c4_exact', c4, fmt='.4f', note='Exact leading constant C_4 = 1024 sqrt(2) pi^{-3/2} asinh(1)^2')
    em.emit('c5_exact', c5, fmt='.4f', note='Exact leading constant C_5 = 625 sqrt(10) / (12 pi^{3/2})')

    # 2. Shell geometry checks for 3 <= n <= 8
    shell = check_shell_geometry()
    em.check('shell checks cover n = 3..8', len(shell) == 6)
    for n in range(3, 9):
        em.emit(f'shell_min_{n}', shell[n]['minimizers'],
                note=f'Grid minimizer count in {{0, 1/2, 1}}^n for n = {n}')

    # 3. Transfer-operator evaluations for table & hero figure
    em.check('ive(0, 1.0) precision check',
             abs(ive_all(1.0, 20)[0] - 0.4657596075936405) < 1e-12)
    em.check('transfer operator normalization at t = 0',
             abs(z_fourier_bessel(3, 1e-12, gl_k=24) - 1.0) < 1e-9)

    table_exps = {3.0: 'e3', 4.0: 'e4', 5.0: 'e5', 5.5: 'e55'}
    aux_exps = {2.0: 'e2', 2.5: 'e25', 3.5: 'e35', 4.5: 'e45'}
    curve_exps = [2.0, 2.5, 3.0, 3.5, 4.0, 4.5, 5.0, 5.5]
    curves = {}
    specs = [(3, c3, 1.5, 3), (4, c4, 1.5, 1), (5, c5, 2.5, 5)]
    for n, c_exact, lam, mult in specs:
        pts = []
        for p in curve_exps:
            t = 10.0 ** p
            z = z_fourier_bessel(n, t, gl_k=80)
            scale = (t ** (-lam)) * (log(t) ** (mult - 1))
            ratio = (z / scale) / c_exact
            pts.append(dict(exp=p, t=t, z=z, rescaled=z / scale, ratio=ratio,
                            t_pow_z=z * (t ** lam)))
            if p in table_exps:
                em.emit(f'ratio_n{n}_{table_exps[p]}', ratio, fmt='.4f',
                        note=f'Z_{n}(10^{p:g}) / (C_{n} t^{{-lambda_{n}}} (log t)^{{m_{n}-1}})')
            elif p in aux_exps:
                em.emit(f'ratio_n{n}_{aux_exps[p]}', ratio, fmt='.4f',
                        auxiliary=True,
                        note=f'Auxiliary curve point Z_{n}(10^{p:g}) ratio for hero plot')
        curves[str(n)] = pts

    # Polynomial leading-coefficient extraction for odd n = 3, 5 over t in [10^3, 10^5.5]
    fit3 = [pt for pt in curves['3'] if pt['exp'] >= 3.0]
    lead3 = poly_ols_leading([log(pt['t']) for pt in fit3],
                             [pt['t_pow_z'] for pt in fit3], 2)
    fit5 = [pt for pt in curves['5'] if pt['exp'] >= 3.0]
    lead5 = poly_ols_leading([log(pt['t']) for pt in fit5],
                             [pt['t_pow_z'] for pt in fit5], 4)

    em.check('n=3 polynomial fit matches exact C_3 within 0.2%',
             abs(lead3 / c3 - 1.0) < 2e-3)
    em.check('n=4 sampled grid ratios increase toward 1',
             all(a['ratio'] < b['ratio'] < 1.0
                 for a, b in zip(curves['4'][:-1], curves['4'][1:])))
    em.check('n=5 polynomial fit matches exact C_5 within 0.2%',
             abs(lead5 / c5 - 1.0) < 2e-3)

    em.emit('c3_fit', lead3, fmt='.4f',
            note='Fitted degree-2 log(t) leading coefficient for n = 3 over t in [10^3, 10^5.5]')
    em.emit('c5_fit', lead5, fmt='.4f',
            note='Fitted degree-4 log(t) leading coefficient for n = 5 over t in [10^3, 10^5.5]')
    em.emit('c3_fit_ratio', lead3 / c3, fmt='.4f',
            note='Ratio of fitted to exact leading coefficient for n = 3')
    em.emit('c5_fit_ratio', lead5 / c5, fmt='.4f',
            note='Ratio of fitted to exact leading coefficient for n = 5')

    em.save()


if __name__ == '__main__':
    main()
