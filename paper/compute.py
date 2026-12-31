"""Reproducible exact and numerical checks for ternary vs sign-weight Gram eigenvalues."""
from fractions import Fraction as Fr
import math
from math import comb, cos, exp, lgamma, log, pi, sqrt

from ouropen_emit import Emitter


def leggauss_pure(n):
    """Pure-Python Gauss-Legendre nodes and weights on [-1, 1] via Newton's method."""
    xs = []
    ws = []
    m = (n + 1) // 2
    for i in range(1, m + 1):
        z = cos(pi * (i - 0.25) / (n + 0.5))
        for _ in range(30):
            p1 = 1.0
            p2 = 0.0
            for j in range(1, n + 1):
                p3 = p2
                p2 = p1
                p1 = ((2.0 * j - 1.0) * z * p2 - (j - 1.0) * p3) / j
            pp = n * (z * p1 - p2) / (z * z - 1.0)
            dz = p1 / pp
            z -= dz
            if abs(dz) < 1e-15:
                break
        w = 2.0 / ((1.0 - z * z) * pp * pp)
        xs.append(-z)
        ws.append(w)
        if i != n + 1 - i:
            xs.append(z)
            ws.append(w)
    return xs, ws


def poly_table(N):
    """V[m][j] = [z^j](1-z)^m(1+z)^(N-m), exact integers."""
    rows = []
    for m in range(N + 1):
        p = [1]
        for s in [-1] * m + [1] * (N - m):
            p = [
                (p[i] if i < len(p) else 0) + s * (p[i - 1] if i else 0)
                for i in range(len(p) + 1)
            ]
        rows.append(p)
    return rows


def ell_exact(k, d, b):
    """Exact 2^-k sum_{u in {-1,1}^k} max(0, sum u - b) u_1..u_d."""
    tot = Fr(0)
    b_fr = Fr(b)
    for i in range(d + 1):
        for h in range(k - d + 1):
            s = k - 2 * (i + h)
            if s > b_fr:
                tot += (-1) ** i * comb(d, i) * comb(k - d, h) * (s - b_fr)
    return tot / (2 ** k)


def a_exact(n, k, b, d):
    """Exact normalized degree-d eigenvalue contribution a_d(k,b)."""
    if k < d:
        return Fr(0)
    return Fr(2 ** n * comb(k, d), comb(n, d)) * ell_exact(k, d, b) ** 2


def deg_eval_exact(n, atoms, d):
    return sum(Fr(p) * a_exact(n, k, b, d) for p, k, b in atoms)


def dual_max_exact(n, c_weights, ks):
    assert sum(c_weights.values()) == 1
    assert min(c_weights) >= 2 and min(c_weights.values()) >= 0
    return max(
        sum(w * a_exact(n, k, b, d) for d, w in c_weights.items())
        for k in ks
        for b in range(-k + 2, k, 2)
    )


def log_E(k, d):
    x, y = (d - 1) / 2.0, (k - d + 1) / 2.0
    return (
        lgamma(k + 1) - lgamma(d + 1) - lgamma(k - d + 1)
        + 2.0 * (lgamma(x) + lgamma(y) - lgamma(x + y))
        - log(4.0 * pi * pi)
    )


def log_R(z):
    return lgamma(z + 0.5) - lgamma(z)


def log_binom_prob(n, d):
    return lgamma(n + 1) - lgamma(d + 1) - lgamma(n - d + 1) - n * log(2.0)


def make_profile_quad():
    xs, ws = leggauss_pure(200)
    vv = [(x + 1.0) * 3.5 for x in xs]
    wv = [w * 3.5 for w in ws]
    v2 = [v * v for v in vv]

    def M_val(t):
        return sum(2.0 * exp(-2.0 * (t + u) ** 2) * w for u, w in zip(v2, wv))

    def dM_val(t):
        return sum(-8.0 * (t + u) * exp(-2.0 * (t + u) ** 2) * w for u, w in zip(v2, wv))

    return M_val, dM_val


def find_constants():
    M_val, dM_val = make_profile_quad()
    lo, hi = -2.0, 1.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if dM_val(mid) > 0.0:
            lo = mid
        else:
            hi = mid
    t_star = 0.5 * (lo + hi)
    M_star = M_val(t_star)
    C_star = 1.0 / (2.0 * M_star)
    ratio_const = pi * C_star / 2.0
    return M_val, dM_val, t_star, M_star, C_star, ratio_const


def explicit_ternary_lower(n, eps, tau, dM_val):
    """Matching-parity lower bound for the two-bias mixture of Section 4 (d >= 2)."""
    P = {}
    rt = sqrt(n)
    ks = [k for k in range(2, n + 1) if tau < (k - n / 2.0) / rt < 6.0]
    S = sum(-dM_val((k - n / 2.0) / rt) for k in ks)
    for k in ks:
        P[k] = (1.0 - eps) * (-dM_val((k - n / 2.0) / rt)) / S
    for i in range(1, 60):
        for par in (0, 1):
            k = min(n, int(n / 2.0 + i * rt + 1e-9))
            k -= (k - par) % 2
            if k >= 2:
                P[k] = P.get(k, 0.0) + eps * (2.0 ** -i) / 2.0
    items = sorted(P.items())
    best = float('inf')
    for d in range(2, n + 1):
        L = max(log_binom_prob(n, d), -600.0)
        tot = 0.0
        for k, prob in items:
            if k >= d and (k - d) % 2 == 0:
                e = log_E(k, d)
                if d % 2 == 1:
                    e += 2.0 * (log_R((d - 1) / 2.0) - log_R(k / 2.0))
                tot += prob * exp(e)
        best = min(best, tot * exp(-L))
    return best


def sign_law_value(n):
    """Exact eigenvalue minimum over d >= 2 for the Section 4 sign layer."""
    vals = []
    for d in range(2, n + 1):
        x, y = (d - 1) / 2.0, (n - d + 1) / 2.0
        lB = lambda p, q: lgamma(p) + lgamma(q) - lgamma(p + q)
        if n % 2 == 1:
            vals.append(
                n * log(2.0)
                + 2.0 * (lB(x, y + 0.5) if d % 2 == 0 else lB(x + 0.5, y))
                - log(4.0 * pi * pi)
            )
        else:
            vals.append(
                (n - 1) * log(2.0)
                + 2.0 * (lB(x, y) if d % 2 == 0 else lB(x + 0.5, y + 0.5) + log(2.0))
                - log(4.0 * pi * pi)
            )
    return exp(min(vals))


def main():
    e = Emitter()

    # 1. Exact knot polynomial formula for 2 <= k <= 12
    knot_checks = 0
    for k in range(2, 13):
        V = poly_table(k - 2)
        for d in range(2, k + 1):
            for j in range(k - 1):
                ok = ell_exact(k, d, k - 2 - 2 * j) == Fr(2 * V[d - 2][j], 2 ** k)
                if not ok:
                    e.check(f'knot_{k}_{d}_{j}', False)
                knot_checks += 1
    e.check('knot_formula_k_le_12', knot_checks > 0, f'{knot_checks} triples checked')
    e.emit('knot_triples', knot_checks, note='Exact rational knot triples checked for 2 <= k <= 12')

    # 2. Exact small-dimension primal and dual certificates (n = 3, 4, 5)
    e.check('n3_opt', dual_max_exact(3, {3: Fr(1)}, [2, 3]) == Fr(1, 2)
            and min(deg_eval_exact(3, [(Fr(1), 3, 1)], d) for d in range(4)) == Fr(1, 2))
    e.check('n4_opt', dual_max_exact(4, {3: Fr(1)}, [2, 3, 4]) == Fr(1, 4)
            and min(deg_eval_exact(4, [(Fr(1), 4, 2)], d) for d in range(5)) == Fr(1, 4))

    n5_table = [
        ((5, 3), (Fr(1, 8), Fr(1, 8), Fr(1, 8), Fr(1, 8))),
        ((5, 1), (Fr(9, 8), Fr(1, 8), Fr(1, 8), Fr(9, 8))),
        ((4, 2), (Fr(3, 10), Fr(1, 5), Fr(1, 10), Fr(0))),
        ((4, 0), (Fr(6, 5), Fr(0), Fr(2, 5), Fr(0))),
        ((3, 1), (Fr(3, 5), Fr(1, 5), Fr(0), Fr(0))),
        ((2, 0), (Fr(4, 5), Fr(0), Fr(0), Fr(0))),
    ]
    e.check(
        'n5_table_exact',
        all(tuple(a_exact(5, k, b, d) for d in (2, 3, 4, 5)) == row for (k, b), row in n5_table),
    )
    c5 = {3: Fr(135, 232), 4: Fr(90, 232), 5: Fr(7, 232)}
    n5_dual_scores = [
        sum(w * a_exact(5, k, b, d) for d, w in c5.items())
        for (k, b), _ in n5_table
    ]
    e.check(
        'n5_table_dual_scores',
        n5_dual_scores == [Fr(1, 8), Fr(9, 58), Fr(9, 58), Fr(9, 58), Fr(27, 232), Fr(0)],
    )
    at5 = [(Fr(20, 29), 4, 2), (Fr(5, 29), 4, 0), (Fr(4, 29), 5, 1)]
    evals5 = [deg_eval_exact(5, at5, d) for d in range(6)]
    e.check('n5_ternary_primal_dual',
            dual_max_exact(5, c5, [2, 3, 4, 5]) == Fr(9, 58)
            and evals5 == [Fr(249, 58), Fr(105, 58), Fr(33, 58), Fr(9, 58), Fr(9, 58), Fr(9, 58)])
    e.check('n5_sign_primal_dual',
            dual_max_exact(5, {3: Fr(1, 2), 4: Fr(1, 2)}, [5]) == Fr(1, 8)
            and min(a_exact(5, 5, 1, d) for d in range(6)) == Fr(1, 8))

    # 3. High-precision profile constants and ODE / Abel identity
    M_val, dM_val, t_star, M_star, C_star, ratio_const = find_constants()
    e.check('t_star_enclosure', -0.382476 < t_star < -0.382475)
    e.check('M_star_enclosure', 1.809917 < M_star < 1.809918)
    e.check('C_star_enclosure', 0.276255 < C_star < 0.276256)
    e.check('ratio_enclosure', 0.43394 < ratio_const < 0.43395)

    h = 1e-4
    ode_grid = [-4.0 + 7.0 * i / 49.0 for i in range(50)]
    ode_err = max(
        abs((dM_val(t + h) - dM_val(t - h)) / (2.0 * h) + 4.0 * t * dM_val(t) + 2.0 * M_val(t))
        for t in ode_grid
    )
    e.check('ode_check', ode_err < 1e-5, f'max_err={ode_err:.2e}')

    ux, uw = leggauss_pure(200)
    u = [(x + 1.0) * 2.0 for x in ux]
    wu = [w * 2.0 for w in uw]
    abel_err = max(
        abs(sum(2.0 * (-dM_val(x + q * q)) / pi * w for q, w in zip(u, wu)) - exp(-2.0 * x * x))
        for x in (-1.5, -0.5, t_star, 0.0, 0.7, 1.4)
    )
    e.check('abel_identity_check', abel_err < 1e-9, f'max_err={abel_err:.2e}')

    # 4. Floating-point matching-parity d>=2 lower-bound estimates (t_k < 6, tail i <= 59)
    #    vs the d>=2 minimum eigenvalue of the Section 4 sign-layer construction
    for n, eps in [(80, 0.10), (400, 0.05), (1600, 0.03)]:
        L_n = explicit_ternary_lower(n, eps, t_star, dM_val)
        S_n = sign_law_value(n)
        scaled = L_n * (n ** 0.75)
        ratio = L_n / S_n
        e.check(f'mixture_beats_sign_{n}', L_n > S_n)
        e.emit(f'mix_scaled_{n}', f'{scaled:.4f}', note=f'Floating-point approximation of n^(3/4) times matching-parity d>=2 lower-bound expression at n={n}, eps={eps}')
        e.emit(f'mix_ratio_{n}', f'{ratio:.2f}', note=f'Floating-point ratio of matching-parity d>=2 lower-bound expression to Section 4 sign-layer d>=2 minimum at n={n}')

    e.emit('t_star_7', f'{t_star:.7f}', note='Quadrature approximation of unique critical point t*')
    e.emit('M_star_7', f'{M_star:.7f}', note='Quadrature approximation of M(t*)')
    e.emit('C_star_7', f'{C_star:.7f}', note='Quadrature approximation of C* = 1/(2 M(t*))')
    e.emit('ratio_6', f'{ratio_const:.6f}', note='Quadrature approximation of pi C* / 2')
    e.emit('two_over_pi_4', f'{2.0 / pi:.4f}', note='Numerical value of 2/pi')
    e.emit('n5_gain_pct', f'{float(Fr(9, 58) / Fr(1, 8) - 1) * 100:.1f}', note='Percentage gain of T_5 = 9/58 over S_5 = 1/8')

    e.save()


if __name__ == '__main__':
    main()
