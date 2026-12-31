#!/usr/bin/env python3
"""Checks for: ternary versus sign weights, least Gram eigenvalue of random-feature layers.
Exact arithmetic (Fraction/int) where marked [exact]; otherwise floating point.
The theorems for n -> infinity rest on proof.md; this script tests its ingredients."""
import itertools, math, random, sys, time
from fractions import Fraction as Fr
from math import comb, lgamma, exp, log, pi, sqrt, sin, cos
import numpy as np

T0 = time.time()
def ok(name, cond, info=""):
    print(f"[{'ok' if cond else 'FAIL'}] {name} {info} ({time.time()-T0:.1f}s)", flush=True)
    if not cond:
        sys.exit(1)

def table(N):
    """V[m][j] = [z^j](1-z)^m(1+z)^(N-m), exact integers."""
    rows = []
    for m in range(N + 1):
        p = [1]
        for s in [-1] * m + [1] * (N - m):
            p = [(p[i] if i < len(p) else 0) + s * (p[i - 1] if i else 0) for i in range(len(p) + 1)]
        rows.append(p)
    return rows

def ell(k, d, b):
    """2^-k sum_u (sum u - b)_+ u_1..u_d, straight from the definition (grouped by entries -1)."""
    tot = Fr(0)
    for i in range(d + 1):
        for h in range(k - d + 1):
            s = k - 2 * (i + h)
            if s > b:
                tot += (-1) ** i * comb(d, i) * comb(k - d, h) * (s - Fr(b))
    return tot / 2 ** k

# ---------- 1. diagonalization and knot formula ----------
def lawK(n, atoms):
    """2^n x 2^n matrix K = E phi phi^T; atoms = [(prob,k,b)], w uniform conditional on (k,b)."""
    X = np.array(list(itertools.product([1, -1], repeat=n)), dtype=np.int64)
    K = np.zeros((2 ** n, 2 ** n))
    W = np.array(list(itertools.product([-1, 0, 1], repeat=n)), dtype=np.int64)
    nz = np.abs(W).sum(1)
    for p, k, b in atoms:
        w = W[nz == k]
        F = np.maximum(0, X @ w.T - b).astype(float)
        K += float(p) / len(w) * F @ F.T
    return K

def lam_exact(n, atoms):
    return min(sum(Fr(p) * 2 ** n * comb(k, d) * ell(k, d, b) ** 2 for p, k, b in atoms if k >= d) / comb(n, d)
               for d in range(n + 1))

bad = 0
for k in range(2, 13):
    V = table(k - 2)
    for d in range(2, k + 1):
        for j in range(k - 1):
            bad += ell(k, d, k - 2 - 2 * j) != Fr(2 * V[d - 2][j], 2 ** k)
        bad += ell(k, d, k) != 0 or ell(k, d, -k) != 0 or ell(k, d, -k - 1) != 0
ok("knot formula, k<=12 [exact]", bad == 0)
rng = random.Random(1)
err = 0
for n in (3, 4, 5, 6):
    for _ in range(3):
        at = [(Fr(1, 3), rng.randint(1, n), Fr(rng.randint(-2 * n, 2 * n), 2)) for _ in range(3)]
        err = max(err, abs(np.linalg.eigvalsh(lawK(n, at))[0] - float(lam_exact(n, at))))
ok("least eigenvalue of the full matrix equals min over degrees, n<=6", err < 1e-10, f"err={err:.1e}")

# ---------- 2. integral formula, envelope, pair bound ----------
def lE(k, d):
    """log E(k,d), E = C(k,d) B(x,y)^2/(4 pi^2)."""
    x, y = (d - 1) / 2, (k - d + 1) / 2
    return (lgamma(k + 1) - lgamma(d + 1) - lgamma(k - d + 1)
            + 2 * (lgamma(x) + lgamma(y) - lgamma(x + y)) - log(4 * pi * pi))
def lR(z): return lgamma(z + .5) - lgamma(z)
def R(z): return exp(lR(z))
g, wt = np.polynomial.legendre.leggauss(200)
beta, wt = (g + 1) * pi / 4, wt * pi / 4
e1 = 0
for k in range(2, 41):
    V = table(k - 2)
    for d in range(2, k + 1):
        f = np.sin(beta) ** (d - 2) * np.cos(beta) ** (k - d) * wt
        for j in range(k - 1):
            b = k - 2 - 2 * j
            I = (f * (np.cos(b * beta) if d % 2 == 0 else np.sin(b * beta))).sum() / pi
            e1 = max(e1, abs(abs(I) - abs(V[d - 2][j]) / 2 ** (k - 1)))
ok("integral formula for the Fourier coefficients, k<=40", e1 < 1e-12, f"err={e1:.1e}")
worst = -9; eqerr = 0; pair = -9; clos = 0
for k in range(2, 91):
    V = table(k - 2)
    for d in range(2, k + 1):
        s, x, y = k / 2, (d - 1) / 2, (k - d + 1) / 2
        clos = max(clos, abs(exp(-lE(k, d)) * s * R(s) / (x * (x + .5) * R(x) * R(y)) / (4 * pi ** 1.5) - 1))
        E = exp(lE(k, d)); r = k - d
        W = [comb(k, d) * (v / 2 ** (k - 1)) ** 2 for v in V[d - 2]]
        worst = max(worst, max(W) / E - 1)
        if k % 2 == 0 and d % 2 == 0: eqerr = max(eqerr, abs(W[k // 2 - 1] / E - 1))
        if k % 2 and d % 2: eqerr = max(eqerr, abs(W[(k - 3) // 2] / E / (R(x) / R(s)) ** 2 - 1))
        if r >= 2:
            W2 = [comb(k, d + 1) * (v / 2 ** (k - 1)) ** 2 for v in V[d - 1]]
            eta = sqrt(1 / (r - 1) + 4 / (d + 1))
            pair = max(pair, max(a + c for a, c in zip(W, W2)) / (E * (1 + eta) ** 2))
ok("W_d <= E(k,d) at all knots, k<=90", worst < 1e-9, f"max excess={worst:.1e}")
ok("values at b=0 (k,d even) and b=1 (k,d odd), k<=90", eqerr < 1e-9, f"err={eqerr:.1e}")
ok("closed form of E(k,d), k<=90", clos < 1e-9, f"err={clos:.1e}")
ok("pair bound W_d+W_(d+1) <= (1+eta)^2 E, k<=90", pair <= 1 + 1e-9, f"max ratio={pair:.4f}")

# random activations with TV(g')<=1 obey the same envelope
wr = -9
for _ in range(300):
    k = rng.randint(3, 10); m = rng.randint(1, 5)
    c = [rng.uniform(-1, 1) for _ in range(m)]; S = sum(map(abs, c)); bs = [Fr(rng.randint(-10 * k, 10 * k), 10) for _ in c]
    for d in range(2, k + 1):
        l = sum(ci / S * float(ell(k, d, b)) for ci, b in zip(c, bs))
        wr = max(wr, comb(k, d) * l * l / exp(lE(k, d)))
ok("300 random activations with slope variation at most 1 obey W_d <= E(k,d)", wr <= 1 + 1e-9, f"max ratio={wr:.4f}")

# ---------- 3. exact small cases (every entry and claim of Section 8) ----------
def a(n, k, b, d): return Fr(2 ** n * comb(k, d), comb(n, d)) * ell(k, d, b) ** 2 if k >= d else Fr(0)
def deg_eval(n, atoms, d):
    return sum(Fr(p) * a(n, k, b, d) for p, k, b in atoms)
def dual(n, c, ks):   # c: degree -> weight, sum 1, degrees >= 2; knots suffice by convexity
    assert sum(c.values()) == 1 and min(c) >= 2 and min(c.values()) >= 0
    return max(sum(w * a(n, k, b, d) for d, w in c.items()) for k in ks for b in range(-k, k + 1, 2))

# Check n=3, 4 individual values stated in Section 8
ok("n=3: Section 8 entries and all eigenvalues [exact]",
   a(3, 3, 1, 3) == Fr(1, 2)
   and all(a(3, k, b, 3) == 0 for k in (2, 3) for b in range(-k + 2, k, 2) if (k, abs(b)) != (3, 1))
   and all(abs(ell(3, d, 1)) == Fr(1, 4) and a(3, 3, 1, d) == Fr(1, 2) for d in range(4)))
ok("n=4: Section 8 entries and all eigenvalues [exact]",
   a(4, 4, 2, 3) == Fr(1, 4) and a(4, 3, 1, 3) == Fr(1, 4) and a(4, 4, 0, 3) == 0
   and all(a(4, k, b, 3) == 0 for k in (2, 3, 4) for b in range(-k + 2, k, 2) if (k, abs(b)) not in ((4, 2), (3, 1)))
   and all(abs(ell(4, d, 2)) == Fr(1, 8) and a(4, 4, 2, d) == Fr(1, 4) for d in range(5)))

# Check every entry of the n=5 table, dual sums, and per-degree eigenvalues in Section 8
n5_table = [
    ((5, 3), (Fr(1, 8), Fr(1, 8), Fr(1, 8), Fr(1, 8))),
    ((5, 1), (Fr(9, 8), Fr(1, 8), Fr(1, 8), Fr(9, 8))),
    ((4, 2), (Fr(3, 10), Fr(1, 5), Fr(1, 10), Fr(0))),
    ((4, 0), (Fr(6, 5), Fr(0), Fr(2, 5), Fr(0))),
    ((3, 1), (Fr(3, 5), Fr(1, 5), Fr(0), Fr(0))),
    ((2, 0), (Fr(4, 5), Fr(0), Fr(0), Fr(0))),
]
ok("n=5: all 24 table entries a_d(k,b) [exact]",
   all(tuple(a(5, k, b, d) for d in (2, 3, 4, 5)) == row for (k, b), row in n5_table))
c5 = {3: Fr(135, 232), 4: Fr(90, 232), 5: Fr(7, 232)}
n5_dual_sums = [sum(w * a(5, k, b, d) for d, w in c5.items()) for (k, b), _ in n5_table]
ok("n=5: dual weighted sums in table order [exact]",
   n5_dual_sums == [Fr(1, 8), Fr(9, 58), Fr(9, 58), Fr(9, 58), Fr(27, 232), Fr(0)])
at5 = [(Fr(20, 29), 4, 2), (Fr(5, 29), 4, 0), (Fr(4, 29), 5, 1)]
ok("n=5: per-degree eigenvalues of optimal ternary layer [exact]",
   [deg_eval(5, at5, d) for d in (2, 3, 4, 5)] == [Fr(33, 58), Fr(9, 58), Fr(9, 58), Fr(9, 58)]
   and Fr(5, 29) * a(5, 4, 0, 0) >= Fr(40, 29) and Fr(5, 29) * a(5, 4, 0, 1) >= Fr(32, 29)
   and deg_eval(5, at5, 0) >= Fr(40, 29) and deg_eval(5, at5, 1) >= Fr(32, 29))
ok("n=5: per-degree eigenvalues of optimal sign layer [exact]",
   [a(5, 5, 1, d) for d in (2, 3, 4, 5)] == [Fr(9, 8), Fr(1, 8), Fr(1, 8), Fr(9, 8)]
   and a(5, 5, 1, 0) >= 2 and a(5, 5, 1, 1) >= 2)

for n, c, at, val in [
    (3, {3: Fr(1)}, [(1, 3, 1)], Fr(1, 2)),
    (4, {3: Fr(1)}, [(1, 4, 2)], Fr(1, 4)),
    (5, c5, at5, Fr(9, 58))]:
    ok(f"n={n}: ternary maximum = {val} [exact primal and dual]", dual(n, c, range(2, n + 1)) == val == lam_exact(n, at))
    ok(f"n={n}: full matrix", abs(np.linalg.eigvalsh(lawK(n, at))[0] - float(val)) < 1e-12)
ok("n=5: sign-weight maximum = 1/8 [exact]", dual(5, {3: Fr(1, 2), 4: Fr(1, 2)}, [5]) == Fr(1, 8) == lam_exact(5, [(1, 5, 1)]))
ok("n=5: sign-weight full matrix", abs(np.linalg.eigvalsh(lawK(5, [(1, 5, 1)]))[0] - 1 / 8) < 1e-12)

# ---------- 4. the constant ----------
vv, wv = np.polynomial.legendre.leggauss(400); vv = (vv + 1) * 3.5; wv = wv * 3.5
def M(t): return float((2 * np.exp(-2 * (t + vv ** 2) ** 2) * wv).sum())
def dM(t): return float((-8 * (t + vv ** 2) * np.exp(-2 * (t + vv ** 2) ** 2) * wv).sum())
lo, hi = -2.0, 1.0
for _ in range(80):
    mid = (lo + hi) / 2
    lo, hi = (mid, hi) if dM(mid) > 0 else (lo, mid)
tau = (lo + hi) / 2; Ms = M(tau); C = 1 / (2 * Ms)
h = 1e-4
ode = max(abs((dM(t + h) - dM(t - h)) / (2 * h) + 4 * t * dM(t) + 2 * M(t)) for t in np.linspace(-4, 3, 50))
ok("M''+4tM'+2M=0", ode < 1e-5, f"err={ode:.1e}")
ok("M' changes sign once on [-6,3]", all((dM(t) > 0) == (t < tau) for t in np.linspace(-6, 3, 901) if abs(t - tau) > 1e-9))
ok("constants", abs(tau + 0.382475) < 1e-6 and abs(C - 0.276256) < 1e-6 and abs(pi * C / 2 - 0.433941) < 1e-6,
   f"tau*={tau:.6f} M*={Ms:.6f} C*={C:.6f} pi C*/2={pi*C/2:.6f}")
u, wu = np.polynomial.legendre.leggauss(300); u = (u + 1) * 2; wu = wu * 2
ab = max(abs(sum(2 * -dM(x + q * q) / pi * w for q, w in zip(u, wu)) - exp(-2 * x * x)) for x in (-1.5, -.5, tau, 0, .7, 1.4))
ok("Abel identity", ab < 1e-9, f"err={ab:.1e}")

# ---------- 5. finite n: sandwich the ternary optimum ----------
def lb(n, d): return lgamma(n + 1) - lgamma(d + 1) - lgamma(n - d + 1) - n * log(2)
def design(n, eps):
    P = {}
    t = lambda k: (k - n / 2) / sqrt(n)
    ks = [k for k in range(2, n + 1) if tau < t(k) < 6]
    S = sum(-dM(t(k)) for k in ks)
    for k in ks: P[k] = (1 - eps) * -dM(t(k)) / S
    for i in range(1, 60):
        for par in (0, 1):
            k = min(n, int(n / 2 + i * sqrt(n) + 1e-9)); k -= (k - par) % 2
            P[k] = P.get(k, 0) + eps * 2.0 ** -i / 2
    return P
def primal(n, eps):
    P = design(n, eps); best = 1e9
    items = sorted(P.items())
    # degrees 0,1 are exponentially large (proof, Section 6); matching parities alone give a lower bound
    for d in range(2, n + 1):
        L = lb(n, d); tot = 0
        L = max(L, -600.0)     # raising L only lowers the computed value
        for k, p in items:
            if k >= d and (k - d) % 2 == 0:
                e = lE(k, d)
                if d % 2: e += 2 * (lR((d - 1) / 2) - lR(k / 2))
                tot += p * exp(e)
        best = min(best, tot * exp(-L))
    return best
def dualbound(n, tables, signs=False):
    w = {}
    d0 = n / 2 + tau * sqrt(n)
    for d in range(2, n + 1):
        if signs: w[d] = 1.0 if d in (n // 2, n // 2 + 1) else 0.0
        else: w[d] = 0.0 if d <= d0 else exp(lb(n, d)) / sqrt(d - d0 + .5)
    S = sum(w.values()); best = 0
    for k in ([n] if signs else range(2, n + 1)):
        V = tables[k]; tot = np.zeros(k - 1)
        for d in range(2, k + 1):
            if w[d]: tot += w[d] / S * (comb(k, d) / comb(n, d)) * 2.0 ** n * V[d - 2] ** 2
        best = max(best, tot.max())
    return best
tabs = {k: np.array([[v / 2 ** (k - 1) for v in row] for row in table(k - 2)]) for k in range(2, 81)}
for n in (20, 40, 80):
    U = dualbound(n, tabs); L = primal(n, .1); B = dualbound(n, tabs, True)
    ok(f"n={n}: design <= dual bound; design vs sign weights", L <= U and (n < 80 or L > B),
       f"n^.75*[{L*n**.75:.4f},{U*n**.75:.4f}], sign upper bound*n={B*n:.4f}")
vals = []
for n, eps in ((400, .05), (1600, .03)):
    L = primal(n, eps); vals.append(L * n ** .75)
    ok(f"n={n}: explicit law beats 2/(pi n)", L > 2 / (pi * n), f"n^.75*lambda={vals[-1]:.4f} ratio to sign={L*pi*n/2:.3f}")
# sampled lower contributions of the main component alone (matching parities only, both even and odd central degrees)
for n in (10 ** 5, 10 ** 6):
    rt = sqrt(n); K = [k for k in range(int(n / 2 + tau * rt) + 1, int(n / 2 + 4 * rt))]
    ka = np.array(K, dtype=np.int64); p = np.array([-dM((k - n / 2) / rt) for k in K]); p /= p.sum()
    lR_k = np.array([lR(k / 2) for k in K])
    d_lo = math.ceil(n / 2 - 1.5 * rt); d_hi = math.floor(n / 2 + 1.5 * rt)
    lo_e = d_lo + (d_lo % 2); hi_e = d_hi - (d_hi % 2)
    lo_o = d_lo + (1 - d_lo % 2); hi_o = d_hi - (1 - d_hi % 2)
    best_even, best_odd = 9.0, 9.0
    seen_e, seen_o = set(), set()
    for x in np.linspace(-1.5, 1.5, 61):
        target = n / 2 + x * rt
        de = min(hi_e, max(lo_e, 2 * round(target / 2)))
        do = min(hi_o, max(lo_o, 2 * round((target - 1) / 2) + 1))
        seen_e.add(de); seen_o.add(do)
        for d in (de, do):
            sel = (ka >= d) & ((ka - d) % 2 == 0)
            if d % 2:
                lRd = lR((d - 1) / 2)
                tot = sum(pp * exp(lE(int(k), d) + 2.0 * (lRd - lrk))
                          for pp, k, lrk in zip(p[sel], ka[sel], lR_k[sel]))
                best_odd = min(best_odd, tot * exp(-lb(n, d)))
            else:
                tot = sum(pp * exp(lE(int(k), d)) for pp, k in zip(p[sel], ka[sel]))
                best_even = min(best_even, tot * exp(-lb(n, d)))
    assert len(seen_e) == 61 and len(seen_o) == 61 and all(abs((d - n / 2) / rt) <= 1.5 for d in seen_e | seen_o)
    ok(f"n={n}: main-component matching-parity lower contributions at 122 sampled central degrees (61 even, 61 odd)",
       abs(best_even * n ** .75 / C - 1) < .1 and abs(best_odd * n ** .75 / C - 1) < .1,
       f"even={best_even*n**.75:.4f} odd={best_odd*n**.75:.4f} vs C*={C:.4f}")

# ---------- 6. sign weights: 2/(pi n) ----------
def signval(n):
    v = []
    for d in range(2, n + 1):
        x, y = (d - 1) / 2, (n - d + 1) / 2
        lB = lambda p, q: lgamma(p) + lgamma(q) - lgamma(p + q)
        if n % 2: v.append(n * log(2) + 2 * (lB(x, y + .5) if d % 2 == 0 else lB(x + .5, y)) - log(4 * pi * pi))
        else: v.append(n * log(2) - log(2) + 2 * (lB(x, y) if d % 2 == 0 else lB(x + .5, y + .5) + log(2)) - log(4 * pi * pi))
    return exp(min(v))
ex = 0
for n in range(3, 15):
    at = [(1, n, 1)] if n % 2 else [(Fr(1, 2), n, 0), (Fr(1, 2), n, 2)]
    direct = min(sum(Fr(p) * a(n, k, b, d) for p, k, b in at) for d in range(2, n + 1))
    ex = max(ex, abs(float(direct) / signval(n) - 1))
ok("sign-weight closed forms, n<=14", ex < 1e-10, f"err={ex:.1e}")
q = [signval(n) * n * pi / 2 for n in (10001, 10000)]
ok("sign-weight laws give 2/(pi n) asymptotically", all(abs(z - 1) < 1e-3 for z in q), str([round(z, 5) for z in q]))
eu = exp(lE(10000, 5000)) * (1 + sqrt(1 / 4999 + 4 / 5001)) ** 2 / (exp(lb(10000, 5000)) + exp(lb(10000, 5001)))
ok("sign-weight upper bound at n=10000", 1 - 1e-3 < eu * 10000 * pi / 2 < 1.1, f"ratio={eu*10000*pi/2:.4f}")
print("ALL CHECKS PASSED", f"{time.time()-T0:.1f}s")
