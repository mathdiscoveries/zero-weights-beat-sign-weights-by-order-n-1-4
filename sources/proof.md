# Proof

Notation is that of `target.md`. C(a,i) is a binomial coefficient, zero unless 0 <= i <= a. For S a subset of {1,...,n}, chi_S(x) = prod_{i in S} x_i; for phi in R^X, phi^(S) = 2^(-n) sum_x phi(x)chi_S(x) and

    W_d(phi) = sum_{|S|=d} phi^(S)^2.

B(.,.) is the Beta function, and R(z) = Gamma(z+1/2)/Gamma(z), z > 0. Constants c, C, C_1, ... are positive and absolute. We write x_d = (d-n/2)/sqrt(n) for a degree d and t_k = (k-n/2)/sqrt(n) for a number k of nonzero weights.

**Idea.** For a sign layer, the tightest upper bound on lambda_min comes from the central degrees d near n/2, which are also the weakest degrees d >= 2 in the optimal sign-layer construction. A neuron with k nonzero weights has no mass on degrees d > k, while its maximum possible degree-d mass (attained or nearly attained by ReLU units with bias 0 or 1 of matching parity) on central degrees d just below k is much larger than the corresponding full-support bound at k = n. Balancing the two effects over k = n/2 + O(sqrt n) gives an Abel integral equation, which can be solved exactly.

## 1. Reduction to degrees

**(1.1) Upper bounds.** The vectors 2^(-n/2) chi_S are orthonormal, so lambda_min(K_nu) <= 2^(-n) E(sum_x phi(x)chi_S(x))^2 = 2^n E phi^(S)^2. Averaging over |S| = d,

    lambda_min(K_nu) * C(n,d) 2^(-n) <= E_nu W_d(phi),    0 <= d <= n.

**(1.2) Exact value for exchangeable layers.** Suppose that, given g and |w|_0 = k, w is uniform among the ternary vectors with k nonzero coordinates. Replacing w by (e_i w_i) with e in X does not change the law, so K_nu(ex,ey) = K_nu(x,y) and K_nu(x,y) is a function of (x_iy_i)_i. Hence every chi_S is an eigenvector. By permutation symmetry its eigenvalue depends only on |S|. By the computation in (1.1),

    lambda_min(K_nu) = min_{0<=d<=n} 2^n E_nu W_d(phi) / C(n,d).

**(1.3) One neuron.** Let |w|_0 = k. Then phi^(S) = 0 unless S lies in the support of w, and in that case phi^(S) = ± l_d(k,g), d = |S|, where

    l_d(k,g) = 2^(-k) sum_{u in {-1,1}^k} g(u_1+...+u_k) u_1...u_d.

So W_d(phi) = C(k,d) l_d(k,g)^2, which is 0 for d > k. Write l_d(k,b) for g(s) = max(0,s-b), and W_d(k,b) for the corresponding W_d.

**(1.4) Activations reduce to ReLU units.** Let g be in A. Taking the right-continuous version of g', on [-n,n] we have g(s) = alpha + gamma s + ∫ max(0,s-b) dkappa(b) with a signed measure kappa on (-n,n] of total mass |kappa| <= 1. If d >= 2 the affine part contributes 0 to l_d, so l_d(k,g) = ∫ l_d(k,b)dkappa(b). Also b -> l_d(k,b) (d >= 2) is continuous, affine between consecutive points of {-k,-k+2,...,k}, zero for b >= k, and zero for b <= -k (there the unit is affine on the relevant range). We call the points b in {-k+2,...,k-2} *knots*. Therefore, for d >= 2 and any seminorm of the form Q(g) = (sum_{d>=2} a_d W_d)^(1/2) with a_d >= 0 (k fixed),

    Q(g) <= max over knots b of Q(max(0,.-b)).                                   (1)

(This is used for k >= 2, where the set of knots is not empty.) Indeed Q is the Euclidean norm of a vector depending linearly on the l_d, so Q(g) <= ∫Q(max(0,.-b))d|kappa|(b), and the integrand is convex between consecutive points of {-k,...,k} and 0 at and beyond ±k. If k < d then W_d = 0; in particular k <= 1 contributes nothing for d >= 2.

## 2. An integral formula

**Lemma 1.** Let 2 <= d <= k and let b be a knot. Then

    |l_d(k,b)| = (1/pi) | ∫_0^{pi/2} sin^{d-2}(β) cos^{k-d}(β) cs_d(bβ) dβ |,

where cs_d = cos for even d and cs_d = sin for odd d.

*Proof.* Put N = k-2, m = d-2, b = N-2j with 0 <= j <= N. The signed count of u with i entries equal to -1, signed by u_1...u_d, is [z^i](1-z)^d(1+z)^(k-d), and k-2i-b = 2(j+1-i). Since sum_{r>=0}(r+1)z^r = (1-z)^(-2),

    l_d(k,b) = 2^(-k)·2·V,    V = [z^j](1-z)^m(1+z)^(N-m).

By Cauchy's formula on z = e^{2iβ}, |β| <= pi/2, with 1-z = -2i sinβ e^{iβ} and 1+z = 2cosβ e^{iβ},

    V = (1/pi) ∫_{-pi/2}^{pi/2} e^{-2ijβ}(1-z)^m(1+z)^(N-m)dβ = (2^N(-i)^m/pi) ∫_{-pi/2}^{pi/2} sin^mβ cos^{N-m}β e^{ibβ}dβ.

By parity in β the last integral is 2∫_0^{pi/2} sin^m cos^{N-m} cos(bβ) for even m, and 2i times the same integral with sin(bβ) for odd m. As 2^(-k)·2·2^N·2 = 1, the claim follows. ∎

For 2 <= d <= k put x = (d-1)/2, y = (k-d+1)/2, s = x+y = k/2, r = k-d, and

    I(k,d) = ∫_0^{pi/2} sin^{d-2}cos^{k-d} = B(x,y)/2,    E(k,d) = C(k,d) I(k,d)^2/pi^2.

**Consequences.** By Lemma 1 and (1), for every g in A,

    W_d(phi) <= E(k,d)    (2 <= d <= k).                                          (2)

Moreover
* for k, d even and b = 0:   W_d(k,0) = E(k,d);                                 (3)
* for k, d odd and b = 1:    W_d(k,1) = E(k,d) (R(x)/R(s))^2,                   (4)

the second because ∫sin^{d-1}cos^{k-d} = B(x+1/2,y)/2 and B(x+1/2,y)/B(x,y) = R(x)/R(s).

**Lemma 2 (size of E).** We have

    E(k,d) = (1/(4 pi^{3/2})) · s R(s) / ( x(x+1/2) R(x) R(y) ).                  (5)

*Proof.* The duplication formula Gamma(2z) = 2^(2z-1)Gamma(z)Gamma(z+1/2)/sqrt(pi) gives Gamma(k+1) = 2^(2s)Gamma(s+1/2)Gamma(s+1)/sqrt(pi), Gamma(d+1) = 2^(2x+1)Gamma(x+1)Gamma(x+3/2)/sqrt(pi), Gamma(r+1) = 2^(2y-1)Gamma(y)Gamma(y+1/2)/sqrt(pi). Insert these in C(k,d)[Gamma(x)Gamma(y)/Gamma(s)]^2/(4pi^2) and simplify. ∎

By log-convexity of Gamma,

    z/sqrt(z+1/2) <= R(z) <= sqrt(z).                                             (6)

(The upper bound is Gamma(z+1/2)^2 <= Gamma(z)Gamma(z+1); the lower one is Gamma(z+1)^2 <= Gamma(z+1/2)Gamma(z+3/2) = (z+1/2)Gamma(z+1/2)^2.)

Consequences of (5), (6):

(E1) If n/4 <= d <= k <= n, n >= 20, then E(k,d) <= C_1/(n sqrt(1+k-d)).

(E2) If |d-n/2| <= A sqrt n and |k-n/2| <= A n^{3/4} (A fixed), and r = k-d -> infinity, then E(k,d) = (1+o(1)) κ/(n sqrt r), uniformly, where κ = sqrt(2) pi^{-3/2}. Indeed s ~ x ~ n/4 and y ~ r/2, so (5) is asymptotic to (1/(4pi^{3/2}))(4/n)(2/r)^{1/2}.

(E3) If 2 <= d <= k <= n, d ≡ k (mod 2), and b = 0 (k even), b = 1 (k odd), then W_d(k,b) >= c_1/(n sqrt(1+k-d)). Indeed 4pi^{3/2} times (3) is at least s·[s/sqrt(s+1/2)]/(x(x+1/2) sqrt(x) sqrt(y)), and 4pi^{3/2} times (4) equals s R(x)/(x(x+1/2)R(y)R(s)) >= s·[x/sqrt(x+1/2)]/(x(x+1/2) sqrt(y) sqrt(s)). Since x <= x+1/2 = d/2 <= s and s >= 1, both are at least c/(s sqrt(y)), with s <= n/2 and y = (1+k-d)/2.

**Lemma 3 (adjacent degrees).** Let d >= 2, r = k-d >= 2 and g in A. Then

    W_d(phi)+W_{d+1}(phi) <= (1+η)^2 E(k,d),    η = ( 1/(r-1) + 4/(d+1) )^{1/2}.

*Proof.* By (1) let g be a ReLU unit at a knot b. Put f(β) = C(k,d)^{1/2} sin^{d-2}cos^{k-d}, h(β) = C(k,d+1)^{1/2} sin^{d-1}cos^{k-d-1}. By Lemma 1 there is an angle θ with

    pi (W_d+W_{d+1})^{1/2} = | ∫ [cosθ f cs_d(bβ) ± sinθ h cs_{d+1}(bβ)] dβ | <= ∫ (f^2cs_d(bβ)^2+h^2cs_{d+1}(bβ)^2)^{1/2}dβ <= ∫ max(f,h) dβ,

because cs_d^2+cs_{d+1}^2 = 1. Write h = uf, u = (r/(d+1))^{1/2} tanβ. Then ∫max(f,h) <= ∫f(1+|u-1|) <= ∫f · (1+(𝔼(u-1)^2)^{1/2}), where 𝔼 is the mean for the probability density proportional to f. Under it sin^2β has the Beta(x,y) law, so 𝔼tan^2β = x/(y-1) and 𝔼tanβ = B(x+1/2,y-1/2)/B(x,y) = R(x)/R(y-1/2) >= x/((x+1/2)(y-1/2))^{1/2} by (6). As r/(d+1) = (y-1/2)/(x+1),

    𝔼u^2 = (x/(x+1))·(y-1/2)/(y-1) <= 1 + 1/(2(y-1)) = 1+1/(r-1),
    𝔼u >= x/((x+1)(x+1/2))^{1/2} >= x/(x+1) = 1 - 2/(d+1).

So 𝔼(u-1)^2 <= 1/(r-1)+4/(d+1). Finally ∫f = pi E(k,d)^{1/2}. ∎

## 3. The function M: proof of (a)

M is smooth and positive, differentiation under the integral being allowed. Let J_a(t) = ∫_0^∞ s^a e^{-2(t+s)^2}ds, a > -1. Then M = J_{-1/2} and

    M' = -4(tM+J_{1/2}).                                                          (7)

Integrating d/ds[s^{1/2}e^{-2(t+s)^2}] over (0,∞) gives (1/2)M = 4(tJ_{1/2}+J_{3/2}) = -J_{1/2}'. Differentiating (7),

    M'' + 4tM' + 2M = 0.

At a critical point M'' = -2M < 0, so each critical point is a strict local maximum. Two of them would have a local minimum between them, so there is at most one. As t -> ±∞, M(t) -> 0 (for t -> -∞, split the integral at s = |t|/2). Since M > 0, M attains its maximum. So there is exactly one critical point t*, M' > 0 on (-∞,t*) and M' < 0 on (t*,∞). This proves (a).

**Abel identity.** By definition M'(t) = -∫_t^∞ G(u)(u-t)^{-1/2}du with G(u) = 4u e^{-2u^2}. For real x, Fubini's theorem (the double integral converges absolutely) and ∫_x^u (t-x)^{-1/2}(u-t)^{-1/2}dt = pi give

    ∫_x^∞ (-M'(t)) (t-x)^{-1/2} dt = pi ∫_x^∞ G(u)du = pi e^{-2x^2}.             (8)

Let p(t) = -M'(t)/M(t*) for t > t*, and p = 0 for t <= t*. This is a probability density with ∫_t^∞ p = M(t)/M(t*) for t >= t*. For a finite measure P on R put Ψ_P(x) = ∫_{(x,∞)} (t-x)^{-1/2}dP(t). By (8) and -M' <= 0 on (-∞,t*),

    Ψ_p(x) >= (pi/M(t*)) e^{-2x^2} = 2pi C* e^{-2x^2}  for all x,  with equality for x >= t*.    (9)

## 4. Two facts on binomials

(B1) Uniformly for |x_d| <= A (A fixed), C(n,d)2^{-n} = (1+o(1)) (2/(pi n))^{1/2} e^{-2x_d^2}. (de Moivre-Laplace.)

(B2) C(n,d)2^{-n} <= C_2 n^{-1/2} e^{-x_d^2} for all d. By symmetry let d >= n/2. If n is even and d = n/2+j, the ratio of C(n,d) to the central binomial is prod_{i=1}^j (1-(2i-1)/(n/2+i)) <= exp(-j^2/(n/2+j)) <= e^{-j^2/n}. If n is odd and d = (n+1)/2+j, it is prod_{i=1}^j (1-2i/((n+1)/2+i)) <= exp(-j(j+1)/n), and j(j+1) = n x_d^2-1/4.

## 5. Upper bound in (b), and (d)

**Lemma 4.** Let q >= 0 be continuous with compact support in R, and h_q(t) = ∫_{-∞}^t q(x)(t-x)^{-1/2}dx. Then, uniformly over all neurons (w,g), with k = |w|_0,

    Σ_{d} q(x_d)(W_d+W_{d+1}) <= κ n^{-3/4} ( h_q(t_k)+o(1) ).

*Proof.* Let supp q lie in [-A,A]. Only degrees d with |d-n/2| <= A sqrt n and d <= k matter. Let n be large, and split at r = k-d = n^{1/4}.

*r < n^{1/4}.* By (2) and (E1), W_d+W_{d+1} <= 2√2·C_1/(n sqrt(1+r)) (for r = 0 only W_d is present). The sum is at most C max(q) n^{-1}·n^{1/8} = o(n^{-3/4}).

*r >= n^{1/4} and k <= n/2+n^{3/4}.* By Lemma 3 (η -> 0 uniformly) and (E2), the sum is at most (1+o(1)) Σ_d q(x_d) κ/(n sqrt(k-d)) over these d. Here sqrt(k-d) = n^{1/4}(t_k-x_d)^{1/2} and the x_d have spacing h = n^{-1/2}. So this is (1+o(1)) κ n^{-3/4} times the Riemann sum h Σ_{d in D} q(x_d)(t_k-x_d)^{-1/2}, where D is the set of integers d with |x_d| <= A and t_k-x_d >= n^{-1/4}. If D is empty the sum is 0 <= h_q(t_k). Otherwise D = {d_0,...,d_1} is a contiguous block of integers. On each cell [x_d-h, x_d] (d in D) we have t_k-x >= t_k-x_d >= n^{-1/4} > 0, and q(x_d)(t_k-x_d)^{-1/2} - q(x)(t_k-x)^{-1/2} = (q(x_d)-q(x))(t_k-x)^{-1/2} + q(x_d)((t_k-x_d)^{-1/2}-(t_k-x)^{-1/2}). With ω the modulus of continuity of q on R, integrating the first term over [x_d-h, x_d] and summing over d in D gives at most ω(h) ∫_{x_{d_0}-h}^{x_{d_1}} (t_k-x)^{-1/2} dx = 2 ω(h)((t_k-x_{d_0}+h)^{1/2} - (t_k-x_{d_1})^{1/2}) <= 2 ω(h)(x_{d_1}-x_{d_0}+h)^{1/2} <= 2(2A+h)^{1/2} ω(h) (since sqrt(b)-sqrt(a) <= sqrt(b-a) for 0 < a <= b and [x_{d_0}-h, x_{d_1}] lies in [-A-h, A]). For the second term, on [x_d-h, x_d] we have 0 <= (t_k-x_d)^{-1/2}-(t_k-x)^{-1/2} <= (t_k-x_d)^{-1/2}-(t_k-x_{d-1})^{-1/2}, so integrating and telescoping over d_0 <= d <= d_1 gives at most max(q) h (t_k-x_{d_1})^{-1/2} <= max(q) n^{-1/2} n^{1/8} = max(q) n^{-3/8}. Since q >= 0 and x_{d_1} < t_k, the sum of the cell integrals is at most h_q(t_k). Thus the Riemann sum is at most h_q(t_k) + 2(2A+n^{-1/2})^{1/2} ω(n^{-1/2}) + max(q) n^{-3/8}. For fixed q (hence fixed A), all error terms are o(1) uniformly in k, and h_q(t_k) <= 2(2A)^{1/2} max(q) is bounded.

*k > n/2+n^{3/4}.* Then r >= n^{3/4}/2 for large n, and by (2), (E1) the sum is at most C max(q)·A n^{1/2}·n^{-1}·n^{-3/8} = o(n^{-3/4}). ∎

**Limit inequality.** Let nu_n be ternary layers and c >= 0 a finite number such that n^{3/4}lambda_min(K_{nu_n}) >= c-o(1) along a subsequence. Let P_n be the law of t_k, k = |w|_0, under nu_n. Pass to a further subsequence along which P_n converges vaguely to a measure P with P(R) <= 1. For q as in Lemma 4, (1.1) for d and d+1 gives

    lambda_min(K_{nu_n}) Σ_d q(x_d)[C(n,d)+C(n,d+1)]2^{-n} <= κ n^{-3/4}( ∫h_q dP_n+o(1) ).

By (B1) the sum on the left tends to 2(2/pi)^{1/2}∫q(x)e^{-2x^2}dx. The function h_q is continuous, vanishes to the left of supp q, and is O(t^{-1/2}) at +∞, so it vanishes at infinity and ∫h_q dP_n -> ∫h_q dP = ∫q Ψ_P dx. So 2c(2/pi)^{1/2}∫q e^{-2x^2}dx <= κ∫qΨ_P dx for all such q. As 2(2/pi)^{1/2}/κ = 2pi,

    Ψ_P(x) >= 2pi c e^{-2x^2}   for almost every x.                               (10)

Let t be real. Multiply (10) by (x-t)^{-1/2} and integrate over x > t. By Tonelli's theorem and ∫_t^u (x-t)^{-1/2}(u-x)^{-1/2}dx = pi,

    2pi c M(t) <= ∫_t^∞ Ψ_P(x)(x-t)^{-1/2}dx = pi P((t,∞)) <= pi.                (11)

(Here ∫_t^∞ e^{-2x^2}(x-t)^{-1/2}dx = M(t).) With t = t*, c <= 1/(2M(t*)) = C*. Hence limsup n^{3/4}T_n <= C*: otherwise layers nu_n with lambda_min(K_{nu_n}) >= T_n-1/n (or, if T_n were infinite, >= 1) would satisfy the hypothesis along a subsequence with some finite c > C*. This is the upper bound in (b).

**Proof of (d).** Let n^{3/4}lambda_min(K_{nu_n}) -> C*. Take any subsequence, and a further one with P_n -> P vaguely. Then (10), (11) hold with c = C*. At t = t* the two ends of (11) are equal, so P((t*,∞)) = 1. Hence P is a probability measure, no mass is lost, and P_n -> P weakly. Equality in (11) at t = t* also forces equality in (10) for almost every x > t*. So for every t >= t*

    pi P((t,∞)) = ∫_t^∞ 2pi C* e^{-2x^2}(x-t)^{-1/2}dx = 2pi C* M(t) = pi M(t)/M(t*).

The limit does not depend on the subsequence, so P_n converges weakly to this law. Then |w|_0/n = 1/2+t_k/sqrt n -> 1/2 in probability. ∎

## 6. Lower bound in (b)

All layers here are ReLU layers with w uniform given |w|_0 = k, with bias b = 0 if k is even and b = 1 if k is odd. So each is determined by the law of k, and lambda_min is given by (1.2).

**A robust layer.** Let n >= 6. For π in {0,1} and an integer t >= 1 let k_t^π be the largest integer of parity π that is <= min(n, n/2+t sqrt n). Choose π uniformly, independently t with probability 2^{-t}, and k = k_t^π. Let 2 <= d <= n and let π be the parity of d. For large t, k_t^π is the largest integer <= n of parity π, hence >= d. Let t be least with k_t^π >= d.

* If t >= 2, then k_{t-1}^π < d, so by parity d > min(n, n/2+(t-1)sqrt n), and as d <= n, x_d > t-1. Also k_t^π-d <= sqrt n. By (E3), E W_d >= (1/2)2^{-t}·c_1/(n sqrt(1+sqrt n)) >= c 2^{-|x_d|}n^{-5/4}.
* If t = 1, then 0 <= k_1^π-d <= (1-x_d)sqrt n, and by (E3) E W_d >= c n^{-5/4}(2+|x_d|)^{-1/2}.

In both cases, for all 2 <= d <= n,

    E W_d >= c_2 n^{-5/4} 2^{-|x_d|}(2+|x_d|)^{-1/2}.                             (12)

**The main layer.** Fix L > |t*|. Let k have probability proportional to p(t_k) over the integers k with t* < t_k <= L. The normalizing sum is (1+o(1)) sqrt n ∫_{t*}^L p <= (1+o(1)) sqrt n. Let |x_d| <= X with X < L fixed. By (3), (4) and (E2), and since (R(x)/R(s))^2 -> 1 when x, s ~ n/4 (by (6)), terms with k ≡ d (mod 2) and k-d >= n^{1/4} satisfy W_d(k,b) = (1+o(1))κ/(n sqrt(k-d)) uniformly. These k have spacing 2, i.e. spacing 2n^{-1/2} in t_k, and p is bounded and continuous on (t*,L]. As in the proof of Lemma 4 the resulting Riemann sums converge uniformly in |x_d| <= X, so

    E W_d >= (1-o(1)) (κ/2) n^{-5/4} ∫_{t*}^L 1[t>x_d] p(t)(t-x_d)^{-1/2}dt - o(n^{-5/4}).

(Factors: probability p(t_k)n^{-1/2}, size κ n^{-1}n^{-1/4}(t_k-x_d)^{-1/2}, and Σ over spacing 2n^{-1/2} gives n^{1/2}/2 times the integral.) The integral differs from Ψ_p(x_d) by at most (L-X)^{-1/2}∫_L^∞p =: δ_L, which tends to 0 as L -> ∞. By (9) and (B1), uniformly for |x_d| <= X,

    2^n E W_d/C(n,d) >= (1-o(1)) (pi n/2)^{1/2}e^{2x_d^2}(κ/2)n^{-5/4}(2pi C* e^{-2x_d^2}-δ_L-o(1))
                     >= n^{-3/4}( C* - C e^{2X^2}δ_L - o(1) ),                    (13)

since (pi/2)^{1/2}(κ/2)·2pi = 1.

**Degrees 0 and 1.** Let k >= 2 be even and b = 0. Since max(0,s) = (s+|s|)/2, and with s = u_1+...+u_k, E|s| >= |E(s u_1)| = 1, we get W_0 = (E|s|/2)^2 >= 1/4. The function x -> |<w,x>| is even, so the degree-one coefficients of phi are w_i/2 (that is, ± 1/2 on the support of w and 0 off it, with l_1(k,0) = 1/2) and W_1 = k/4 >= 1/2. In the robust layer k is even with probability 1/2 and then k >= 2. So 2^nE W_d/C(n,d) >= 2^n/(8n) for d = 0, 1.

**Mixture.** Let 0 < ε < 1 and take the mixture of (1-ε) times the main layer and ε times the robust layer. By (12) and (B2), for d >= 2,

    2^n E W_d/C(n,d) >= ε (c_2/C_2) n^{-3/4} e^{x_d^2}2^{-|x_d|}(2+|x_d|)^{-1/2},

which is >= C* n^{-3/4} if |x_d| >= X for a suitable X = X(ε). For |x_d| <= X and d >= 2 use (13) with L = L(ε,X) so large that C e^{2X^2}δ_L < ε. For d = 0, 1 the value is at least ε2^n/(8n). So liminf n^{3/4}T_n >= (1-ε)(C*-ε). Letting ε -> 0 proves (b). ∎

## 7. Sign layers: proof of (c)

*Upper bound.* For a sign layer k = n always. Let d = floor(n/2). By (1.1) for d and d+1 and Lemma 3,

    lambda_min(K_nu)[C(n,d)+C(n,d+1)]2^{-n} <= (1+o(1))E(n,d).

By (5), with s = n/2 and x, y ~ n/4, E(n,d) ~ (1/(4pi^{3/2}))(n/2)^{3/2}(4/n)^3 = 4·2^{1/2}pi^{-3/2}n^{-3/2}. The bracket times 2^{-n} is ~ 2(2/(pi n))^{1/2}. The quotient is 2/(pi n). So S_n <= (2/pi+o(1))/n.

*Lower bound.* Let w be uniform in X and independent of the bias b. So, given b, the weight w is uniform among the ternary vectors with n nonzero coordinates, which is the hypothesis of (1.2). We use (1.2), W_d/C(n,d) = l_d(n,b)^2, and Lemma 1. The function a -> B(a,σ-a) on (0,σ) is log-convex and symmetric, so it is at least B(σ/2,σ/2). By Stirling's formula, B(z,z) ~ 2pi^{1/2}·4^{-z}z^{-1/2}. Let x = (d-1)/2, y = (n-d+1)/2.

* n odd, b = 1. For d >= 2, l_d^2 equals (1/(4pi^2)) times B(x,y+1/2)^2 (d even) or B(x+1/2,y)^2 (d odd). So 2^n l_d^2 >= 2^n B(z,z)^2/(4pi^2) with z = (n+1)/4, and this is ~ 2^n·4pi·2^{-(n+1)}(4/n)/(4pi^2) = 2/(pi n).
* n even, b = 0 or 2 with probability 1/2 each, independently of w. For even d >= 2 use b = 0: 2^nE l_d^2 >= 2^{n-1}B(n/4,n/4)^2/(4pi^2) ~ 2/(pi n). For odd d >= 3 use b = 2 and sin2β = 2 sinβcosβ: l_d(n,2)^2 = B(x+1/2,y+1/2)^2/pi^2, so 2^nE l_d^2 >= 2^{n-1}B(z,z)^2/pi^2 with z = n/4+1/2, and this is ~ 2^{n-1}·4pi·2^{-n-2}(4/n)/pi^2 = 2/(pi n).
* Degrees 0, 1. For n even and b = 0, Section 6 gives l_0^2 >= 1/4 and l_1^2 = 1/4. For n odd and b = 1, let s' = u_2+...+u_n, which is even; then l_1 = (1/2)E[max(0,s')-max(0,s'-2)] >= P(s' >= 2) = (1-P(s'=0))/2 >= 1/4, and l_0 >= |l_1|. So these eigenvalues are at least 2^n/32.

Hence S_n >= (2/pi-o(1))/n. This proves (c), and the ratio statement follows with (b). ∎

## 8. Dimensions 3, 4, 5: proof of (e)

Put a_d(k,b) = 2^n C(k,d) l_d(k,b)^2/C(n,d) (zero for d > k). By (1.1), for weights c_d >= 0 on degrees d >= 2 with Σc_d = 1, lambda_min(K_nu) <= E Σ_d c_d 2^nW_d/C(n,d), and by (1) this is at most the maximum of Σ_d c_d a_d(k,b) over 2 <= k <= n and knots b. As l_d(k,-b) = ± l_d(k,b), b >= 0 suffices. From l_d(k,b) = 2^{1-k}[z^j](1-z)^{d-2}(1+z)^{k-d}, b = k-2-2j, one finds the following.

*n = 3.* Take c_3 = 1. Only k = 3 (b = 1) has a_3 != 0, and a_3(3,1) = 1/2. So T_3 <= 1/2. For the ReLU sign layer with uniform w in {-1,1}^3 and b = 1, a single vertex of the 3-cube is active with value 2, so all l_d = ± 1/4 and, by (1.2), all four eigenvalues are 8/16 = 1/2. So T_3 = S_3 = 1/2.

*n = 4.* Take c_3 = 1. The nonzero values are a_3(4,2) = 1/4 and a_3(3,1) = 1/4, while a_3(4,0) = 0. So T_4 <= 1/4. For the ReLU sign layer with uniform w in {-1,1}^4 and b = 2, a single vertex is active with value 2, so all l_d = ± 1/8 and, by (1.2), every eigenvalue is 16/64 = 1/4. So T_4 = S_4 = 1/4.

*n = 5.* The values are:

| (k,b) | a_2 | a_3 | a_4 | a_5 |
|---|---|---|---|---|
| (5,3) | 1/8 | 1/8 | 1/8 | 1/8 |
| (5,1) | 9/8 | 1/8 | 1/8 | 9/8 |
| (4,2) | 3/10 | 1/5 | 1/10 | 0 |
| (4,0) | 6/5 | 0 | 2/5 | 0 |
| (3,1) | 3/5 | 1/5 | 0 | 0 |
| (2,0) | 4/5 | 0 | 0 | 0 |

Take (c_3,c_4,c_5) = (135, 90, 7)/232. The weighted sums are, in the order of the table, 1/8, 9/58, 9/58, 9/58, 27/232, 0, all at most 9/58 = 36/232. So T_5 <= 9/58.

For the layer in (e), conditional on (k,b) the weight w is uniform among ternary vectors with k nonzero coordinates, so (1.2) applies; the eigenvalues in degrees 3, 4, 5 are (20/29)(1/5)+(4/29)(1/8) = 9/58, (20/29)(1/10)+(5/29)(2/5)+(4/29)(1/8) = 9/58 and (4/29)(9/8) = 9/58. In degree 2 the value is (20/29)(3/10)+(5/29)(6/5)+(4/29)(9/8) = 33/58. In degrees 0, 1 the part (4,0) alone gives at least (5/29)·32·(1/4) = 40/29 and (5/29)·32·1/5 = 32/29, by W_0 >= 1/4 and W_1 = k/4 = 1. So T_5 = 9/58.

For sign layers k = 5. Take c_3 = c_4 = 1/2: the values at b = 3, 1 are 1/8, so S_5 <= 1/8. The ReLU sign layer with uniform w in {-1,1}^5 and b = 1 has, by (1.2), the eigenvalues 9/8, 1/8, 1/8, 9/8 in degrees 2, 3, 4, 5 and, by Section 7, at least 2^5/16 = 2 in degrees 0, 1. So S_5 = 1/8 < 9/58. ∎

## 9. Role of the computation

The proof does not use a computer. `verify.py` checks, in exact rational arithmetic, the coefficient formula in Lemma 1 for k <= 12 and every entry, dual sum, per-degree eigenvalue, and primal/dual optimum of Section 8. In floating point it checks the eigenvalue reduction (1.2) on full matrices for n <= 6 (including the optimal layers of Section 8), Lemma 1 for k <= 40, Lemma 2, (2)-(4), and Lemma 3 for all k <= 90 (plus 300 random activations with slope variation at most 1, tested against (2) for k <= 10), the differential equation, constants, and Abel identity (8) of Section 3, matching-parity lower bounds for the explicit mixture of Section 6 across all degrees d >= 2 for n in {20, 40, 80, 400, 1600} (together with dual upper bounds for n <= 80), matching-parity lower contributions of the main component alone (using the exact odd-degree factor (R((d-1)/2)/R(k/2))^2 for odd d) at 122 sampled central degrees (61 even and 61 odd with |x_d| <= 1.5) for n = 10^5 and n = 10^6, and the sign-layer formulas of Section 7.
