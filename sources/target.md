# Zero weights and the least Gram eigenvalue of a random-feature layer on the cube

## Definitions

Let n >= 3 and X = {-1,1}^n.

**Activations.** Let A be the set of all functions g: R -> R that are locally absolutely continuous and whose derivative agrees almost everywhere with a function of total variation at most 1 on R. Every ReLU unit g(s) = max(0, s-b), b real, belongs to A, and so does every sum of an affine function and an element of A.

**Neurons and layers.** A *neuron* is a pair (w,g) with w in {-1,0,1}^n and g in A; it computes the feature vector phi in R^X, phi(x) = g(w_1x_1+...+w_nx_n). A *ternary layer* is a probability law nu on neurons for which every phi(x) is a random variable with finite second moment. No independence between w and g is assumed. Its Gram matrix (per neuron) is the 2^n x 2^n matrix

    K_nu = E_nu[ phi phi^T ],     K_nu(x,y) = E_nu[ g(<w,x>) g(<w,y>) ].

A *sign layer* is a ternary layer with w in {-1,1}^n almost surely. A *ReLU layer* is one with g(s) = max(0,s-b), b random. Let |w|_0 be the number of nonzero coordinates of w, and lambda_min the smallest eigenvalue. Put

    T_n = sup { lambda_min(K_nu) : nu a ternary layer },
    S_n = sup { lambda_min(K_nu) : nu a sign layer }.

(For a finite layer with neurons 1,...,W, the empirical law gives lambda_min(sum_i phi_i phi_i^T) <= W T_n, and <= W S_n if all weights are signs.)

**The constant.** For real t let

    M(t) = integral_0^infinity s^(-1/2) exp(-2(t+s)^2) ds.

## Theorem

(a) **The constant is well defined.** M has exactly one critical point t* on R, and it is the strict global maximum of M. Put C* = 1/(2 M(t*)). (Numerically t* = -0.382475..., M(t*) = 1.809917..., C* = 0.276255....)

(b) **Ternary layers.** As n -> infinity,

    T_n = (C* + o(1)) n^(-3/4).

The lower bound is achieved by ReLU layers that use only the biases b = 0 and b = 1.

(c) **Sign layers.** As n -> infinity,

    S_n = (2/pi + o(1)) n^(-1).

Consequently T_n / S_n = (pi C*/2 + o(1)) n^(1/4), where pi C*/2 = 0.43394....

(d) **Optimal sparsity.** Let nu_n be ternary layers with n^(3/4) lambda_min(K_{nu_n}) -> C*. Then, under nu_n, the random variable (|w|_0 - n/2)/sqrt(n) converges in distribution to the law on (t*, infinity) with

    P(T > t) = M(t)/M(t*),   t >= t*.

In particular |w|_0/n -> 1/2 in probability: asymptotically optimal layers have about half of their weights equal to zero, whatever activations from A they use.

(e) **Small dimensions.** T_3 = S_3 = 1/2 and T_4 = S_4 = 1/4, but

    T_5 = 9/58 > 1/8 = S_5.

T_5 is attained by the ReLU layer in which (|w|_0, b) equals (4,2), (4,0), (5,1) with probabilities 20/29, 5/29, 4/29, and conditional on (|w|_0, b), w is uniform among the ternary vectors with |w|_0 nonzero coordinates.
