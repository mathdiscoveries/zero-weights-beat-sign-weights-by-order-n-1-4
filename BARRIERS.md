# Scope of the formalization

The library proves the nine results listed in `comparator.json` without external hypotheses. The asymptotics concern expected Gram matrices for sign and ternary weights. They give no convergence rate. Among the nine results, exact optima are stated only in dimensions three to five, for both alphabets. For n ≥ 3, consider W neurons with admissible activations and weights in a common alphabet A, either {−1,0,1} or {−1,1}. The least eigenvalue of the unnormalized sum of their feature outer products is at most W times the supremum of the least Gram eigenvalue per neuron for A.

The proof uses exact polynomial coefficients and finite convolution identities in place of the intermediate beta integral estimates. The numerical enclosures use integer arithmetic and an analytic error bound. The auxiliary numerical experiments supply no hypotheses.
