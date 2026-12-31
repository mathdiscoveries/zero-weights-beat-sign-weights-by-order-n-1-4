# Prior work on neural kernels and optimal design

The following search leads come from the finding's literature log. The question here uses all sign vectors as inputs, optimizes over joint laws of weights and activations with slope variation at most one, and uses the expected feature outer product per neuron. Suppose the joint law is invariant under sign flips and permutations of the weight coordinates. For any mask of degree d, normalize its Walsh coefficient by the uniform probability on the cube. Its Gram eigenvalue is the expected square of that coefficient multiplied by 2^n.

## Kernel spectra and smallest eigenvalues

- A Fine-Grained Spectral Perspective on Neural Networks (arXiv:1907.10599)
- Tight Worst-Case Bounds for the Smallest Eigenvalue of ReLU NTK Gram Matrices (arXiv:2608.03368)
- Neural Networks with Sparse Activation Induced by Large Bias: Tighter Analysis with Bias-Generalized NTK (arXiv:2301.00327)
- Tight Bounds on the Smallest Eigenvalue of the Neural Tangent Kernel for Deep ReLU Networks (arXiv:2012.11654)

## Quantized and ternary networks

- "Lossless" Compression of Deep Neural Networks: A High-dimensional Neural Tangent Kernel Approach (arXiv:2403.00258)
- Why Quantization Improves Generalization: NTK of Binary Weight Neural Networks (arXiv:2206.05916)

## Learning parities

- Learning High-Degree Parities: The Crucial Role of the Initialization (arXiv:2412.04910)
- Hardness of Learning Fixed Parities with Neural Networks (arXiv:2501.00817)
- Hidden Progress in Deep Learning: SGD Learns Parities Near the Computational Limit (arXiv:2207.08799)
- Learning Parities with Neural Networks (arXiv:2002.07400)

## Krawtchouk polynomials and optimal design

- Sums of squares of Krawtchouk polynomials, Catalan numbers, and some algebras over the Boolean lattice (arXiv:1603.07023)
- E-optimal designs for second-order response surface models (arXiv:1403.3805)
- Gradient flow for finding E-optimal designs (arXiv:2601.14147)
