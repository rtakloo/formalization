### §5 • Smooth dyadic partition

`QuadraticTwists.DoublePoisson.Partition` requires smoothness, compact support inside the positive quadrant, nonnegativity and pointwise summation to one there. The construction `Dyadic.partition` gives an explicit such partition indexed by ℤ × ℤ using Mathlib's smooth step function S. Each factor at M = 2^m is S(2x/M−1) − S(x/M−1). It vanishes unless M/2 < x < 2M. At a given x > 0 at most two adjacent factors can contribute and they add to one, even when x equals a power of two. Thus at most four boxes contribute at any point of the quadrant.

`Dyadic.log_deriv` proves uniform bounds on all fixed orders of the t-derivative of the cutoff at x exp(bt) for all positive x and |b| ≤ 1. The proof changes to logarithmic coordinates and uses compact support of every derivative of one fixed bump. No external input beyond Mathlib enters this argument.
