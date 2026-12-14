# Diagonal after adding the zero frequency

**[certain] Checked endpoint.** In §5 of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, the final Mellin integral following (5.6) evaluates a single sum. `QuadraticTwists.Arithmetic.DiagonalMellin.uniform` proves summability and

$$
\left|\sum_{(m,q)=1}\frac{V(um)}m-
c_q(C_q-\log u)\right|\le C K^{-A}.
$$

For all positive η and A the constant and starting weight are chosen before the arithmetic instance and positive integer u. The sole additional size restriction is u ≤ K^(1−η). There is no upper bound on the conductor. The unit test uses ZMod q, and index zero has zero contribution even for q = 1.

**External inputs.** `Inputs` requires a regularized Riemann zeta function Z(z) = z ζ(1+z) and a general contour theorem. The zeta assumptions are the ordinary Dirichlet series on Re z > 0, holomorphy of Z, polynomial growth on each fixed strip, Z(0) = 1 and Z′(0) equal to Euler's constant in the harmonic-sum normalization of `TraceError.euler`. The contour theorem concerns all holomorphic functions F of polynomial growth across a strip with a < 0 and upper real endpoint 2. It states that the difference of the upward integrals of exp(z²) F(z)/z², divided by 2πi, is F′(0). These inputs are standard zeta theory and the residue theorem. No twisted series evaluation, coefficient of a finite Euler product, or uniform estimate in q is assumed.

**Deductions.** `sift_series` removes one prime at a time by summing the multiples via an injective change of variable. `Zeta.principal` identifies the resulting series with the coprime series by the unit criterion. `sum_vertical` proves the exchange of sum and integral on the right line by norm summability at 3 and the integrable Gaussian envelope. `residue` calculates the derivative of the holomorphic numerator. In particular the product at zero is φ(q)/q and the derivative has the positive correction Σ log(p)/(p−1) multiplied by that product. The derivative of the complex Gamma function at a positive real point is identified with the real derivative by restriction and uniqueness.

**Uniformity.** Choose an integer B > A/η and K ≥ 4B. The removed Euler product on Re z ≥ −B has modulus at most q^B since 1+p^(B−1) ≤ p^B and the radical divides q. The inverse power of q in the Mellin factor cancels this coarse bound exactly. The Gamma recurrence from [MellinBounds](MellinBounds.md) and the integrated polynomial Gaussian majorant then give a constant times (u/K)^B. This argument avoids a divisor bound. [SquareTrace](SquareTrace.md) combines this estimate with Euler–Maclaurin and sums the divisor pairs.
