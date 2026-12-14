# The square trace through the end of §5

The reference is Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, (5.2)–(5.10). In [SquareTrace](../../QuadraticTwists/SquareTrace.lean), `moment J r` is the complex harmonic sum of the central squares times the normalized eigenvalue at r. The main term is

$$
4 c_q\,\frac{\chi(r)\tau(r)}{\sqrt r}
\left(C_q-\tfrac12\log r\right).
$$

For positive sign, K ≥ 6 and every positive r, `equality` gives the exact identity

$$
\text{moment}=\text{main}+\text{nonzero}+\text{Diagonal.error}.
$$

For each η,A > 0, `uniform` bounds the final error by $C K^{-A}$ for all $1\le r\le K^{1-\eta}$ and sufficiently large K. Both constants precede the arithmetic instance. This particular estimate has no upper bound on q. It gives no cancellation in `nonzero`, which carries the remaining problem in (2.1).

## Trace and convergence

1. [SecondStart](../../QuadraticTwists/SecondStart.lean) retains the original truncation $um<N,\ n<N$ with $uv=r$. [Diagonal](../../QuadraticTwists/Diagonal.lean) passes to the diagonal $n=vm$ keeping both inequalities. The vertical line at 2 gives an absolutely summable majorant. [OffSeries](OffSeries.md) and [Original](../../QuadraticTwists/Original.lean) prove absolute convergence and identify the remaining series with the lattice kernel including the factor $2\pi(-1)^{K/2}$.
2. The [kernel](Kernel.md) is smooth on the positive quadrant. Use the [partition](Dyadic.md) before [double Poisson](DoublePoisson.md). [Transform](../../QuadraticTwists/Transform.lean) sums over nonzero Fourier pairs within a box, then over boxes, then over positive moduli $c=k+1$. This order avoids an assumption of absolute summability over the whole transformed spectrum. For each $u\mid r$ the outer multiplier is $4\chi(u)2\pi(-1)^{K/2}/\sqrt u$.
3. [Gauss.data](../../QuadraticTwists/Primitive.lean) constructs the [primitive data](Poisson.md) from the actual twist. The positive additive phase corresponds to evaluating the discrete Fourier transform at the negative frequency. See David Loeffler's [Mathlib 4.19.0 DFT file](https://github.com/leanprover-community/mathlib4/blob/v4.19.0/Mathlib/Analysis/Fourier/ZMod.lean), `DirichletCharacter.IsPrimitive.fourierTransform_eq_inv_mul_gaussSum` and `ZMod.dft_dft`. The quadratic inverse identity and the second transform yield the Gauss square $q\chi(-1)$ and norm $\sqrt q$, including q = 1. The origin survives only at c = q. The sign and [Bessel complement](Complement.md) give the additional integral in (5.6).
4. The [Euler–Maclaurin error](EulerZero.md) replaces the complementary integral by a coprime sum. This cancels the second weight on the diagonal. The [single-weight residue](DiagonalMellin.md) then supplies the logarithmic main term. `Diagonal.error_formula` records the two signed errors and uses complementary divisors to obtain the half logarithm. [MainTerm](../../QuadraticTwists/MainTerm.lean) applies the estimates at A+1 to absorb $\tau(r)\le r\le K$.

## Finite modulus and scale ranges

[Dyadic tails](DyadicTail.md), [DropBound](../../QuadraticTwists/DropBound.lean) and [FiniteWindow](FiniteWindow.md) give `DoublePoisson.Window.moment` for $q^2r\le K^{1-\eta}$ and $0<\xi\le 1/20$. The same error size holds after replacing `nonzero` by a sum over explicit finite sets of moduli and scales. At this stage each retained box still contains an infinite Fourier series. [FiniteTrace](FiniteTrace.md) then reduces the frequencies to a finite set. [Localization and reduction](Reduction.md) explains the next step. The complete list of general external inputs is `SquareTrace.External`, printed in [inspection.log](../../verification/inspection.log).
