# From the prime sums to the two density deductions

The notation below refers to §§10–15 of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*. Names are under `QuadraticTwists.Arithmetic` unless indicated otherwise.

## Exact identities

The finite coordinates are primes up to X outside P and the conductor. An index is a Boolean function on this set. Its numerical value is the product over its true coordinates. The empty support is allowed. The files [Squarefree](../../QuadraticTwists/Squarefree.lean), [LogForm](../../QuadraticTwists/LogForm.lean) and [TraceForms](../../QuadraticTwists/TraceForms.lean) prove contraction of the tensor factors, inversion, the signed logarithmic contribution by toggling one coordinate, and the first and second form identities. This is also valid before imposing any growth on X.

[Box](../../QuadraticTwists/Mollifier.lean) fixes both the local polynomial and the mollifier from the coefficients of the selected basis and character. In its divisor expansion the local factor on a selected prime is (2−p α(p) λᵢ(p))/(p−1), where α(p) = Re χ(p)/√p. Write H for the normalizer, c for the product of 1−1/p over the forbidden primes, L for the logarithmic form and V for the real part of the central value times the mollifier divided by 2H. For any finite law μ and X ≥ 1, Lean proves

$$
 \mathbb E_\mu V=1+e_1,\qquad
 \mathbb E_\mu V^2
 =\frac{c\log K}{H}\frac{\log(Kq)}{\log K}
  +\frac{cL}{H^2}+e_2.
$$

Here `errorOne` and `errorTwo` are explicit sums of coefficient discrepancies divided by 2H and 4H² respectively. Choosing log(Kq) in this identity puts the difference from the full digamma and local-prime main term into the discrepancy. The [tested moments](SharpDensity.md) control this difference.

## Scalar limits

[Residuals](../../QuadraticTwists/Residuals.lean) proves `Sieve.normalizers`. For each finite set of primes P, any a > 0, X = Kᵃ, K tending to infinity and eventually q ≤ M K^δ with M positive and δ nonnegative, the two ratios c log K/H and cL/H² tend to 1/a and 1. The only external analytic facts here are [the two Mertens estimates](HarmonicBox.md). The normalizers are independent of the law.

1. [Harmonic](Harmonic.md) controls the finite Euler factors and the entire floor error. [HarmonicBox](HarmonicBox.md) matches the valuations to the Boolean divisors, with zero terms removed and conductor primes exceeding the cutoff retained.
2. [PrimeSum](PrimeSum.md) obtains the leading half from counting ordered prime pairs, restricts the prime sum and bounds the difference from the signed form.
3. [Conductor](../../QuadraticTwists/Conductor.lean) bounds the sum of excluded logarithms by 1 + ∑_{p∈P} log p + log q. The prime radical divides q and primes shared with P are counted only once. This quantity is eventually at most a constant times log K. [Growth](Growth.md) shows that the errors relative to H vanish even for moving conductors.

## Internal obligations

For one twist `Sieve.Remainder` contains only the two assertions that e₁ and e₂ tend to zero. The [tested first moment](Linear.md) now gives the first limit for normalized harmonic measure. [SharpDensity](SharpDensity.md) proves the quadratic limit and the extension to all fixed clipped test laws. [Cost](Cost.md) bounds the insertion cost from a square trace construction. For a fixed Hecke index supported on P, the explicit Hecke expansion and the arbitrary saving in (2.2) yield the required first-moment estimate. [SingleDensity](SingleDensity.md) proves `Sieve.Smoothing` for harmonic probability at each interior length. [Threshold](../../QuadraticTwists/Threshold.lean) constructs a smooth taper and removes the exceptional set once the squared difference and typical bounds hold.

For two twists the exponent is fixed at 3333/10000. [Projected](../../QuadraticTwists/Projected.lean) implements the prime and semiprime regions and proves the algebra constructing the required moments. Primes in P eventually lie outside these growing regions for fixed P. [Detection](../../QuadraticTwists/Detection.lean) proves the finite detector transform and the one- and two-prime profiles from harmonic-ratio estimates. Matching these coefficients to the arithmetic first moments and summing them remains open. `Joint.PairRemainder` needs both discrepancies on each side, the mixed limit one, and `ProjectedEstimates`, including the separate fourth and third moment bounds. The [mixed moment](MixedLimit.md) and [pure detector moments](DetectorLimits.md) are proved for fixed twists. The [current reduction](PairReduction.md) specifies the remaining harmonic estimates.

## The two measures

[BothMeasures](../../QuadraticTwists/BothMeasures.lean) proves the fixed-index Gram limit from the same Petersson input as the first moment, then builds `Transfer.Inputs` from the remaining [transfer formulas](Transfer.md). The test with truncation one is normalized harmonic measure. Multiplying back by its mass, which tends to one, gives the paper's unnormalized sum. All positive truncations control the ordinary fraction. `Transfer.both` takes their minimum, with the same event on both sides.

`Transfer.density` gives (1.2) at the paper's logarithmic threshold subject to the above estimates for the explicit tilted laws. `Transfer.pair_density` gives the simultaneous nonzero bound 10⁻¹⁶ subject to the corresponding pair estimates and subpower conductors. In each case `Moments.Lower f b` means that every real number strictly below b is eventually strictly below f. These proofs preserve the order of the limits. [HarmonicSmoothing](../../QuadraticTwists/HarmonicSmoothing.lean) passes the proved harmonic smoothing estimates to all fixed clipped laws. [PairMoments](../../QuadraticTwists/PairMoments.lean) supplies both individual discrepancies for the pair.
