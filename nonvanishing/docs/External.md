# External inputs and internal premises

See [Citations.tsv](Citations.tsv) for the manuscript's 109 citation records and [Bibliography.tex](Bibliography.tex) for its 53 entries. These are taken from the final December 13 text. The locators belong to that article. A blank locator means the particular citation supplied none. This inventory includes historical comparisons. It is neither a list of axioms nor a fresh source audit of the entire bibliography. The proof notes identify uses and changes in proof. The printed types in [inspection.log](../verification/inspection.log) and the [full statement index](../verification/statements.txt) are the authority for assumptions.

## General results supplied explicitly

No custom axiom declarations are used. These are input propositions, data or known specializations. A Lean application checks their formal hypotheses. Identifying an external theorem with the mathematical object and normalization of its Lean statement requires a separate argument.

| Interface | Intended general input and conventions | Use |
|---|---|---|
| `Arithmetic.Population`, `Twist` and `Continued` | Level-one normalized Hecke basis, primitive real quadratic character, entire continuation with Dirichlet series on a right half-plane. Given as data. | [First moment](proofs/FirstMoment.md). The existence of an instance for arbitrary compatible arithmetic parameters is not constructed. |
| `FirstMoment.External` | Reality of normalized level-one coefficients. Positive-sign completed functional equation with strip bound, following Lau [25], (1.1)–(1.3) for normalization. The Petersson formula in the form of [25], (2.1), and the Gaussian contour shift. | [First moment](proofs/FirstMoment.md), [Petersson](proofs/Petersson.md), [Mellin estimates](proofs/SmoothMellin.md). The elementary Bessel bounds and contour applications are proved here. |
| `SecondStart.Hecke` | Hecke multiplication at positive integers, expressed as a sum over common divisors. | Rectangular truncation and (5.2), and the [tested sharp first moment](proofs/Linear.md). |
| `Complement.DLMF` | [NIST DLMF 10.22.43](https://dlmf.nist.gov/10.22.E43) for the Mellin transform of J, on the smaller absolute convergence strip. | [Complement](proofs/Complement.md). The substitution uses Re μ = −4 and K > 4. |
| `DoublePoisson.Formula` | Translated planar lattice summation for smooth compact tests, with the negative Fourier kernel. | [DoublePoisson](proofs/DoublePoisson.md) proves the character, Kloosterman and scaling specializations. |
| `EulerZero.EulerMaclaurin` | Euler–Maclaurin remainder along each translated progression with vanishing boundary derivatives. | [EulerZero](proofs/EulerZero.md) verifies the endpoints and derivative estimates for the complementary weight. |
| `DiagonalMellin.Inputs` | Ordinary zeta series, holomorphy and polynomial strip bounds for the regularized function, its value and derivative at zero, and the general Gaussian contour identity for a double pole. | [DiagonalMellin](proofs/DiagonalMellin.md) handles the removed Euler factors, residue and error. |
| `Active.Fourier` | Ordinary Fourier inversion on the line and the Fourier transform of the oscillatory Gaussian paired with every smooth compactly supported test. | [Fresnel](proofs/Fresnel.md) states the signs and constants. [PartialTransform](proofs/PartialTransform.md) and [Chirp](proofs/Chirp.md) prove the required uniform estimates. |
| `Transfer.Ramanujan` | Deligne's bound for level-one normalized prime eigenvalues, in the form of absolute value at most two. See the article's bibliography entry Deligne. | [Finite test approximation](proofs/ClipPolynomial.md) and [uniform bounds](proofs/ObservableBound.md). |
| `Sieve.PrimeEstimates` | Mertens' weighted sum and product bound on all real cutoffs x ≥ 1. | [HarmonicBox](proofs/HarmonicBox.md), [Mollifier](proofs/Mollifier.md) and [insertion](proofs/Cost.md). |
| `Transfer.from_formulas` | Petersson, positive weights, square-index Eichler–Selberg in the convention of Popa–Zagier [36], the norm identity and the symmetric-square moment after Lau–Wu [26], Prop. 6.1. | [Transfer](proofs/Transfer.md). The specialized expressions, including evaluation of the source Euler product, require checking against the source normalizations. The Gram limit follows from Petersson. |
| `MixedInput.AdditiveDavenport` | Davenport’s Möbius sum estimate with exponent three, restricted to rational additive frequencies and uniform in their denominators. The paper cites Green and Tao [GT], Example 3, equation (1.3) and §5. | [MixedFourier](proofs/MixedFourier.md) derives the periodic case. The [mixed moment](proofs/MixedLimit.md) and [detector product](proofs/DetectorLimits.md) use the derived signed sums and positivity at one. |
| `Gaussian.MethodOfMoments` | Joint Gaussian method of moments and continuity sets, for varying probability laws and fixed bounded open rectangles. | [Gaussian](proofs/Gaussian.md). The arithmetic moment limits and conditioning weights must be proved separately. |
| `Exceptions.Density` | Thorner–Zaman [46], Thm. 1.2 in degree one, specialized to rational characters and height one. | [Exceptional pairs](proofs/Exceptions.md). The family of primitive products and zero counts has to be supplied. |
| `Exceptions.Ratio.Hadamard` | For primitive nontrivial Dirichlet characters: the real part of the Hadamard partial-fraction formula at real 1 < β ≤ 2 with a bounded digamma term, the comparison \|L'/L(β,χ)\| ≤ −ζ'/ζ(β) ≤ 1/(β−1)+C, and the differentiated formula (L'/L)' = −∑ 1/(s−ρ)² + O(1) for 1/2 ≤ Re s ≤ 2, \|Im s\| ≤ 1. Davenport, *Multiplicative Number Theory*, Ch. 12; the manuscript's "Hadamard product of the completed primitive Dirichlet function" in §20.2. One absolute constant C. | [Dirichlet ratio (20.2)](proofs/DirichletRatio.md). **Open trust assumption, not instantiated.** The exact Lean statement and a clause-by-clause comparison with Davenport (17)–(18) are in [the handover of 14 December 17:55](handover/Lean_Handover_2026-12-14_17-55-18_CST.md). The bound on the reciprocal sum, the reciprocal squares, the half-disk second difference and the imprimitive Euler factors are proved. |
| `Rank.Legendre`, `RankTail.Bonnet`, `Residue.Leibniz` | Legendre expansion, orthogonality, normalization, recurrence and general differentiation of an integral with moving lower limit. | [Derivative calculation](proofs/Rank.md) and [rank tail](proofs/RankTail.md). The negative-sign application uses only the functional equation in the central strip. |

[StationaryPhase](proofs/StationaryPhase.md) derives the local and summed estimates. In particular `Frequency.Nonstationary` and `RadialIBP` are discharged by [Directions](proofs/Directions.md) and [RadialDecay](proofs/RadialDecay.md). The earlier `Stationary` hypotheses phrased in terms of uncut integrals are bypassed using [retained dyadic integrals](proofs/ExpansionAt.md). No external input asks for the paper’s specific stationary-phase conclusion.

The [divisor bound](proofs/DivisorGrowth.md), [differencing](proofs/Differencing.md), [first derivative test](proofs/FirstDerivative.md), [primary decomposition](proofs/Primary.md) and [classification of primitive quadratic characters](proofs/CharacterUnique.md) have direct Lean proofs. [TraceBounds](proofs/TraceBounds.md) uses no packet representation or unproved lattice separation.

## Premises outside the allowance

The [single-twist size proof](proofs/SingleDensity.md) derives `Sieve.Smoothing` from the standing inputs. The [finite independent model](proofs/ModelProduct.md), [Fourier inversion for the smooth taper](proofs/TaperInversion.md), [local Euler expansion](proofs/EulerTruncation.md), [Sato–Tate orthogonality](proofs/SatoTate.md) and [conditional proportions inside boxes](proofs/LocalConditions.md) are proved internally. The general oscillatory input `Active.Fourier` remains in the earlier trace calculation.

[Proposition 12.1](proofs/MixedLimit.md) discharges the mixed covariance for fixed twists. The remaining manuscript premises of [Joint.pair_from_formulas](proofs/PairReduction.md) are `DetectorCorrelations` and `DetectorPowers`. The arithmetic Gaussian comparisons, large-value inputs, `CoefficientLimits` and Hilbert estimates also remain internal. The [claim register](Claims.md) distinguishes these reductions from completed results.

The grouped audit follows Lean definitions and proofs through dependencies, including private helpers. It rules out unexpected axioms in the proof terms. It does not check consistency of every possible input bundle or certify completeness of the translation. The original distribution is retained as a historical artifact and is outside the current build.

## Classical additions on 2026-12-15

The elaborated signatures in verification/statements.txt govern the precise scope. These are explicit relative premises. Their correspondence with the primary sources still needs a final independent check.

* ClassicalFour.BalkanovaFrolenkov uses BF (6.1), (6.2) at exponent 1/4, the Legendre equation and midpoint data. Full weight K, kernel index K/2.
* GrowingTheorem uses the original trace, prime, ordered Euler product, Hadamard, transfer and positivity inputs plus the zero-density bound on primitive characters and central-value nonnegativity. ListCharacters constructs the primitive indices.
* SmallProduct.Siegel is an ineffective primitive real zero-free disk. SmallProduct.SW is reciprocal-weighted Siegel–Walfisz. VariableListResult uses the former and has no Gaussian hypothesis.
* Arithmetic.Large uses Cubic (Petrow–Young short interval estimate with general-modulus extension and nonnegativity), Weight (Lau–Tsang), and Siegel (ineffective lower bound). The lower bound replaces the Davenport route in 20.4.
* The gamma jet uses a compact-shift Stirling ratio. Differentiated trace residuals and harmonic moment tests in the SimpleZero modules are open internal goals.

* Large.MertensAP, used in ResonatorMertens, is the first Mertens theorem in fixed progressions in character form. ResonatorWindow, Table, Tune and Rows construct the finite rows of 20.5 internally.
* SmallProduct.EulerAtOne in VaryEuler is convergence of the ordered Euler product for each real nonprincipal Dirichlet character. The uniform estimate truncated_uniform follows by applying SW beyond the cutoff. No uniform convergence is assumed.
* DiffTrace.GaussianShift is a contour identity for even Gaussian kernels on bounded strips. Its use in DiffTraceShift supplies the line moves. This step alone gives no arithmetic trace estimate. **It is no longer assumed:** `DiffTrace.shift_holds` proves it.
* DiffTrace.PolyShift (**no longer assumed:** `polyshift_holds` proves it) is the same contour identity with the bound on the strip relaxed from a constant to a polynomial in the modulus, which is what the zeta factor of the §21.1 diagonal needs. It is the ordinary residue theorem for exp(z^2) P(z^2) F(z)/z^(j+1) with deg P at most j/2, oriented upwards, the right side being the Taylor coefficient of F at order j. DiffTrace.shift_of_poly derives GaussianShift from it, so the two are never assumed side by side, and the bounded form is no longer an independent assumption wherever PolyShift is available. Like GaussianShift it moves a line and gives no arithmetic estimate by itself; the residue it produces and the bound on the left line are proved in Lean.
* Arithmetic.RankZetaGrowth.ZetaGrowth is polynomial growth of (s-1) times the Riemann zeta function on each strip of finite width Re s in [a,b] with a < 1, the classical convexity consequence of the functional equation. Nothing about the conductor is assumed: incomplete_growth proves the dependence on q, through the coarse bound of §5 on the removed Euler factors, which the inverse power of q in the Mellin factor cancels. Mathlib supplies the Dirichlet series and the analytic continuation, so only the growth is a premise.

### Source checks on the new endpoints

* [Balkanova–Frolenkov](https://ems.press/content/serial-article-files/32542), pp. 1361–1362, (6.1) and (6.2), supplies the even-half-weight finite sum and tail bound, with the index 2k of the second kernel requiring k=K/4 in the tail estimate. The kernel ODE and initial values remain to be rechecked.
* [Lau–Tsang](https://www.impan.pl/shop/en/publication/transaction/download/product/83353), p. 232 (1.5), has the Gamma(k−1)/(4π)^(k−1) Petersson normalization and log(k)/k upper bound. [Lau](https://hkumath.hku.hk/~yklau/p/26.pdf) §1 (1.3) gives strip boundedness and the signed functional equation. RankFirst.Lau uses the completed version centered at zero. The quadratic Gauss sum square divided by q is χ(−1).
* [Petrow–Young](https://arxiv.org/pdf/1811.02452) Theorem 1.5 (1.8) uses a unit weight interval. Set T=K and δ=1 since q≤K. Their §1.2 and the remark after Conjecture 8.2 extend their cubic bounds via that conjecture. [The later paper](https://arxiv.org/pdf/1908.10346) §4 identifies Lemma 4.2 as the required result. The newer lemma uses the open half-plane. Recheck the contours in the earlier §§12–13 and Lapid–Rallis positivity before closing the source audit. The finite injection and auxiliary nonnegativity in Large.Cubic remain explicit.

## Premises recorded in the audit of 21 December 2026

The audit of the premise surface, described in [Premises.md](Premises.md),
found these inputs standing as hypotheses of tracked endpoints without a
record here. The statements are those of the Lean definitions, which are
the authority; the sources are the ones the manuscript cites for them.
Where a row says the identification needs checking, the Lean statement
has been read against the manuscript's convention but not against the
printed source.

| Interface | Intended general input and conventions | Use |
|---|---|---|
| `Arithmetic.Sieve.OrderedAtOne` | For a nonprincipal Dirichlet character mod `N`, the ordinary partial sums of `χ(m)/m` converge to `L(χ,1)`. Abel summation at the boundary; no absolute convergence is claimed. | The cross-character sums of §10. |
| `Arithmetic.Petersson.Inputs` | The Petersson identity with the unnormalized trace, even weight, positive indices and level one: (2.1) of Lau [25], cited in §5, with the angular representation following his (2.2). | §5 and everything downstream of the harmonic average. Already described inside the `FirstMoment.External` row; named here because it is a premise in its own right. |
| `Arithmetic.MellinBounds.Contour` | The residue theorem for a Gaussian-weighted vertical integral between the lines `Re = 2` and `Re = a`, both oriented upwards, under strip boundedness and with no uniformity in `F`. | **No longer assumed.** `MellinBounds.contour_holds` proves it from Mathlib's Cauchy-Goursat theorem for a rectangle; see [the contour shift](proofs/ContourShift.md). `inputs_hold` discharges `MellinBounds.Inputs` with it. |
| `DiffTrace.GaussianShift` | The same residue theorem for `e^(s^2) P(s^2) F(s)/s^(j+1)` with `deg P ≤ j/2`, the right side being the ordinary Taylor coefficient at order `j`, under strip boundedness. | **No longer assumed.** `DiffTrace.shift_holds` proves it; see [the shift](proofs/GaussianShift.md). `DiffTrace.PolyShift`, the same statement for a polynomially growing `F`, is proved too, by `polyshift_holds`. |
| `DiffTrace.PolyShift` | The same with `F` of polynomial growth across the strip in place of boundedness. | **No longer assumed.** `DiffTrace.polyshift_holds` proves it; see [the shift](proofs/GaussianShift.md). |
| `Arithmetic.Large.Siegel` | Siegel's ineffective lower bound for a real nonprincipal character: for every `t > 0` there is `d > 0`, independent of the modulus, with `L(1,χ) ≥ d/n^t`. Davenport, *Multiplicative Number Theory*, Ch. 21. | §20.4 and §20.5, the resonator. |
| `Arithmetic.Sieve.SmallProduct.Siegel` | The same allowance as a zero-free disc: for every `ε > 0` there is `c > 0` with `L(s,χ) ≠ 0` whenever `‖s-1‖·N^ε ≤ c`, for primitive nontrivial `χ` mod `N`. Ineffective, and independent of the modulus. Davenport, Ch. 14 and 21. | §19, the small products. |
| `Arithmetic.Large.MertensAP` | The first Mertens theorem in character form, for a fixed modulus: `(∑_{p ≤ e^t} Re χ(p)·log p/p)/t → 1` for the principal character and `→ 0` otherwise, the second being equivalent to `L(1,χ) ≠ 0`. No uniformity in the modulus. Apostol, *Introduction to Analytic Number Theory*, Thms. 4.10 and 7.3. | §20.4, the resonator mass. |
| `Arithmetic.Large.Weight` | Positivity of the Petersson weights with the Lau–Tsang size bound `0 < ω_i ≤ C·log K/K`. [Lau–Tsang](https://www.impan.pl/shop/en/publication/transaction/download/product/83353), p. 232, (1.5). | §20.4 and §20.5. |
| `Arithmetic.Large.Cubic` | A nonnegative extension of the central values with a cubic moment bound: for every `t > 0`, eventually, the values embed in a finite nonnegative family with `∑ v_i^3 ≤ C(Kq)^{1+t}`. Nonnegativity is Lapid–Rallis [LR]; the moment bound follows [Petrow–Young](https://arxiv.org/pdf/1811.02452), Thm. 1.5, (1.8), with `T = K` and `δ = 1`. The packaging into one statement is this project's own. | §20.4 and §20.5. |
| `ClassicalFour.BalkanovaFrolenkov` | The exact formula for the harmonic second moment of central values at even half weight: main term, finite Legendre term and tail, with the tail bound for `r ≤ (K/4)^2`. [Balkanova–Frolenkov](https://ems.press/content/serial-article-files/32542), pp. 1361–1362, (6.1) and (6.2), at exponent 1/4, with kernel index `K/2`. | §4, Lemma 4.1. |
| `Arithmetic.Joint.LogTilt.CentralNonnegative` | Nonnegativity of the central values of the instances, eventually in the family: the sign consequence of the Kohnen–Zagier formula [KZ], as the manuscript uses it in §17.1 ("here `L_i ≥ 0` by the Kohnen–Zagier formula"), with Waldspurger [Wal] behind it. | §§13–19, the logarithmic tilt and every upper bound that takes a logarithm. |
| `Arithmetic.Joint.PrimeSpan.DyadicPrimes` | A weak dyadic prime number theorem: for every `b < 1`, eventually in `x`, the primes in `[x, 2x)` number at least `x^b`. Far weaker than the prime number theorem; Chebyshev-strength. | §19, the span of the prime walk. |
| `Gaussian.MethodOfMoments` | Joint Gaussian method of moments and continuity sets: Fréchet–Shohat with Cramér–Wold, then the continuity-set (portmanteau) theorem, for varying laws and a fixed bounded open rectangle. | §§13–19. Recorded in the first table as well. |
| `DiffTrace.StirlingRatio` | The uniform Stirling formula on the bounded shifts `‖s‖ ≤ 1`: the ratio tends to one uniformly as the argument grows. | §§20 and 21, the archimedean factor of the differentiated kernel. |
| `Arithmetic.RankZetaGrowth.ZetaGrowth` | Polynomial growth of `(s-1)ζ(s)` on each strip of finite width. Standard, and marked a premise in its own docstring. | §21, the lift of the differentiated first trace. |
| `RankTail.Bonnet` | Bonnet's Legendre recurrence, including `j = 0`, for the family supplied as `Rank.Legendre`. | §21, the tail estimate of the rank application. |
| `Residue.Leibniz` | Differentiation of an integral with a variable lower limit: the ordinary rule, independent of the convolution and of the moment hypotheses. | §21, the residue identities. A proof in Lean would remove it. |
| `Arithmetic.RankFirst.Lau` | Nonemptiness of `Completion I i` for every instance and index: the completed functional equation with its strip bound, in the normalization of Lau [25], (1.1)–(1.3). | §§20 and 21, the functional equation of the differentiated trace. |
| `Arithmetic.Transfer.EichlerSelberg` | A normalized square-index Eichler–Selberg formula with the divisor and hyperbolic terms kept separate, in the Popa–Zagier form [36], using the conjugate root formula in the elliptic range and the pairing `t = ±(d+d')` with `dd' = (m+1)^2` outside it. | §4, through `Transfer.from_formulas`. The identification with the printed form needs checking against the source normalizations. |
| `Arithmetic.Transfer.SymmetricSquare` | The normalization formula and the positive second moment of Lau–Wu [26], Proposition 6.1 at `m = z = 2`, with the Euler product evaluated; the supplied values are the symmetric-square `L`-values at one. | §4, through `Transfer.from_formulas`. The evaluation of the source Euler product needs checking against the source normalizations. |

### Correction, 21 December 2026

Five rows added earlier on the same day have been removed: the divisor
bound, van der Corput differencing, the first derivative test and the two
integration by parts inputs are **theorems of this development**, not
premises. `tools/Premises.lean` had used `forallTelescopeReducing`, which
unfolds a Prop-valued definition, so a theorem concluding one was not
seen to discharge it, and `tools/premises.py` reported five discharged
predicates as premises. The dump now uses `forallTelescope`. Their
producers are `Cost.divisorBound`, `Lattice.differencing`,
`Lattice.firstDerivative` (in the existential form that supplies the
constant), `Frequency.Radial.direct` and `Frequency.Directions.direct`.
