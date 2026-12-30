# Volumes in height boxes

This section follows [v1, pp. 21–26](https://arxiv.org/pdf/2612.37749v1#page=21). The uniform bound and the character limits of Proposition 3.1 remain open. The common argument in §4 uses the bound and the trivial-character limit. The full proposition also needs the ramified case.

## Lemma 3.3, Step 1

For an index i, write N(i) for its norm and χ(i) for its weight. [Partial summation](../Manin/IdealInterval.lean) starts with the limit of the character sum up to X divided by X. If the limit is ρ, the sum of χ(i)/N(i) over exp(t+a) < N(i) ≤ exp(t+b) tends to ρ(b−a). The lower endpoint is excluded. The proof integrates the normalized counting function over [a,b] after the logarithmic change of variable, then cancels the two limiting endpoint terms. It permits a = b.

[Variation](../Manin/IdealVariation.lean) uses the ordinary counting limit and |χ(i)| ≤ 1. A global bound C X on the number of indices up to any X > 0 gives a bound C exp(b−a) on the sum of absolute weights in the translated window. Enlarge a closed interval slightly on the left to apply this estimate.

[Dyadic approximation](../Manin/IdealApprox.lean) preserves the half-open interval convention. The [closed operations on step tests](../Manin/IdealStep.lean) give an approximant with the required limiting integral. [The series limit](../Manin/IdealLimit.lean) bounds the sum error and the integral error separately. Each fixed translate of a compact test has only finitely many nonzero terms. No globally finite variation on the whole line is claimed.

[The arithmetic applications](IdealSources.md) separate the positive-integer calculation, the higher-degree number field estimate, and general unitary characters. For missing indices the fixed point mass at zero eventually gives zero against each translated compact test.

## Lemma 3.3, Steps 2 and 3

[The convolution operator](../Manin/Convolution.lean) sends a bounded continuous function F of the center t to the integral of χ(y)F(t − u(y)). Start with F(t) = ψ(−t). This convention gives the paper's ψ(u − t). [Dominated convergence](../Manin/ConvolutionLimit.lean) proves that convolution multiplies a translated limit by its mass. The [closedness argument](../Manin/RegularLimits.lean) extends the assertion to operator norm limits. No positivity of the shifts is needed here.

[First-order cancellation](../Manin/LocalCancel.lean) applies to m ≤ N correcting factors of norm at most r ≤ 1, with first-order approximations differing from the individual shifts by at most r². For error δ in the first-order expansion of the local kernel, the corrected operator differs from the identity by at most 2ᴺ(N+1)(δ + r²). [The prime application](../Manin/PrimeContacts.lean) uses the degree-one terms in that expansion, retaining every prime in the correction. The indexed pairs (j, 𝔮) must retain multiplicities even when the translations coincide. For r = 1/q and residue degree d ≥ 1, coefficients bounded by rᵈ suffice. Geometric inversion also needs the strict norm bound below one.

[The partition bound](../Manin/PartitionVariation.lean) tests all finite disjoint measurable families. The sum of the norms of the complex values is bounded by four times a uniform set bound. In the [other direction](../Manin/PartitionOperator.lean), a variation estimate on the representing measure bounds the operator norm with no loss. For the [passage to the limit](../Manin/OperatorVariation.lean), approximate indicators simultaneously against the two finite dominating measures. Operator distance then bounds the difference on each measurable set. The [uniform set limit](../Manin/UniformMeasure.lean) is countably additive. [Quantitative bounds](../Manin/KernelBounds.lean) control its variation and the error at each truncation.

[The combined result](../Manin/Regularization.lean) uses one enumeration of good places for the measure limit, operator limit and product of corrected masses. It proves equality of the limiting mass with the value of the limiting operator on one. [Finite permutations](../Manin/KernelCommute.lean) are justified by Fubini. [The inverse proof](../Manin/FiniteCancel.lean) establishes cancellation over finite lists of places. With nonnegative shifts [the operator at t](../Manin/LowerSets.lean) only uses values at centers s ≤ t. This property is closed under operator norm limits.

[Orthant support](../Manin/Orthant.lean) holds on every measurable set disjoint from the closed nonnegative orthant. The proof uses continuous approximations vanishing on the orthant. [Stabilization](../Manin/WindowStable.lean) follows from finite coordinatewise sublevels of the log norms and eventual inclusion of each index. The cutoff depends on t and works simultaneously at all s ≤ t. Continuity of the full ideal sum holds even for an empty finite coordinate set.

[The exhaustion reduction](../Manin/Exhaustion.lean) uses stabilization of the inverse products below t and a tail factor tending to one. The original finite convolutions with that factor then tend to R D(t), where R is the limiting corrected operator and D is the bounded continuous ideal sum. Given pointwise convergence of the cylinder integrals to J(t), the translated limit of D gives the translated limit of J, multiplied by the grouped product of masses.

The formal result does not yet identify the limiting operator as integration against the limiting measure on every bounded Borel test. The arithmetic application must supply the local error kernel, degree data and summability both for the twists and for the untwisted estimates. For (3.5) the remaining steps include expansion over ideals, the reference mass tail and exhaustion. In the nonvanishing case keep the local integral and its Euler corrections together throughout the infinite product.

## Corollary 3.4

The [one-place calculation](../Manin/DeletePlace.lean) assumes a product measure and an additive splitting of the height. Insert a set of local mass at least c > 0 on which the local height has norm at most R. The omitted product satisfies the ball bound M(r+R)/c. Integrating at centers shifted by the local height yields a bound equal to this constant times the mass of the local event.

[PlaceFamily](../Manin/PlaceFamily.lean) transports the estimate through a measurable equivalence for each place. In the application the local factor must be νᵥ. Keep the global coefficient ρ of the adelic measure on the omitted-place factor. The measure identity, σ-finiteness or the weaker SFinite property there, measurability and additive splitting still need to be proved.

[PlaceBoxes](../Manin/PlaceBoxes.lean) extracts a common positive lower bound from positive reference masses tending to one along the cofinite filter. On good reference sets R = 0. A single ball containing the given bounded set supplies a uniform constant over all such places, all translations and all measurable local events. At a fixed exceptional place a nonzero measure gives positive mass to some local norm sublevel. The resulting ball estimate allows a place-dependent constant. The local estimates following Corollary 3.4 still need Lemma 3.2.

## Remaining argument

* Prove the good-place first contact decomposition and verify the cited arithmetic and geometric inputs of Lemma 3.2.
* For Lemma 3.3, justify the convolution regularization, product exhaustion and all local-to-global constants. Prove convergence for tensor tests and then for arbitrary continuous compact tests, including the empty index set.
* Complete the global application, density argument and normalization in Proposition 3.1. Discharge the hypotheses used above and in the [Section 4 proof](SectionFour.md).

## Verification of the 313-theorem checkpoint

The full build, direct Lean checks and audit cover 116 modules including the library root. All 313 public theorems match the register. All 412 direct references between them have paths in the 354-entry plan. The independent verifier confirmed 639 distinct declarations in 640 module entries and only the three standard axioms. It also tested the rational application at modulus one and for a nontrivial character.

The initial full audit detected `lcProof` in the compiler-generated unsafe helper `coprimeClass._cstage1`. The mathematical definition and every public theorem passed their individual axiom checks. Making this mathematical map noncomputable removed that executable helper. The unmodified axiom check then passed on all declarations. Earlier development corrections covered the indicator lemmas, inequality directions, the constant interval integral and a duplicate ledger key.

Independent source review covered the exact endpoints and normalization, character signs, good-place uniformity, prime-power quotients and the distinct-prime product. It also identified an unnecessary path from the integer result to the higher-degree ray class source. The updated plan removes it. Both arithmetic cases still require the identifications in the [source notes](IdealSources.md) for the manuscript's application.

## Verification of the 417-theorem checkpoint

The 460-entry plan is acyclic. The Lean audit matched 417 public theorems and 554 direct references, and checked 819 distinct declarations in 820 entries across 143 library modules including the root. The only axioms were `propext`, `Classical.choice` and `Quot.sound`.

The intermediate audit rejected `lcProof` in compiler-generated helpers for a local notation. The coordinator identified a macro helper in KernelCommute and the independent verifier isolated the notation-generated entries. Explicit operator types removed these helpers. The audit was unchanged. Earlier edits fixed an omitted unfolding in indicator approximation, inference of operator types, the subtraction argument and a missing dependency of countable additivity on setwise convergence.

Independent mathematical review checked the translation sign, the location of degree-one terms, the strict contraction needed for inversion, the limit on each measurable set outside the orthant and the quantifiers in the stabilization argument. The pointwise cylinder exhaustion and boundedness of the ideal sum are still inputs to the translated-limit application. To avoid circularity, use the convergence of finite positive tests to establish untwisted local finiteness first.

The independent verifier confirmed the fresh root, all names, all direct references and the full axiom closure. Direct file checks and `python3 check.py` passed.
