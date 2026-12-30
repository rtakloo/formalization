# Volumes in height boxes

This section follows [v1, pp. 21–26](https://arxiv.org/pdf/2612.37749v1#page=21). The uniform bound and the character limits of Proposition 3.1 remain open. The common argument in §4 uses the bound and the trivial-character limit. The full proposition also needs the ramified case.

## Lemma 3.3, Step 1

For an index i, write N(i) for its norm and χ(i) for its weight. [Partial summation](../Manin/IdealInterval.lean) starts with the limit of the character sum up to X divided by X. If the limit is ρ, the sum of χ(i)/N(i) over exp(t+a) < N(i) ≤ exp(t+b) tends to ρ(b−a). The lower endpoint is excluded. The proof integrates the normalized counting function over [a,b] after the logarithmic change of variable, then cancels the two limiting endpoint terms. It permits a = b.

[Variation](../Manin/IdealVariation.lean) uses the ordinary counting limit and |χ(i)| ≤ 1. A global bound C X on the number of indices up to any X > 0 gives a bound C exp(b−a) on the sum of absolute weights in the translated window. Enlarge a closed interval slightly on the left to apply this estimate.

[Dyadic approximation](../Manin/IdealApprox.lean) preserves the half-open interval convention. The [closed operations on step tests](../Manin/IdealStep.lean) give an approximant with the required limiting integral. [The series limit](../Manin/IdealLimit.lean) bounds the sum error and the integral error separately. Each fixed translate of a compact test has only finitely many nonzero terms. No globally finite variation on the whole line is claimed.

[The arithmetic applications](IdealSources.md) separate the positive-integer calculation, the higher-degree number field estimate, and general unitary characters. For missing indices the fixed point mass at zero eventually gives zero against each translated compact test.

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
