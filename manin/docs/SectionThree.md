# Volumes in height boxes

This section follows [v1, pp. 21–26](https://arxiv.org/pdf/2612.37749v1#page=21). The uniform bound and the character limits of Proposition 3.1 remain open. The common argument in §4 uses the bound and the trivial-character limit. The full proposition also needs the ramified case.

## Proposition 3.1 and Lemma 3.2

[The paired local result](../Manin/PairedReduction.lean) takes a single family of reduction fibers and produces the reference mass estimate of order q⁻² and both contact estimates of order q⁻³ᐟ². [The source notes](LocalSources.md) specify the geometric inputs still to be realized. The assumption of positive dimension is indexed by boundary coordinates. With no coordinates it is vacuous.

* [The order calculation](../Manin/OrderRatio.lean) uses matrices A, B and C with trace C = trace B − trace A. The coefficient of q⁻¹ in the normalized group quotient cancels the coefficient of the inverse convergence factor. The determinant remainder is quadratic, uniformly over the finite matrix ranges.
* [The exceptional cover](../Manin/BadLifts.lean) uses full fibers over the bad locus and one exceptional normal residue over each smooth boundary point. Neither disjointness of the two covers nor a negative natural exponent is needed.
* [The branch indexing](../Manin/LocalBranches.lean) identifies degree one with equality of norms. The geometric cells include every coordinate. For nonconstant geometric residue the predicted phase is zero. [The lift integral](../Manin/LiftIntegral.lean) factors off the first-order proportion. The [two point-count cases](../Manin/ResidueCounts.lean) then bound the phase sum. [Summing over the Frobenius fibers](../Manin/ResidueTotal.lean) recovers the untwisted estimate on exactly the same cells.
* [The variation bound](../Manin/CellVariation.lean) takes norms after integrating the phase on each cell. [The number of candidate cells](../Manin/ContactCells.lean) is bounded by one plus the sum of the field degrees. Empty cells for higher relative degrees contribute zero. [The local reduction](../Manin/LocalReduction.lean) combines these estimates.

[Density](../Manin/VolumeDensity.lean) extends the limit from coordinate products to all continuous complex tests. The projections must separate points. Their products span a conjugation-stable algebra containing one. For each fixed compactly supported height test the translated box bound gives [a uniform bound on the functionals](../Manin/VolumeFunctional.lean). The boundary phase zero gives the vanishing case. The constant phase one on both spaces gives the real untwisted assertion needed in §4.

[Transport](../Manin/VolumeTransport.lean) accounts for a nonnegative scalar in the measure pushforward. [The factor calculation](../Manin/ArtinFactors.lean) inserts the global scalar once and reindexes the local Artin product without dividing by a test integral. The unordered product convergence is a separate conclusion from the algebraic formula. The arithmetic applications still need the adelic measure identification for every enlargement of the exceptional set, the Artin identities and the purity comparison.

### From local data to the full conditional limit

The [product model](../Manin/ProductModel.lean) specifies one presentation of a single test. It includes local data for the chosen component fields, an injective list of good places, the actual restricted measure, an exceptional finite product, the scalar and the pushforward and pullback identities. It uses the LocalEstimate conclusions of [PlaceData](../Manin/PlaceData.lean) internally. Each coordinate is tagged trivial precisely at a zero residue. For a class in the residue kernel, the [main term](../Manin/FieldTransport.lean) uses trivial tags everywhere. Outside this kernel, [vanishing](../Manin/FieldZeroTransport.lean) uses at least one omitted or twisted coordinate. This application still invokes the simple-pole Tauberian statement for every class outside the kernel.

[The full limit](../Manin/AdelicVolume.lean) fixes the measure, heights, evaluation and projection before quantifying over all product tests. Only their local presentations vary. The test one supplies the uniform box bound. [The zero class](../Manin/VolumeInputs.lean) gives both inputs required for the comparison in §4. The argument works with the zero residue map, so no Tauberian hypothesis occurs in this specialization. The remaining higher-degree count still needs the ray-class input.

### Peyre normalization

[The construction](../Manin/PeyreTests.lean) normalizes nonzero finite local measures to probabilities, takes their infinite product and pushes it forward by the assembly map. The scalar is the product of their total masses times the global residue. Each local measure already includes the inverse Artin factor for X. Use the constant field test and [the real mass result](../Manin/PeyreMass.lean) to establish convergence before invoking the adelic limit. Positivity additionally follows from positive local masses and summability of their deviations from one.

[The finite-coordinate calculation](../Manin/CoordinateWeights.lean) combines the test with the unramified phase. [Projection](../Manin/ProbabilityTests.lean) gives finite Fubini, and [scaling](../Manin/PeyreScale.lean) puts back the local masses. [The resulting limit](../Manin/PeyreVolume.lean) uses a product model whose scalar is expressed by the local integrals. This discharges the comparison with the integral on the constructed boundary measure. The hypotheses still require consistent realizations of the local factors for every test, the global measure equality on the open orbit, and identification with the measures in the paper. For the unramified evaluation take the exceptional set large enough for triviality on the entire remaining local spaces.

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

### From geometric products to cylinder limits

[Geometric expansion](../Manin/GeometricExpansion.lean) sums over all tuples of nonnegative exponents at the primes of each finite initial segment of places. Absolute summability justifies multiplication and permits repeated shifts. [Euler indexing](../Manin/EulerWindow.lean) identifies these exponents with an exhausting family of indices and converts the inverse products to a stabilized ideal sum. It suffices to give [one global factorization](../Manin/EulerFinsupp.lean) by finitely supported exponent vectors with the correct additive log norms and multiplicative weights. The arithmetic reindexing is given below.

[Tensor variation](../Manin/TensorBoxes.lean) multiplies the one-dimensional window bounds and gives a bounded continuous function of the center. The [tensor limit](../Manin/TensorLimit.lean) first separates the finite sums and the product volume integral. [One scalar partition](../Manin/AxisPartition.lean) on a compact interval serves all coordinates. Its weights sum to one on the interval and at most one everywhere. This gives a finite sum of separated continuous tests vanishing outside a fixed enlarged box. [Uniform error estimates](../Manin/TensorError.lean) for the series and the integral give [the limit for every compact continuous test](../Manin/TensorTest.lean). All these arguments allow an empty index set. The empty product of coefficients is one.

[The reference tail](../Manin/ReferenceTail.lean) starts at n for the first n places, numbered from zero. Positivity and summability of the deviations from one imply convergence of the tail to one. [The good-place result](../Manin/GoodVolumes.lean) applies the operator limit to the reflected test and the bounded tensor sum. It gives one grouped coefficient b, the limit of the partial products of the local masses times their corrections. The limit on the original tests is b times the product of the one-dimensional coefficients times the integral of the test. A missing or nontrivial coordinate contributes zero once its one-dimensional limit is supplied with coefficient zero.

[The cylinder argument](../Manin/CylinderAction.lean) assumes a measurable increasing exhaustion by sets of finite mass. On each set the integral has to equal the original finite product acting on the test, multiplied by the remaining reference masses. The untwisted positive integral has a finite limit at each center. [Continuity from below](../Manin/Cylinder.lean) proves its full integrability. Uniformity comes from the norm of the bounded output function. [Positive majorants](../Manin/Majorant.lean) give the translated ball bound and integrability of twisted tests. Only then do we exhaust the twisted integral.

[Exceptional shifts](../Manin/ExceptionalProduct.lean) can have either sign. [The combined argument](../Manin/TwistedProduct.lean) gives the volume bound on the product and multiplies the translated limit by the integral of the exceptional weight. It uses the same good-place measure, cylinder sets, height and reference masses in the two calculations. It keeps the two sequences of operators separate.

### The restricted measure and the paired contact estimates

The good places are indexed by ℕ. [The restricted space](../Manin/RestrictedSpace.lean) is the measurable subtype of tuples in their specified reference sets from some index on. At stage n the first n coordinates are unrestricted. Write aᵢ for the original local mass of the ith reference set and Mᵢ for the full local mass. Both are finite and positive.

[The stage measure](../Manin/RestrictedStage.lean) starts with a product of probability measures. Normalize the first n full factors and use normalized reference restrictions thereafter. Multiply by the product of the first n full masses and the tail of the aᵢ beginning at n. Restriction to the preceding cylinder changes exactly one coordinate law. [The conditioning identity](../Manin/ProductRestriction.lean) and the tail recurrence give agreement with the preceding measure. [Gluing on disjoint shells](../Manin/ExhaustMeasure.lean) constructs the unique ambient measure with those restrictions and carried by the union.

[The restricted measure](../Manin/RestrictedMeasure.lean) pulls that measure back to the subtype. Its restriction to the nth cylinder, projected to the first n coordinates, is their product of original measures times the tail of the aᵢ. [Finite product integration](../Manin/FiniteIntegration.lean) and the [marginal calculation](../Manin/Marginal.lean) establish the cylinder formula. The shift and phase stabilize on each cylinder. [The product applications](../Manin/RestrictedVolumes.lean) use the same measure for phase one and for the unitary twist. They no longer require either cylinder formula as a premise.

[Summability](../Manin/PrimeSummability.lean) follows from a uniform bound on the number of listed places over any rational prime, the lower bound on each residue cardinality by its rational prime, and the power saving. [The combined reductions](../Manin/ContactVolumes.lean) prove the uniform ball bound and the limit for all continuous compact tests, including arbitrary integrable exceptional weights, from [the contact data](../Manin/ContactSeries.lean). Both conclusions apply to the explicitly constructed measure. The untwisted hypothesis alone gives the bound.

### From prime ideals to the first-contact estimate

[The prime listing](../Manin/PrimeListing.lean) enumerates the complement of any finite set of finite places of a number field. [The absolute fiber bound](../Manin/PrimeFibers.lean) gives at most the absolute field degree many places over each rational prime. [The relative bound](../Manin/RelativePrimes.lean) gives at most the extension degree many primes over each place. The absolute norm of such a prime is the base norm raised to the residue degree, also in the ramified case.

[The modulus](../Manin/PrimeModulus.lean) obtained by extending and multiplying the omitted ideals has exactly the right support. [Prime indexing](../Manin/PrimeIndex.lean) only needs that support. Character descent can require higher exponents. For example, a character of conductor four need not descend modulo two. [Arithmetic rows](../Manin/ArithmeticRows.lean) allow the modulus to be chosen with the required exponents. A conductor bound and the descent map must still be supplied for each application.

[Unique factorization](../Manin/IdealFactors.lean) identifies nonzero integral ideals coprime to a modulus with finitely supported exponent vectors on the remaining primes. [Log norms and normalized weights](../Manin/IdealEuler.lean) have the required sum and product expansions. [The coordinate results](../Manin/IdealCoordinates.lean) give each prime expansion together with the interval bound and translated limit. They assume the per-class estimate for finite characters or the three real means for the general unitary case. [A missing coordinate](../Manin/PrimeRows.lean) has no primes, a point mass at zero and translated mean zero.

[The tensor reindexing](../Manin/TensorExponents.lean) and [place enumeration](../Manin/PlaceIndex.lean) retain the coordinate and prime labels, even when the shifts agree. [The signed error](../Manin/ContactError.lean) represents the difference of convolution operators. [The resulting application](../Manin/RowContacts.lean) needs the local variation bound on the weighted pushforward minus the identity atom and the degree-one terms. All degrees occur in the Euler correction. It obtains the kernel representation and the tensor indexing internally.

[The volume theorems](../Manin/RowVolumes.lean) take the two local estimates of Lemma 3.3 and a family of valid prime coordinates. The untwisted estimate suffices for the box bound. One grouped product limit works for all compact continuous tests. The [exceptional factors](../Manin/ExceptionalWeights.lean) give the product of local integrals, including for an empty family. [Regrouping](../Manin/ResidueFactors.lean) gives zero if any coordinate mean vanishes and combines the local corrections with the deleted residues in the other case.

[Exceptional primes](../Manin/ExceptionalPrimes.lean) identifies the product of the local corrections with the deleted part of the residue for the product of the extended exceptional ideals. Each prime occurs once, independently of its ramification index.

### Conditional forms of the two limits

[Field counts](../Manin/FieldCounts.lean) split according to the absolute degree. In degree one the ordinary count is proved directly with residue parameter one. In higher degree the input is a finite nonempty labeling with a uniform per-class estimate at the chosen modulus. The intended application still needs the narrow class labeling and the identification of the Dedekind zeta residue. [Conductor powers](../Manin/LargerModulus.lean) can be increased without changing the set of excluded primes.

The [grouped mass errors](../Manin/UnorderedMass.lean) have summable absolute values. This proves convergence of the **scalar** product over arbitrary finite subsets and identifies it with the limit over initial segments. Zero local integrals are allowed. [The normalized coefficient](../Manin/NormalizedCoefficients.lean) includes the archimedean factors of value one in the denominators. The full place index consists of the finite exceptional places, a finite type for the infinite places, and the enumeration of the good places.

[The bound and main term](../Manin/FieldLimit.lean) use the trivial ideal character in all coordinates. The second estimate allows nonconstant phases on the local spaces. The coefficient is the product of the ordinary residues times the product of the local integrals divided by the local zeta factors. The product converges before choosing the compact test. [Vanishing](../Manin/FieldVanishing.lean) follows when at least one coordinate is omitted or carries a twisted character with the analytic hypotheses. [IdealTwist](../Manin/IdealTwist.lean) records these alternatives. The nontrivial label requires a multiplicative unitary weight and analytic continuations with the prescribed pole. [The analytic argument](HeckeSources.md) explains the remaining hypotheses of Lemma 8.1.

### The bounded Borel identity

[Kernel recovery](../Manin/KernelRecovery.lean) uses the four positive Jordan parts of a complex measure to construct a convolution operator. The variation estimate on differences identifies the operator for the limiting measure with the operator limit. [The compact expansion](../Manin/CompactExpansion.lean) identifies its values on the ideal sums through the cylinder exhaustion.

[Localization](../Manin/LocalizedTests.lean) inserts a continuous compactly supported cutoff equal to one on the given bounded Borel set. The nonnegative orthant and the finite sublevel sets of log norms leave only finitely many possible shifts for that cutoff. [Finite kernel translations](../Manin/KernelTranslations.lean) and [compact-test uniqueness](../Manin/BorelUniqueness.lean) give the value on the Borel set. [The assembled argument](../Manin/BorelRegularization.lean) gives integrability on the preimage, the equality of the integral with the sum of translated measure values, and support and variation convergence for the same regularized measure.

[The field application](../Manin/BorelFields.lean) uses the actual ideals coprime to the exceptional modulus and a singleton in every omitted coordinate. It assumes `TwistBounds`, which requires only multiplicativity and an absolute bound of one on the twisted ideal weights. It uses the untwisted count for local finiteness. No Tauberian hypothesis or twisted mean appears in this application. The variation limit is taken along the specified enumeration. To apply this to the paper, identify the chosen local data, counting inputs, character convention and restricted product measure.

## Corollary 3.4

The [one-place calculation](../Manin/DeletePlace.lean) assumes a product measure and an additive splitting of the height. Insert a set of local mass at least c > 0 on which the local height has norm at most R. The omitted product satisfies the ball bound M(r+R)/c. Integrating at centers shifted by the local height yields a bound equal to this constant times the mass of the local event.

[PlaceFamily](../Manin/PlaceFamily.lean) transports the estimate through a measurable equivalence for each place. In the application the local factor must be νᵥ. Keep the global coefficient ρ of the adelic measure on the omitted-place factor. The measure identity, σ-finiteness or the weaker SFinite property there, measurability and additive splitting still need to be proved.

[PlaceBoxes](../Manin/PlaceBoxes.lean) extracts a common positive lower bound from positive reference masses tending to one along the cofinite filter. On good reference sets R = 0. A single ball containing the given bounded set supplies a uniform constant over all such places, all translations and all measurable local events. At a fixed exceptional place a nonzero measure gives positive mass to some local norm sublevel. The resulting ball estimate allows a place-dependent constant. [The total mass calculation](../Manin/NonIntegral.lean) evaluates the ordinary contact expansion on the whole space, then subtracts the mass of the reference set. [The resulting bound](../Manin/PlaceErrors.lean) is O(q⁻¹) for nonintegral points, uniformly over translations of the fixed bounded set. [The deletion tail](../Manin/DeletionTail.lean) uses summable event masses and gives a bound on the union over all indices from N onwards. This bound tends to zero uniformly over translations. An inverse-square estimate suffices, while the inverse-norm bound alone does not. The actual measurable splitting at each place and the additive height formula must still be supplied. A general pushforward in a product model does not imply a splitting.

## Remaining argument

* Realize the reduction cells, the order formulas, the exceptional cover and the residue counts for Lemma 3.2.
* Verify the arithmetic hypotheses of the restricted product theorems in Lemma 3.3 and identify the chosen adelic measures in each application.
* Construct the arithmetic product models and verify all local and global normalizations in Proposition 3.1. Discharge the hypotheses used above and in the [Section 4 proof](SectionFour.md).

## Verification of the 313-theorem checkpoint

The full build, direct Lean checks and audit cover 116 modules including the library root. All 313 public theorems match the register. All 412 direct references between them have paths in the 354-entry plan. The independent verifier confirmed 639 distinct declarations in 640 module entries and only the three standard axioms. It also tested the rational application at modulus one and for a nontrivial character.

The initial full audit detected `lcProof` in the compiler-generated unsafe helper `coprimeClass._cstage1`. The mathematical definition and every public theorem passed their individual axiom checks. Making this mathematical map noncomputable removed that executable helper. The unmodified axiom check then passed on all declarations. Earlier development corrections covered the indicator lemmas, inequality directions, the constant interval integral and a duplicate ledger key.

Independent source review covered the exact endpoints and normalization, character signs, good-place uniformity, prime-power quotients and the distinct-prime product. It also identified an unnecessary path from the integer result to the higher-degree ray class source. The updated plan removes it. Both arithmetic cases still require the identifications in the [source notes](IdealSources.md) for the manuscript's application.

## Verification of the 417-theorem checkpoint

The 460-entry plan is acyclic. The Lean audit matched 417 public theorems and 554 direct references, and checked 819 distinct declarations in 820 entries across 143 library modules including the root. The only axioms were `propext`, `Classical.choice` and `Quot.sound`.

The intermediate audit rejected `lcProof` in compiler-generated helpers for a local notation. The coordinator identified a macro helper in KernelCommute and the independent verifier isolated the notation-generated entries. Explicit operator types removed these helpers. The audit was unchanged. Earlier edits fixed an omitted unfolding in indicator approximation, inference of operator types, the subtraction argument and a missing dependency of countable additivity on setwise convergence.

Independent mathematical review checked the translation sign, the location of degree-one terms, the strict contraction needed for inversion, the limit on each measurable set outside the orthant and the quantifiers in the stabilization argument. The pointwise cylinder exhaustion and boundedness of the ideal sum are still inputs to the translated-limit application. To avoid circularity, use the convergence of finite positive tests to establish untwisted local finiteness first.

The independent verifier confirmed the fresh root, all names, all direct references and the full axiom closure. Direct file checks and `python3 check.py` passed.

## Verification of the 467-theorem checkpoint

The independent verifier checked 159 modules, all 467 theorem names and 620 direct references against the acyclic 511-entry plan. The 886 entries comprise 885 distinct declarations. The only transitive axioms were `propext`, `Classical.choice` and `Quot.sound`.

Direct checks during development identified a missing countable basis instance for the space of centers. The proof now constructs the basis using diagonal natural thresholds, which also work for an empty coordinate set. Other corrections covered the explicit norm-window endpoints, finite product membership, evaluation of the reflected test, measurability of a fixed translation and simplification of real-valued cylinder integrals. Independent mathematical review covered finite geometric expansion, tensor approximation, cylinder exhaustion and the exceptional factors. The missing application data are listed above.

## Verification of the 525-theorem checkpoint

The independent verifier confirmed 525 public theorems and 712 direct references against the 569-entry acyclic register. The compiled root covers 177 modules. The audit found 979 distinct declarations in 980 entries, using only `propext`, `Classical.choice` and `Quot.sound`. Independent mathematical review checked normalization, the same ambient measure for both phases, the order of quantifiers in the grouped mass limit and the signs of the logarithmic shifts and weights.

Development corrections included a timeout while unfolding a reference-cylinder membership test, reassociation of the stage mass, the order of reindexing a dependent finite product and a redundant closing tactic in the marginal formula. The proofs use the default Lean heartbeat limits. The remaining arithmetic and Borel-set obligations are recorded above.

## Verification of the 607-theorem checkpoint

The 651-entry register covers 607 public theorems and 853 direct references. The independent verifier checked all 196 modules and 1,130 distinct declarations in 1,131 module entries. The transitive axiom set consists of `propext`, `Classical.choice` and `Quot.sound`.

The first audit rejected a generated helper of `missingRow`. Independent inspection found three generated axiom names and an unreachable-code dependency in executable helpers. Marking the empty prime row noncomputable removed the affected helpers. The verifier compared five compiled application types before and after the change and found them identical. The full audit ran without any change to its acceptance criteria. The initial box bound application hit a heartbeat timeout. Giving the exceptional product measure and the residue norm explicitly resolved it at the default limit.

Mathematical review covered the simultaneous indexing, higher-degree and ramified factors, the grouped product and the exceptional integrals. It identified the need for flexible conductor exponents, now supported in the prime indexing. Compact test uniqueness requires integrable weights, so the bounded Borel argument must localize the two measures.

## Verification of the 690-theorem checkpoint

The independent verifier matched 690 public theorems and 1,070 direct references against 737 entries in the acyclic plan. The 220 modules contain 1,275 distinct declarations in 1,278 entries. The repeated generated names are `SliceSupport.eq_1` and `idealNorm.eq_1`. Only `propext`, `Classical.choice` and `Quot.sound` occur in the transitive axiom closure.

Independent mathematical review checked the four Jordan parts, the common limit measure, finite windows on lower sets, the prime-to-modulus indices, degree-one counts, the conjugate character at the same complex argument, and the sign of the imaginary-part calculation. Review also confirmed the ordered measure limit and unordered scalar product are separate assertions. The vanishing application takes the simple-pole Tauberian statement even when the only reason for vanishing is a missing coordinate. The Borel application is independent of that analytic premise.

During development, Lean rejected rewrites inside unreduced functions, a missing finite-measure instance and the implicit constant in the holomorphy argument. The source scanner initially read a comment starting with the word “theorem” as a declaration. Direct checks and the register now use the corrected sources. No audit check or proof limit was relaxed.

## Verification of the 774-theorem checkpoint

The independent verifier checked 774 public theorem names, 1,165 direct references and the imports of all 247 modules. The 831-entry plan is acyclic. The 1,415 distinct declarations in 1,418 module entries depend only on `propext`, `Classical.choice` and `Quot.sound`. An early audit detected an unrecorded reference from the branch phase bound to the prime modulus criterion. The register now records that dependency. No acceptance criteria changed.

The independent mathematical reviewer checked the signs of the determinant terms, the multiplicities and dimensions, both residue cases, the transfer of normalized products and the continuous-test approximation. Review of the single-phase application led to the paired proof using the same fibers and the same geometric hypotheses. These checks do not establish the external inputs or their applicability to the arithmetic varieties.

## Verification of the 811-theorem checkpoint

The independent audit checked all 262 modules, the 870-entry plan, 811 public theorem names and 1,238 direct references. The 1,467 distinct declarations in 1,470 module entries depend only on `propext`, `Classical.choice` and `Quot.sound`. It inspected all 37 new signatures. The earlier register script encountered an existing identifier for the sum at a place. The new summability result for reference masses has its own identifier.

Mathematical review checked the order of quantifiers, the global scalar, the distinction between convergence of the mass product and its positivity, and the restrictions on the tail estimate. Lean required a Borel space on each coordinate to deduce measurability of the projections in the finite-coordinate integral lemma. The application with specified measurable factors does not require this additional condition. No global adelic identification follows from these checks.
