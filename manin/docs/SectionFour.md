# Section 4 progress

The initial checkpoint is [c4f3a1b](https://github.com/rtakloo/formalization/commit/c4f3a1b958c244e707de37992dd0c099f1043fec). This round works on the final argument of [Proposition 4.3, pp. 29–32](https://arxiv.org/pdf/2612.37749v1#page=29). The argument after the translated limit also applies to (S). The proposition as stated concerns (H) and (G).

## The group argument

[The periodization](../Manin/Period.lean) uses the closed discrete subgroup Γ of K. On a compact set a fixed finite sum suffices. Left Γ-invariance then extends a bound on the compact support of the original test to all of K. Right invariance under the chosen level is preserved.

[The unfolding](../Manin/Unfold.lean) translates each summand by left Haar invariance. On the bump support, [a common finite window](../Manin/GroupHeight.lean) follows from the metric ratios and finiteness of rational height windows. [The change of density](../Manin/UnfoldDensity.lean) puts exp(−κ(u(g))) into ν exactly once. [The complex identity](../Manin/ComplexGroup.lean) gives (4.3) with both integrability statements. The [real identity](../Manin/GroupAverage.lean) with constant adelic test and the uniform volume bound imply the smoothed estimate.

[The upper bound](../Manin/GroupUpper.lean) only needs the uniform volume bound for the group height, together with the group and geometric hypotheses. It uses a single normalized compactly supported test. A separate lemma derives compact window support independently of the slice measure by applying the earlier joint control statement with a zero auxiliary measure. The application yields convergence and uniform bounds for the full inverse-height sums and the upper count for all B ≥ 2. [Boundary projection](../Manin/GroupBoundary.lean) transfers the volume estimate of the same adelic data to the group height via the forward operator norm.

[The family for (4.7)](../Manin/GroupFamily.lean) uses the smaller support of a [right-averaged bump](../Manin/RightLevel.lean) inside each neighborhood intersected with a fixed neighborhood of one. This lets the arithmetic application impose the character kernel condition used later in the manuscript. The group application still needs [PeriodComparison](../Manin/FromGroup.lean), existence of the specified small level subgroups, the geometric inputs and the arithmetic identifications. In particular, the integral of the periodization against the quotient measure requires the corresponding quotient normalization.

## The comparison mean

[The comparison mean](../Manin/AdelicMean.lean) uses the measure on the restricted adelic product of the open orbit. Pull back the Brauer set to that product by its map into the ambient adelic space. The factor is β/i, where i is the lattice index in the boundary and lift coordinates. [Integrating out the lifts](../Manin/HeightMarginal.lean) gives a continuous, compactly supported boundary test whose integral is i times the lattice integral. This cancels the denominator. In the arithmetic application the coordinate measure in dimension zero has mass one.

The finite character sum for the unramified group gives β times the simultaneous triviality indicator. This makes the set clopen by continuity. The argument does not require a finite Brauer group of the open orbit. It assumes the evaluation identities and the identification of β with the finite group order.

The paper sums the unramified volume limits in Proposition 3.1. In Lean, [the untwisted limit](../Manin/Untwisted.lean) applies directly to the continuous test φ times the clopen indicator. [The unramified formulation](../Manin/BrauerVolumes.lean) is equivalent, and the finite sum of the integrals equals the integral on the restricted window times the group order. The proof of integrability uses the uniform volume bound in Proposition 3.1, even when the open-orbit measure has infinite total mass. The full ramified assertion remains open.

The mean limit needs escape only in the boundary coordinates. [Each boundary class is assumed nonzero and effective](../Manin/BoundaryEscape.lean) to pass to the stronger filter in the comparison applications. The two charts in [the application](../Manin/FromAdelic.lean) use the same lattice measure. The boundary chart belongs to the adelic comparison, and the anticanonical chart defines the target slice.

## Change of metric

[The transfer theorem](../Manin/MetricTransfer.lean) uses a continuous displacement m on the compact adelic space. The new multiheight is h(x) + m(x). The weight changes by exp(−κ(m(x))). The common log-height pairing gives the pointwise identity. The corresponding change of density for the adelic measure is a hypothesis of `MetricShift` that still requires arithmetic verification.

The shifted joint test is φ(x) exp(−κ(m(x))) ψ(w + m(x)). Its height support lies in the compact image of the original support times the adelic space under subtraction of the displacement. [A partition of unity](../Manin/ProductApprox.lean) approximates this test by finite sums of products supported in that same compact window. The approximation error is controlled on both sides of the limit by constants independent of the tolerance and center. The discrete bound comes from the [box estimate](../Manin/JointSum.lean). The limiting bound uses [the two measure masses](../Manin/JointMean.lean) and the absolute value of β. These prove [convergence for joint tests](../Manin/JointTests.lean) on the original filter.

In [the iterated integral](../Manin/MetricIntegral.lean), translation invariance in the height coordinate leaves only the density factor in the adelic coordinate. The density is positive and [commutes with restriction](../Manin/MetricSupport.lean) to the Brauer set. [The final applications](../Manin/ShiftedLimits.lean) retain the target chart and quotient measure as hypotheses. The smoothed estimates, the mean and its comparison refer only to the original metric. Common conclusions use compact direction families. The additional moving-direction result uses the stronger error estimate.

## From smoothing to (4) and (5) for a given metric

[Finite windows](../Manin/BallPoints.lean) identify the sums for bounded translates with finite subsums. [Transported heights](../Manin/Transport.lean) vary continuously from the local ratio data, and the same finite set works on a compact set of group elements. This gives integrability of the transported sum for each compactly supported probability law.

For a compactly supported height test, fix one enlargement of its support before choosing an error tolerance. [The shift estimate](../Manin/ShiftedTest.lean) controls the product of the adelic test, the shifted height test and exp(−κ(hₖ−h)). Multiplication by 1/H and [the uniform box bound](../Manin/UniformTransport.lean) give an error independent of the center. [The removal argument](../Manin/Removal.lean) chooses the bump after the tolerance and before the limit of centers, with no uniformity assumption over varying bumps.

[A smoothing family](../Manin/BumpFamily.lean) provides arbitrarily small probability laws and a smoothed bound. The argument selects a single compactly supported member to bound box masses. The stronger application assumes (4.7) for every member of that family. The abstract family condition does not characterize the adelic bumps. It permits singular laws. The group construction above supplies absolutely continuous measures in (G). The comparison with (4.4) and the separate bound in (H) remain open.

[The filter of translates](../Manin/TranslationRanges.lean) for the stronger range expresses divergence on each nonzero effective class. It suffices to check the finite nonzero generators under exact generation. Pairings diverge uniformly over a compact set of interior directions. [The exponential change of test](../Manin/FormulaFour.lean) turns (4.1) into (4) for complex height tests. It combines real and imaginary parts and uses exp(−κ(log B · u)) = 1/B^κ(u).

| Application | Required comparison | Consequence |
|---|---|---|
| (G) | Compact families only | [Common conclusions](../Manin/FromComparison.lean) with uniform (4) |
| (H) | All escaping translates | Also (4) for moving directions |
| (S) | Direct box estimate and the stronger translated estimate proved separately | [Common conclusions and moving (4)](../Manin/UniformLimits.lean) without smoothing |

These are implications for the given metrics. The actual adelic mean, the case-specific estimates and the arithmetic data remain open.

## From translated sums to product tests

[The fixed-ray input](../Manin/Translated.lean) uses a complex adelic test and a real compactly supported height test in (4.1). In a chart e with last coordinate κ, write j(v) = e⁻¹(v,1). The [transverse direction set](../Manin/SliceDirections.lean) consists of those v for which j(v) is nonnegative on the effective cone. Its interior maps to the ambient dual cone interior by division by the positive last coordinate near j(v). Convexity makes the relative boundary Haar-null. Outside the slice, one negative pairing contradicts translated cone support for large B.

[The Haar factor](../Manin/TransverseHaar.lean) is uniquely specified by e₍∗₎dt = ν ⊗ dz. [The normalized bump](../Manin/Transverse.lean) contributes (log B)⁻⁽ᵇ⁻¹⁾ upon integration, even for a one-point transverse space of arbitrary Haar mass. The [translated test](../Manin/RayTest.lean) uses the product of this bump and the displacement test q. Its full sum has the stated finite window for every B > 1. Integration leaves just the integral of q.

Keep ψ(h/log B) inside the finite sum. [The replacement by ψ(j(v))](../Manin/RayLimit.lean) uses a uniform error over every term where the translated weight is nonzero. This includes terms where the original ψ vanishes. [Dominated convergence](../Manin/TransverseLimit.lean) uses the bound on all finite sums of absolute weights and a single compact transverse domain for B ≥ 2. [The combined proof](../Manin/ProductLimit.lean) gives the product tests of (4.8). It uses β exactly once and takes the adelic measure already restricted to the Brauer set.

[The direct and smoothing applications](../Manin/FromTranslated.lean) use the global coordinate identity to identify the height-one slice. [The generator application](../Manin/FromGenerators.lean) uses the specified quotient measure, a strict separator and lower height bounds. The normalized separator lies in a relatively open subset of the slice, giving [positive α](../Manin/SlicePositive.lean). Neither the arithmetic lattice normalization nor the existence of the required generators for each case follows from these analytic implications.

## Vague convergence for arbitrary compactly supported tests

[The point measure](../Manin/PushSlice.lean) assigns each rational point mass 1/H(x) at its adelic point and height vector. Its normalized pushforward is [a sum of Dirac measures](../Manin/DiscreteSlice.lean) at the triples of adelic point, scaled height and displacement. For every B > 1 the restriction to z ≤ R is exactly the sum over the height window B exp(R). This handles repeated atoms and gives finite mass on compacts. [The limiting product](../Manin/LimitSlice.lean) contains β once and uses Lebesgue measure on the displacement line.

[Product approximation](../Manin/TripleApprox.lean) uses a real partition of unity in the last coordinate and the earlier complex approximation for the first two. All supports stay in a single compact rectangle independent of the required precision. A [nonnegative product cutoff](../Manin/TripleTests.lean) equal to one there has convergent integrals, which [bound the two approximation errors](../Manin/VagueCutoff.lean).

[The resulting convergence](../Manin/FullSlice.lean) covers every compactly supported continuous complex test. [The application](../Manin/VagueSlice.lean) needs the interior ray limits, box bounds, cone support, height pairing, nonnegative β and the specified quotient measure. The identification of the abstract adelic measure with the Brauer restriction is an arithmetic input. No finiteness of total mass on the displacement line is used.

## From continuous product tests to sharp intervals

[The product-test implication](../Manin/FromProducts.lean) replaces the localized measure assumption by [continuous product-test convergence](../Manin/Products.lean) from (4.8). The finite cutoff sum equals the full sum for B > 1 and is independent of any larger valid support bound.

For a fixed interval [a,c], [choose one compact cutoff](../Manin/Localization.lean) equal to one there. Use an upper displacement bound at least c. If z is a complex weight and m ≥ ‖z‖, the three real weights m, m + Re z and m + Im z are nonnegative. The coefficients −1−i, 1, i reconstruct z. [The limiting densities](../Manin/CutoffDensity.lean) use the norm bound on each of the two integrals and β ≥ 0. [The discrete measures](../Manin/PositiveMeasures.lean) allow zero weights and repeated locations.

Apply the product limit with both the original tests and their norms. This yields [convergence of the three pieces](../Manin/ComplexLocalization.lean) for every bounded continuous displacement test. Their limiting measures are absolutely continuous. The null-endpoint argument recovers the exact sharp sums for every closed subinterval. The construction needs no assumption of interval convergence or of positive total mass for the individual components.

The separate [upper count](../Manin/UpperCount.lean) applies the depth-one tail bound at a larger height L B, with L ≥ exp(2) chosen large enough for all B ≥ 2. Points of height exactly B fall strictly inside the tail. The version for smoothed bounds takes a nonzero anticanonical class directly. It uses neither (4.8) nor the positivity of the leading constant. The group application above supplies the smoothed bound in (G).

## Earlier geometric and closure reductions

[The combined implication](../Manin/SectionFourConclusion.lean) now supplies the chart, motion bound, interval passage, slab covering, box mass and closure argument. In the supplied model it proves (5), identifies the two closures and the restriction of the ambient measure, and proves positivity and the counting asymptotic. Its inputs still include the localized weak convergence, the uniform smoothed bound, geometric height and measure data, positive α and β, and the reciprocity inclusions. See the [next assignments](Next.md).

| Step | Verified implication | Remaining work |
|---|---|---|
| [Lemma 1.3 and compact control](../Manin/ConeControl.lean) | Generator lower bounds and a strictly positive functional give a translate. Interior membership and the height pairing then bound all scaled heights | Construct generators and prove the lower bounds and the identifications |
| [Lemma 4.1](../Manin/Motion.lean) | Finite continuous local ratios on each compact set give uniform small motion near the identity and a uniform bound on compact sets | Construct ratios from linearizations and control the good places |
| [Lemma 4.2](../Manin/Smoothing.lean) | Uniform smoothed estimates and bounded motion give the inverse-height mass bound for finite subsums | Realize the group data and prove the boundary volume bound and the separate smoothed estimate in (H) |
| [Endpoint approximation](../Manin/Endpoints.lean) | Weak convergence of localized finite positive measures with atom-free limits yields the closed-interval version | See the product-test proof above for the conditional realization |
| [Chart](../Manin/Chart.lean) and [grid](../Manin/SlabGrid.lean) | A nonzero evaluating class and the dimension identity give coordinates. Rounding gives a uniform covering constant even in rank one | Measure normalization in these coordinates is separate |
| [Closure and positivity](../Manin/Closure.lean) | Full support and (5) imply density via separating tests. The Brauer restriction then equals the rational-closure restriction | Verify full support, nonempty orbit, clopenness, both initial inclusions, and positive α and β for the actual data |

The chart-free statement uses D.b = dim E and obtains a ≠ 0 from positive slice mass and support. It uses a compactly supported smoothing probability measure distinct from the adelic mass and the point measure in (4.8). No weak approximation theorem or closure equality is assumed.

## Earlier truncation checkpoint

For a common collection of data D and one family of boxes, [SectionFour.lean](../Manin/SectionFour.lean) combines the two proofs. The result `formula5_of_intervalTests_and_boxes` has four explicit mathematical inputs. The result `count_asymptotic_of_intervalTests_and_boxes` also assumes positivity of αβτ. These statements assume a compact adelic space, a locally compact Hausdorff height space, finite measures in D and positive rank.

| Open input | Where it comes from | What the proof uses |
|---|---|---|
| `IntervalTests` | (4.8) and endpoint approximation | A limit for weighted sums on every closed interval with continuous real displacement test and compactly supported height test |
| `CompactControl` | (1.6), bigness and the slice measure | A compact set containing almost all slice mass and all normalized heights in windows for B ≥ 2 |
| `BoxMass` | (4.6) | Uniform bound M on finite sums of inverse heights inside one translated box |
| `SlabCover` | Projection along a vector with κ equal to one | At most K (log B)^(b−1) boxes cover each unit strip, uniformly in B ≥ 2 and the strip index |

The [bounded interval proof](../Manin/SlabLimits.lean) multiplies the height test by a compactly supported function equal to one on the controlling set. With z = log H(x) − log B it uses exp(z)/H(x) = 1/B and integrates exp(z) on [−n,0]. The limiting factor is 1 − exp(−n). It recovers `SlabLimits` for every continuous height test.

The [tail proof](../Manin/BoxTail.lean) allows overlapping boxes. Nonnegative inverse heights give a mass bound by summing over the cover. The new points in a cutoff increment lie in [−k−1,−k), so none is counted twice across strips. With U a bound on the absolute product of the tests, the tail is at most U K M exp(−n)/(1 − exp(−1)). For each fixed B the window is finite, so some finite cutoff already exhausts it. This also covers b = 1.

## Original tasks at the truncation checkpoint

| Source | Remaining task |
|---|---|
| Lemma 4.1, p. 27 | Control the variation of transported heights globally using local continuity and good places |
| Lemma 4.2, p. 29 | Deduce (4.6) from smoothed bounds and establish the supplementary upper count in (G) |
| Proposition 4.3, pp. 29–30 | Implement the smoothed comparison, range of translates in each case, shrinking supports and metric change |
| (4.8), pp. 30–31 | Prove vague convergence with the normalized measures. See the conditional proof above |
| Closed interval tests, p. 31 | Pass from compact continuous tests to characteristic functions of closed intervals, proving endpoint nullity and handling complex weights |
| Geometric estimates, pp. 31–32 | Construct compact control, the fixed box shape and its uniform strip covering in the actual dual Picard space |
| Closure and positivity, p. 32 | First use the measure restricted to the Brauer set. Deduce density by supported tests and full support, then transfer to the rational closure and identify the constant |

The box family in Lean is abstract. For an application it must be the same family in both box hypotheses. Likewise, `Formula5 D` is for the measure supplied in D. The proof does not replace the Brauer set by the closure automatically. The β factor occurs once, outside the restricted measure. The [register](../Dependencies.tsv) tracks individual conditional deductions.

## Verification of the first 18 theorems

Each of the three new proof modules and the root import file passed `lake env lean`. Intermediate failures in a denominator rewrite and a finite-sum inequality were corrected. The complete `python3 check.py` run succeeded with 18 public theorem names, an acyclic 34-entry plan and 68 declarations in the transitive axiom audit. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`.

An independent verifier checked all 18 theorems in a separate Lean session. An independent mathematical referee checked the endpoints, uniformity, measure convention and outstanding assumptions against the paper. Neither review establishes the four open inputs.

## Verification of the 45-theorem checkpoint

The individual Lean checks, full library build and `python3 check.py` succeeded after all imports and register entries were assembled. A preliminary plan check caught an unfinished import list while the chart module was being written. An earlier text scan flagged an English word in a comment, which was rephrased. The final 65-entry graph is acyclic. The kernel audit covered 107 project declarations, with only `propext`, `Classical.choice` and `Quot.sound`. The checker now compares imported public theorem names with the register, excluding generated declarations without source ranges, private names and projections. These exclusions do not apply to the axiom audit.

An independent verifier enumerated the environment separately and checked all 45 theorem axiom reports. Reviewers checked modules they did not author against the source, including the rank-one case, the strip endpoints, the fixed bump and the order of the closure argument. This is a count of Lean declarations, not of completed manuscript results.

## Verification of the 72-theorem checkpoint

The full build, direct Lean checks and `python3 check.py` passed. The register has 91 nodes. An initial plan check exposed a missing control entry, now restored. Independent review corrected the dependency of the chart construction on nonvanishing of the class. The upper count uses this hypothesis separately. The independent verifier reproduced the declaration count of 156 and checked each public theorem. All axiom reports were confined to `propext`, `Classical.choice` and `Quot.sound`. The mathematical review covered the cutoff, the three positive measures, the interval endpoints and the final application. Convergence for continuous product tests remains an input.

## Verification of the 108-theorem checkpoint

All changed Lean modules passed direct checks and the full library build succeeded. A first check of the generator application was started before its imported positivity module was built. The check passed once the dependency was available. Earlier elaboration errors in the interior and integral arguments were corrected. The 128-node register is acyclic. The full audit matched all 108 registered public theorems and checked 214 project declarations for transitive axioms. Only `propext`, `Classical.choice` and `Quot.sound` occurred.

Independent mathematical review covered the summation window, approximation on the full weight support, rank one, the Haar factor and the noncircular generator argument. The review identified two misleading register dependencies. The direct box route now stands separately from the smoothed implementation, and the geometric deduction of α positivity is separate from the open β input. The measured scope is the conditional Lean argument. The uniformity and moving directions in (4), full vague convergence, the proof of (4.1) and the arithmetic realizations remain open.

A separate Lean verification loaded all 41 source modules, checked all 108 theorem axiom reports individually and confirmed the residual premises of the three applications.

## Verification of the 152-theorem checkpoint

The changed modules passed their direct Lean checks. The full library build and audit passed with a 176-node acyclic register and 322 declarations. All 152 registered public theorems matched the imported library. The audit found only `propext`, `Classical.choice` and `Quot.sound`. During development, the transport factorization needed a final ring identity, the shift proof required rewriting before simplification, and the range conversion reached the elaborator heartbeat limit. Naming the intermediate convergence statements resolved the timeouts with the default limit.

Independent mathematical review checked the exponential sign and normalization, finite windows, the quantifiers in the removal argument and the distinction between the two direction ranges. It confirmed that the comparison application discharges both direct estimates for the supplied metric. The edges to those earlier inputs through the generic results in the register describe how those results are used.

An independent Lean run loaded all 55 modules, checked the axiom reports of all 152 public theorems individually, and confirmed the precise hypotheses of the six applications in UniformLimits and FromComparison.

## Verification of the 181-theorem checkpoint

The full build, audit, direct module checks and 205-node plan passed. A first direct check of the joint mean ran before the imported support bounds were built. The check passed after the dependency build. The final audit matched 181 public theorem names and inspected 374 declarations. The only transitive axioms were `propext`, `Classical.choice` and `Quot.sound`.

Independent mathematical review checked the signs of the shift and the density, fixed approximation support, integrability, the full-support argument and the two ranges of directions. The verifier extracted 243 direct references among the public theorems from the elaborated statements and proofs. Every reference was present in the transitive closure of the register. This check does not identify hidden assumptions in mathematical definitions.

A separate Lean pass verified all 66 modules and all 181 individual axiom reports. The shifted applications use the original bounds and the target chart and quotient measure.

## Verification of the 204-theorem checkpoint

The full build and audit matched all 204 public theorems and checked 453 declarations. The only transitive axioms were `propext`, `Classical.choice` and `Quot.sound`. The source plan has 234 nodes. The new audit reads direct references from public theorem statements and proof terms. All 274 pairs were connected by paths in the register. A verifier reproduced this result and confirmed that an intentionally removed edge was detected in a separate in-memory test. Definitions, auxiliary declarations and the meaning of premises still need independent review.

Separate verification covered 75 source modules, all 23 new theorem axiom reports and the two resulting application types. Independent review confirmed the continuous indicator argument, the index cancellation and the role of the restricted adelic product. Earlier errors in the finite-index filter rewrite and the indicator integral rewrite were corrected before the direct module checks. The arithmetic realizations in §§1–3 remain inputs to the comparison.

## Verification of the 239-theorem checkpoint

Direct module checks, the full build and the audit passed. The dependency plan has 272 entries and accounts for 329 direct links between public theorems. The axiom audit of 518 distinct declarations found only `propext`, `Classical.choice` and `Quot.sound`. The independent verifier reconciled the 519 module entries with those declarations. Both GroupUpper and SliceMeasure emit the same generated equation for SliceSupport. The audit now records both counts.

Independent source review covered the direction of Haar translation, the single inverse-height density, compact support, level restrictions, boundary projection and the compact direction range in (G). The verifier separately checked the new application signatures and all 35 new public axiom reports. During development, the Urysohn support inclusions, the finite sum rewrites and the explicit choice of the auxiliary data in the window projection needed corrections. The resulting Lean checks passed. The group comparison and arithmetic hypotheses remain open.

## Verification of the 256-theorem checkpoint

All eight new modules and the library root passed direct Lean checks. The full build and audit covered 553 distinct declarations from 554 module entries. The register matched all 256 public theorems and contained paths for all 352 direct links. Only `propext`, `Classical.choice` and `Quot.sound` appeared. An independent verifier reproduced the counts across 98 modules and checked all 17 new public axiom reports.

The initial three-factor approximation timed out until the tube membership was given an explicit type. The final application required naming the height data and the evaluation functional. Both corrections passed the final checks. Independent source review confirmed the normalized pushforward, closed upper endpoint, multiplicities, common support bounds and the rank-one case. The compiled application takes no product-test convergence hypothesis.
