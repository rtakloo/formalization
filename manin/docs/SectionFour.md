# Section 4 progress

The initial checkpoint is [c4f3a1b](https://github.com/rtakloo/formalization/commit/c4f3a1b958c244e707de37992dd0c099f1043fec). This round works on the final argument of [Proposition 4.3, pp. 29–32](https://arxiv.org/pdf/2612.37749v1#page=29). The argument after the translated limit also applies to (S). The proposition as stated concerns (H) and (G).

## From translated sums to product tests

[The fixed-ray input](../Manin/Translated.lean) uses a complex adelic test and a real compactly supported height test in (4.1). In a chart e with last coordinate κ, write j(v) = e⁻¹(v,1). The [transverse direction set](../Manin/SliceDirections.lean) consists of those v for which j(v) is nonnegative on the effective cone. Its interior maps to the ambient dual cone interior by division by the positive last coordinate near j(v). Convexity makes the relative boundary Haar-null. Outside the slice, one negative pairing contradicts translated cone support for large B.

[The Haar factor](../Manin/TransverseHaar.lean) is uniquely specified by e₍∗₎dt = ν ⊗ dz. [The normalized bump](../Manin/Transverse.lean) contributes (log B)⁻⁽ᵇ⁻¹⁾ upon integration, even for a one-point transverse space of arbitrary Haar mass. The [translated test](../Manin/RayTest.lean) uses the product of this bump and the displacement test q. Its full sum has the stated finite window for every B > 1. Integration leaves just the integral of q.

Keep ψ(h/log B) inside the finite sum. [The replacement by ψ(j(v))](../Manin/RayLimit.lean) uses a uniform error over every term where the translated weight is nonzero. This includes terms where the original ψ vanishes. [Dominated convergence](../Manin/TransverseLimit.lean) uses the bound on all finite sums of absolute weights and a single compact transverse domain for B ≥ 2. [The combined proof](../Manin/ProductLimit.lean) gives the product tests of (4.8). It uses β exactly once and takes the adelic measure already restricted to the Brauer set.

[The direct and smoothing applications](../Manin/FromTranslated.lean) use the global coordinate identity to identify the height-one slice. [The generator application](../Manin/FromGenerators.lean) uses the specified quotient measure, a strict separator and lower height bounds. The normalized separator lies in a relatively open subset of the slice, giving [positive α](../Manin/SlicePositive.lean). Neither the arithmetic lattice normalization nor the existence of the required generators for each case follows from these analytic implications.

## From continuous product tests to sharp intervals

[The product-test implication](../Manin/FromProducts.lean) replaces the localized measure assumption by [continuous product-test convergence](../Manin/Products.lean) from (4.8). The finite cutoff sum equals the full sum for B > 1 and is independent of any larger valid support bound.

For a fixed interval [a,c], [choose one compact cutoff](../Manin/Localization.lean) equal to one there. Use an upper displacement bound at least c. If z is a complex weight and m ≥ ‖z‖, the three real weights m, m + Re z and m + Im z are nonnegative. The coefficients −1−i, 1, i reconstruct z. [The limiting densities](../Manin/CutoffDensity.lean) use the norm bound on each of the two integrals and β ≥ 0. [The discrete measures](../Manin/PositiveMeasures.lean) allow zero weights and repeated locations.

Apply the product limit with both the original tests and their norms. This yields [convergence of the three pieces](../Manin/ComplexLocalization.lean) for every bounded continuous displacement test. Their limiting measures are absolutely continuous. The null-endpoint argument recovers the exact sharp sums for every closed subinterval. The construction needs no assumption of interval convergence or of positive total mass for the individual components.

The separate [upper count](../Manin/UpperCount.lean) applies the depth-one tail bound at a larger height L B, with L ≥ exp(2) chosen large enough for all B ≥ 2. Points of height exactly B fall strictly inside the tail. The version for smoothed bounds takes a nonzero anticanonical class directly. It uses neither (4.8) nor the positivity of the leading constant. Proving the smoothed bound for (G) from the group integral remains open.

## Earlier geometric and closure reductions

[The combined implication](../Manin/SectionFourConclusion.lean) now supplies the chart, motion bound, interval passage, slab covering, box mass and closure argument. In the supplied model it proves (5), identifies the two closures and the restriction of the ambient measure, and proves positivity and the counting asymptotic. Its inputs still include the localized weak convergence, the uniform smoothed bound, geometric height and measure data, positive α and β, and the reciprocity inclusions. See the [next assignments](Next.md).

| Step | Verified implication | Remaining work |
|---|---|---|
| [Lemma 1.3 and compact control](../Manin/ConeControl.lean) | Generator lower bounds and a strictly positive functional give a translate. Interior membership and the height pairing then bound all scaled heights | Construct generators and prove the lower bounds and the identifications |
| [Lemma 4.1](../Manin/Motion.lean) | Finite continuous local ratios on each compact set give uniform small motion near the identity and a uniform bound on compact sets | Construct ratios from linearizations and control the good places |
| [Lemma 4.2](../Manin/Smoothing.lean) | Uniform smoothed estimates and bounded motion give the inverse-height mass bound for finite subsums | Identify these with the full sum, supply the group comparison and prove the supplementary count |
| [Endpoint approximation](../Manin/Endpoints.lean) | Weak convergence of localized finite positive measures with atom-free limits yields the closed-interval version | Construct the weighted measures and prove convergence from (4.8) |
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
| (4.8), pp. 30–31 | Prove vague convergence with the correctly normalized slice and displacement measures |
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
