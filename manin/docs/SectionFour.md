# Section 4 progress

The initial checkpoint is [c4f3a1b](https://github.com/rtakloo/formalization/commit/c4f3a1b958c244e707de37992dd0c099f1043fec). This round works on the final argument of [Proposition 4.3, pp. 29–32](https://arxiv.org/pdf/2612.37749v1#page=29). The argument after the translated limit also applies to (S). The proposition as stated concerns (H) and (G).

## Latest conditional result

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
