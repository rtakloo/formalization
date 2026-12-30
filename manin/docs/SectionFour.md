# Section 4 progress

The initial checkpoint is [c4f3a1b](https://github.com/rtakloo/formalization/commit/c4f3a1b958c244e707de37992dd0c099f1043fec). This round works on the final argument of [Proposition 4.3, pp. 29–32](https://arxiv.org/pdf/2612.37749v1#page=29). The argument after the translated limit also applies to (S). The proposition as stated concerns (H) and (G).

## What Lean checks

For a common collection of data D and one family of boxes, [SectionFour.lean](../Manin/SectionFour.lean) combines the two proofs. The result `formula5_of_intervalTests_and_boxes` has four explicit mathematical inputs. The result `count_asymptotic_of_intervalTests_and_boxes` also assumes positivity of αβτ. These statements assume a compact adelic space, a locally compact Hausdorff height space, finite measures in D and positive rank.

| Open input | Where it comes from | What the proof uses |
|---|---|---|
| `IntervalTests` | (4.8) and endpoint approximation | A limit for weighted sums on every closed interval with continuous real displacement test and compactly supported height test |
| `CompactControl` | (1.6), bigness and the slice measure | A compact set containing almost all slice mass and all normalized heights in windows for B ≥ 2 |
| `BoxMass` | (4.6) | Uniform bound M on finite sums of inverse heights inside one translated box |
| `SlabCover` | Projection along a vector with κ equal to one | At most K (log B)^(b−1) boxes cover each unit strip, uniformly in B ≥ 2 and the strip index |

The [bounded interval proof](../Manin/SlabLimits.lean) multiplies the height test by a compactly supported function equal to one on the controlling set. With z = log H(x) − log B it uses exp(z)/H(x) = 1/B and integrates exp(z) on [−n,0]. The limiting factor is 1 − exp(−n). It recovers `SlabLimits` for every continuous height test.

The [tail proof](../Manin/BoxTail.lean) allows overlapping boxes. Nonnegative inverse heights give a mass bound by summing over the cover. The new points in a cutoff increment lie in [−k−1,−k), so none is counted twice across strips. With U a bound on the absolute product of the tests, the tail is at most U K M exp(−n)/(1 − exp(−1)). For each fixed B the window is finite, so some finite cutoff already exhausts it. This also covers b = 1.

## Work remaining in the paper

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

## Verification on 30 December 2026

Each of the three new proof modules and the root import file passed `lake env lean`. Intermediate failures in a denominator rewrite and a finite-sum inequality were corrected. The complete `python3 check.py` run succeeded with 18 public theorem names, an acyclic 34-entry plan and 68 declarations in the transitive axiom audit. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`.

An independent verifier checked all 18 theorems in a separate Lean session. An independent mathematical referee checked the endpoints, uniformity, measure convention and outstanding assumptions against the paper. Neither review establishes the four open inputs.
