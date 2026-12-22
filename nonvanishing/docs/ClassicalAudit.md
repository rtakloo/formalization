# Statement audit, Sections 1–19

> **Historical note.** This audit uses December 13 numbering. The [current register](Claims.md) links each classical item to the verified declarations for December 22.

Source `Quadratic_Twists_2026-12-13_18-02-00_CST.tex`, SHA-256 `0df8d62c4ac05a088b90b023aab2f1190eb265af470ef0161aa775663ab456d9`. The 21 numbered statement blocks each matched the TeX lines indicated by Claims.md exactly, comparing lines joined by newline characters against the corresponding fenced TeX block. All conclusions retain the explicit inputs of the indicated Lean declaration.

| Claim | Endpoint | Checks and qualifications |
|---|---|---|
| 1.1 | SemiPowers.theorem_1_1 | BothProbabilities uses the minimum of counting and normalized harmonic proportions, constant 1/10^16. Simultaneous nonzero and strict thresholds at every positive loss for fixed pairs. Detector estimates internal here. |
| 1.2 | CountingWindows.theorem_1_2 | Counting, open rectangles, continuous nonnegative local tests. Includes sign and method-of-moments inputs. |
| 1.3 | CorollaryPlus.corollary_1_3 | Both eigenline conclusions via external correspondences. |
| 1.4 | SingleDensity.density_from_formulas, quarter | Fixed conductor power and constant. Both laws and the subpower specialization. |
| 1.5 | LocalConditions.local_from_formulas | Both local laws, continuous nonnegative tests, interval boxes. Conditioning uses positive mass. |
| 2.1 | TraceBounds.equation_2_1, equation_2_2, equation_2_3 | Both range restrictions and q^(2/3). Separate complex first trace with qr ≤ K^(1−η) for any A > 0. Pointwise estimate separate. |
| 2.2 | TraceBounds.equation_2_4, equation_2_4_square | Fixed pair with lcm period. Square separately. |
| 3.1 | FiniteBounds.lemma_3_1 | Both sums, absolute constant, phases K and 2−K. Coordinates (x,m), y=Qm−x. Includes Q=1. |
| 4.1 | ClassicalFour.lemma_4_1, amplitude_bound, squareMain_one | Relative to BalkanovaFrolenkov only. q=1, even halfWeight, 1≤r≤K. Exact phase, amplitude, diagonal and K^(−3/2) r^(1/2+ε) loss. |
| 6.1 | StationaryPhase.lemma_6_1 | Constants precede forms and insertions. Factor Q/√(qᵢqⱼ), Q²v≤K^(1−η), arbitrary positive u covering Q²uv≤K^(1−η). |
| 7.1 | Scaled.support, covered, FiniteBounds.lemma_7_1 | Coprimalities and AB+CL=(q/g)²v explicit. Separated terms, count ≤4096·4^⌈4^(1/ε)⌉gq^ε. Includes zero values. |
| 10.1 | SingleDensity.lemma_10_1 | Raw harmonic sum, smooth compactly supported profile vanishing from 1 on, threshold (log K)^(3/2+ε). Finer scale in prose separate. |
| 11.1 | EulerTruncation.lemma_11_1, eulerExpansion | Finite-prime identity and truncation via Hecke relations and prime bound. |
| 12.1 | MixedLimit.proposition_12_1 | Five limits including unequal cross term, common excluded prime set, 0<a<1/3 and continuous real tests. |
| 13.1 | General.intersection_limit | Set d=2/θ−2c and C=10, hence 0<d<4. Estimates.cube uses upper envelope tending to C³. Right-hand limit of lower limits. |
| 14.1 | AllProjections.lemma_14_1 | DetectorLength controls exponent. Zero means, same and cross moments, c>1.025 and higher moments under positivity and normalization. |
| 16.1 | AllIntervals.lemma_16_1 | Six tests including cross term. Interval criterion for probabilities external. |
| 16.2 | ConditionalProjection.lemma_16_2 | Positive mass gives eventual positive denominator, projected covariances and high moments. Cubic moment ≤10³. |
| 18.1 | Theorem18.theorem_18_1 | Open interval lower limit, upper-tail limsup and sharper size liminf for both laws with local masses. No limiting log q/log K required. |
| 19.1 | Theorem19List.theorem_19_1_fixed, theorem_19_1_growing | Both laws, n/(n+3), fixed infinite sequence, arbitrary divergent initial-segment lengths and each fixed multiplicity. Includes n=0. |
| 19.2 | Theorem19Span.theorem_19_2, bounded_loss, span_count, linear_count | Every β<1 gives eventual dimension ≥β times the dyadic prime count even for α<1/2. Loss ≤32·10^16. Both counts. First count uses the joint law in this route. |

## Section 4 input and proof

The [Balkanova–Frolenkov article](https://ems.press/content/serial-article-files/32542), JEMS 23 (2021), 1333–1380, gives kernel data in Corollary 5.2 and Lemmas 5.4, 5.8, and the exact trace and tail in Lemmas 6.1–6.2, (6.1)–(6.2), p. 1362. The external predicate quantifies the kernels jointly and retains their midpoint data and differential equation. The trace uses the unnormalized harmonic mean, central point k in classical normalization (1/2 in unitary normalization), and K=2k. The parity factor is simplified inside Lean. For (6.2), the parameter is K/4, kernel index K/2, exponent 1/4, and the series starts at m=1. For K≥16, r≤K implies r≤(K/4)². The external predicate supplies no uniform oscillatory approximation.

* ClassicalFourEnergy bounds w²+(w′)²/Q by its midpoint value A², with Q=κ²+1/(4 sin²t). The derivative has the weak sign of cos t. Cauchy's mean value theorem against cot t gives error |A|/(4κ sin t), avoiding the Volterra bootstrap.
* ClassicalFourLegendre differentiates z=(1−cos t)/2 and g=√(sin t) to derive the oscillator. ClassicalFourDiscrete converts phase and denominator exactly at t=2 arctan√(x/y).
* ClassicalFourAmplitude proves monotonicity of √n Γ(n)/Γ(n+1/2) at positive integers by recurrence.
* ClassicalFourSum proves ∑(xy)^(−3/4)≤8/√r by telescoping and reflection. ClassicalFourFinite uses Cost.divisorBound at ε/2. This includes the empty sum at r=1.
* ClassicalFourTail proves decay by (√K)^(−n) for every natural n. ClassicalFour takes n=3 and combines both errors. squareMain_one identifies the diagonal using triviality modulo one.

## Remaining checks

The audit compared statements and principal interfaces. It does not rederive every auxiliary proof, perform a transitive axiom audit or verify every analytical input against primary literature. The earlier External.md description of DetectorCorrelations and DetectorPowers concerns the intermediate pair_from_formulas. SemiPowers discharges those hypotheses. The direct Section 4 proof of (2.1) and Section 19's independence from the joint law are separate alternative arguments not certified by these numbered endpoints.
