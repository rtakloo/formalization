# Finite-cover averaging in the §14 period argument

`Manin/HomPeriodCoverAveraging.lean` proves a conditional but substantive final averaging step for Theorem 14.4. It works with a sequence of finite component sets, nonnegative real weights summing to one, component source measures, projection maps and a full quotient measure. The component sets, weights, projections, source measures and full measures may all change with the sequence index.

The structure `HomCoverMeasures` **requires** the measure identity

\[
  \pi_i=\sum_{c\in C_i}w_{i,c}(p_{i,c})_*\mu_{i,c}.
\]

It does not construct the manuscript's stabilizer quotient or prove this identity. The weights sum to one, but neither the source measures nor the full measure are asserted to be probability measures. In a manuscript application, the normalization of the source measures and the precise covering multiplicity must be checked when establishing `full_eq` and the cover-level limit.

## Checked deductions

- `hom_cover_integral_eq_sum` derives the full integral as the weighted sum of component integrals using the pushforward measure identity. It requires integrability on each pushed component and strong measurability of the test.
- `hom_cover_weighted_bound` proves that a normalized nonnegative finite average inherits a uniform absolute error bound.
- `hom_cover_uniform_of_sequential` proves the varying-index selection step: convergence for **every** admissible choice `σ i ∈ C_i` implies eventual uniform convergence over `C_i`. Nonemptiness of each `C_i` follows from the weight-sum equation.
- `hom_cover_period_tendsto_of_sequential` combines the selection step, finite averaging and the measure identity to obtain convergence of the full quotient integral.
- `homPeriod_tendsto_of_cover_sequential` applies this to the existing `homPeriod` definition. It does not assume a `HomPeriodLimit` or a full-period limit.

The additional uniform-premise versions `hom_cover_weighted_tendsto`, `hom_cover_period_tendsto` and `homPeriod_tendsto_of_cover` expose the intermediate result.

## Remaining application work

The manuscript's stabilizer groups and quotients vary with the orbit point. The `homPeriod` specialization here fixes `G`, `H`, `Q` and `L` across the sequence and lets the period measures, sections, test functions and finite cover data vary. Applying it therefore requires common quotient charts, or a dependent-type version of the corollary. More importantly, the manuscript must construct the finite cover and prove `full_eq` from its right-Haar measures and normalized stabilizer periods, with no omitted kernel multiplicity. The cited Gorodnik–Oh weak-limit statement, tightness, nondivergence and strong-approximation hypotheses must supply the cover-level sequential convergence for **every varying component choice**. This module proves none of those geometric, analytic or literature-applicability inputs. The register row `h-period-averaging` and Theorem 14.4 remain open.

## Verification

Direct `lake env lean Manin/HomPeriodCoverAveraging.lean` passed with no diagnostics after the declarations were written. `lake build Manin.HomPeriodCoverAveraging` passed (`2163/2163`). A direct `#print axioms` check on all eight theorem declarations reported only `propext`, `Classical.choice` and `Quot.sound`. The shared bootstrap gate is to be reported separately by the integrator. No manuscript theorem is claimed complete by this file.
