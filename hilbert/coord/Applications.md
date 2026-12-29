# Ten Hilbert modular results

The [claim register](../../nonvanishing/docs/Claims.md) gives the statements. [Manuscript.tsv](../../Manuscript.tsv) locates them in [v1](https://hexagonmath.org/2612.06160v1). Each entry below links to Lean declarations, their audited types and the mathematical argument identifying the data and normalizations.

**Scope.** Lean verifies deductions under explicit hypotheses. The cited representation theory and analytic results, the choice of mathematical objects realizing those hypotheses and the correspondence to the paper are external to Lean. Read the complete declaration, including the definitions of bundled inputs. The printed list of outer proof arguments alone cannot show what a structure assumes.

| Statement | Conclusion | Application notes |
|---|---|---|
| [Theorem 22.1](#item-22-1) | The quarter lower bound along individual eligible weights | [Inputs and specialization](PairedApplications.md) |
| [Corollary 22.2](#item-22-2) | The quarter bound when N divides D | [Inputs and specialization](RationalApplications.md) |
| [Corollary 22.3](#item-22-3) | Local Hecke statistics and conditioning on boxes | [Inputs and specialization](LocalApplication.md) |
| [Lemma 23.1](#item-23-1) | Local tests for conductor and sign conditions | [Inputs and specialization](LocalInputs.md) |
| [Lemma 23.2](#item-23-2) | Local scalars and transforms | [Inputs and specialization](LocalInputs.md) |
| [Proposition 24.1](#item-24-1) | Three trace estimates for a common choice of tests | [Inputs and specialization](TraceInputs.md) |
| [Proposition 27.1](#item-27-1) | Average bound for the regular orbits | [Inputs and specialization](TraceInputs.md) |
| [Lemma 29.1](#item-29-1) | Normalization of the harmonic weights | [Inputs and specialization](PairedApplications.md) |
| [Lemma 29.2](#item-29-2) | Uniform removal of harmonic weights | [Inputs and specialization](PairedApplications.md) |
| [Corollary 30.1](#item-30-1) | Atkin–Lehner patterns at squarefree level | [Inputs and specialization](RationalApplications.md) |

<a name="item-22-1"></a>

## Item 22.1

**Theorem 22.1.** The family has order K. For each q < 1/4 the proportion eventually exceeds q on the weights with the required sign. This is a lower limit, with no balance condition. The finite-union observation after the theorem is a further mathematical deduction.

- [`harmonic_paired_main`](../HilbertHarmonicPairedMain.lean#L54) · [type and premises](../verification/Premises-23.txt#L69)
- [`harmonic_weight_quarter`](../HilbertHarmonicWeightExhaustion.lean#L171) · [type and premises](../verification/Premises-22.txt#L7130)

[Statement](../../nonvanishing/docs/Claims.md#item-22-1) · [Application](PairedApplications.md)

<a name="item-22-2"></a>

## Item 22.2

**Corollary 22.2.** Use the divisibility branch with (−1)^(K/2) D > 0, both in the whole newspace and for each fixed pattern of Atkin–Lehner signs.

- [`harmonic_reverse_new`](../HilbertHarmonicReverseNew.lean#L50) · [type and premises](../verification/Premises-22.txt#L4545)
- [`harmonic_reverse_axis`](../HilbertHarmonicReverseAxis.lean#L84) · [type and premises](../verification/Premises-23.txt#L2638)
- [`harmonic_whole_new`](../HilbertHarmonicWholeNew.lean#L50) · [type and premises](../verification/Premises-23.txt#L2355)

[Statement](../../nonvanishing/docs/Claims.md#item-22-2) · [Application](RationalApplications.md)

<a name="item-22-3"></a>

## Item 22.3

**Corollary 22.3.** Use the original representation for the Hecke coordinates. The means range over all admissible weights. The bounds with the central-value event inserted are restricted to eligible weights.

- [`harmonic_paired_local`](../HilbertHarmonicPairedLocal.lean#L58) · [type and premises](../verification/Premises-23.txt#L313)
- [`harmonic_main_local_exhaustion`](../HilbertHarmonicLocalExhaustion.lean#L146) · [type and premises](../verification/Premises-23.txt#L2183)

[Statement](../../nonvanishing/docs/Claims.md#item-22-3) · [Application](LocalApplication.md)

<a name="item-23-1"></a>

## Item 23.1

**Lemma 23.1.** The approximation is uniform on the tempered dual with a common conductor bound for the supports. The indicated conductor cutoffs are exact.

- [`harmonic_newvector_test_application`](../HilbertHarmonicTestApplication.lean#L129) · [type and premises](../verification/Premises-22.txt#L5093)

[Statement](../../nonvanishing/docs/Claims.md#item-23-1) · [Application](LocalInputs.md)

<a name="item-23-2"></a>

## Item 23.2

**Lemma 23.2.** Use the same normalized Kirillov model, shell vector, Haar measures and additive character in both scalar identities.

- [`harmonic_scalar_application`](../HilbertHarmonicScalarApplication.lean#L146) · [type and premises](../verification/Premises-22.txt#L5018)

[Statement](../../nonvanishing/docs/Claims.md#item-23-2) · [Application](LocalInputs.md)

<a name="item-24-1"></a>

## Item 24.1

**Proposition 24.1.** The three estimates use common spectral data. The identification of the real part of the regular remainder with that remainder on these tests uses the inversion argument in the input notes.

- [`harmonic_trace_application`](../HilbertHarmonicTraceApplication.lean#L306) · [type and premises](../verification/Premises-22.txt#L5692)

[Statement](../../nonvanishing/docs/Claims.md#item-24-1) · [Application](TraceInputs.md)

<a name="item-27-1"></a>

## Item 27.1

**Proposition 27.1.** The geometric estimate applies for 1 ≤ R ≤ K^(2/3). Taking the real part costs at most the complex absolute value and requires no reality assertion for arbitrary tests.

- [`harmonic_quarter_fixed`](../HilbertHarmonicQuarterApplication.lean#L67) · [type and premises](../verification/Premises-22.txt#L4850)
- [`harmonic_quarter_application`](../HilbertHarmonicQuarterApplication.lean#L111) · [type and premises](../verification/Premises-22.txt#L4907)

[Statement](../../nonvanishing/docs/Claims.md#item-27-1) · [Application](TraceInputs.md)

<a name="item-29-1"></a>

## Item 29.1

**Lemma 29.1.** Use the selected vector in each admitted summand for each permitted S. The ordinary smooth Whittaker norm formula and the identification of the tensor on which it is applied are external inputs.

- [`harmonic_selected_vector`](../HilbertHarmonicSelectedShells.lean#L85) · [type and premises](../verification/Premises-22.txt#L6435)
- [`harmonic_vector_source`](../HilbertHarmonicSelectedJoin.lean#L76) · [type and premises](../verification/Premises-23.txt#L639)
- [`harmonic_selected_weight`](../HilbertHarmonicSelectedJoin.lean#L102) · [type and premises](../verification/Premises-23.txt#L713)

[Statement](../../nonvanishing/docs/Claims.md#item-29-1) · [Application](PairedApplications.md)

<a name="item-29-2"></a>

## Item 29.2

**Lemma 29.2.** The supremum over subsets is inside the weight limsup. Take the product-height limsup before the cutoff tends to infinity. This comparison applies to both signs.

- [`harmonic_paired_weights`](../HilbertHarmonicPairedWeights.lean#L145) · [type and premises](../verification/Premises-23.txt#L1450)

[Statement](../../nonvanishing/docs/Claims.md#item-29-2) · [Application](PairedApplications.md)

<a name="item-30-1"></a>

## Item 30.1

**Corollary 30.1.** The general branch gives a quarter in each positive pattern and pointwise vanishing in every negative pattern. The whole-space eighth through all even weights uses nonempty residual support, equivalently N₀ > 1.

- [`harmonic_reverse_new`](../HilbertHarmonicReverseNew.lean#L50) · [type and premises](../verification/Premises-22.txt#L4545)
- [`harmonic_reverse_axis`](../HilbertHarmonicReverseAxis.lean#L84) · [type and premises](../verification/Premises-23.txt#L2638)
- [`harmonic_whole_new`](../HilbertHarmonicWholeNew.lean#L50) · [type and premises](../verification/Premises-23.txt#L2355)
- [`harmonic_whole_pattern_iff`](../HilbertHarmonicWholeNew.lean#L30) · [type and premises](../verification/Premises-23.txt#L2351)

[Statement](../../nonvanishing/docs/Claims.md#item-30-1) · [Application](RationalApplications.md)

## Inputs shared by several results

* [Local theory](LocalInputs.md), [trace realization](TraceInputs.md) and [packet data](PacketInputs.md) fix the measures, local labels, actions and twists.
* [Norm conventions](NormInputs.md) and [analytic inputs](AnalyticInputs.md) specify the standard functions, Rankin and adjoint data, conductors and density estimate. [The common application](PairedApplications.md) fixes the vectors and order of limits.
* [Rational data](RationalInputs.md) and [the continuous norm argument](ContinuousNorm.md) explain the squarefree specialization. The latter uses the limit and partial-axis theorems below. The smoothing argument is outside Lean. The [compatibility test](RationalCheck.md) checks both uses of the reverse lift.

- [`harmonic_axis_integral_limit`](../HilbertHarmonicAxisLimit.lean#L79) · [type and premises](../verification/Premises-23.txt#L2334)
- [`harmonic_partial_single`](../HilbertHarmonicPartialAxis.lean#L175) · [type and premises](../verification/Premises-23.txt#L2574)
