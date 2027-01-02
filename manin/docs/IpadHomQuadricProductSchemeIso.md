# The glued four-chart scheme and the product of projective lines

[Issue 69](https://github.com/rtakloo/formalization/issues/69) asks for a comparison over a field $k$.
Write $Z=\operatorname{Proj} k[P_0,P_1]$ with the structure map from #68,
$X=Z\times_{\operatorname{Spec} k}Z$, and $Y$ for the gluing in #64.
In [HomQuadricProductSchemeIso.lean](../Manin/HomQuadricProductSchemeIso.lean),
`homQpsIso k` constructs $Y\simeq X$. The equality `hom_qps_over` proves
compatibility with the structure maps. The theorem `hom_qps_glued_diagonal`
identifies the pullback square and the kernel in every chart. The only parameters
of these results are the field and, where applicable, the chart index.

## From the four polynomial charts to the product

For $i=(c,d)$ put $A_i=$ `homQpgChart k i`.
`homQpsChartIso` presents $\operatorname{Spec} A_i$ as the pullback of the
two standard affine lines over the field, using #68's actual structure maps.
`homQpsChart` includes it into $X$. Its two projections are evaluation at
$u_i$ and $v_i$ followed by the corresponding projective chart immersions
(`hom_qps_fst`, `hom_qps_snd`). In particular the labels $c,d$ select the
denominators $P_c,Q_d$.

There are two separate requirements for gluing.

1. The maps agree on the prescribed intersections. In a common ring, two
   polynomial maps agreeing on constants factor through the projective
   overlap if their coordinate values agree for equal indices or multiply
   to one for distinct indices. `hom_qps_lift` uses localization and
   uniqueness of the inverse. Applying this to both factors of #64's
   transition formula proves `hom_qps_pair`. Restricting further gives
   `hom_qps_triple`, including repeated indices.
2. The proposed overlaps capture the intersections in $X$. The four maps
   are open immersions. Their ranges are the intersections of the two
   inverse images of the one-factor opens, hence cover $X$. Inside a chart,
   changing one factor requires exactly its coordinate to be invertible.
   By `hom_qps_one_range` and `hom_qps_pair_range`, this gives the principal
   open of #64's product denominator. In particular `hom_qps_intersection`
   gives the inclusion needed to lift through the prescribed open immersion.

`hom_qps_glue` constructs the forward map by descent from the gluing diagram.
It lifts each intersection through the prescribed overlap and glues the
inverse on the target cover. Both identities are checked by restriction.
The independently defined `homQpsBase` descends the maps out of $k$ on
the four rings. This makes the assertion over $k$ substantive.
`hom_qps_iso_chart` identifies every chart composite, and
`hom_qps_pair_pullback` and `hom_qps_triple_pullback` give scheme pullbacks
in $X$ with the restriction arrows of #64.

## Pulling back the diagonal

On the diagonal the two projective points coincide. Its preimage in chart
$i$ is the one-factor intersection $D_+(P_cP_d)$. Formally,
`hom_qps_diagonal_square` transports Mathlib's pullback of the relative
diagonal through the two universal properties. The resulting affine
map is induced by `homQpsDiag`, whose composites with both coordinate maps
are the two restrictions in #68. The square in `hom_qps_glued_diagonal`
uses the actual diagonal and the composite through $Y\simeq X$.

With $u=u_i$ and $v=v_i$, the signs from #64 give the following equations.

| $(c,d)$ | $f_i$ | Condition on the diagonal |
| --- | --- | --- |
| $(0,0)$ | $v-u$ | $u=v$ |
| $(0,1)$ | $1-uv$ | $uv=1$ |
| $(1,0)$ | $uv-1$ | $uv=1$ |
| $(1,1)$ | $u-v$ | $u=v$ |

The proof works in arbitrary commutative target rings. The determinant
vanishes under the restriction map. In the other direction any map killing
the determinant factors through that restriction by `hom_qps_diag_factor`.
Applying this to #64's Laurent restriction, with its computed kernel, gives
the reverse inclusion. Thus `hom_qps_diag_kernel` gives precisely $(f_i)$.
Surjectivity uses the other coordinate as inverse denominator on the mixed
charts. `hom_qps_diag_closed` and `homQpsDiagQuotient` give the closed
immersion and the ring isomorphism from $A_i/(f_i)$ to the overlap ring.
The formula on quotient classes is `hom_qps_diag_quotient_mk`.

## Handoff and sources

Both [#66](https://github.com/rtakloo/formalization/issues/66) and
[#67](https://github.com/rtakloo/formalization/issues/67) have their requested
scheme and diagonal prerequisites once this result is published and reviewed.
Identifying the canonical and Cartier bundles, descending invertible modules,
and comparing with the global Picard group are separate questions. This
calculation does not establish the general manuscript proposition.

* #64 [scheme gluing](../Manin/HomQuadricSchemeCharts.lean) at
  `473d328794b79d4f65df719b0ae3bc45eb983f02` and #68 [Proj charts](../Manin/HomQuadricProjCharts.lean)
  at `30e46c3fc5d24bc23bc97056662d429516964804` supply the input proofs.
* #63 [cover identity](../Manin/HomQuadricCanonicalCover.lean) at
  `78ba8a720d57635e5791e81f9d256ba0a7e2c879` is context for the next task.
  Bootstrap was pinned at `22e23cc04fb4d2f9e16ce7ca0975c5940d87de94`.
* Lean 4.19.0 (`6caaee842e94`), Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
  Key APIs are [pullback ranges](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/AlgebraicGeometry/PullbackCarrier.lean#L309-L363),
  [scheme gluing](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/AlgebraicGeometry/Gluing.lean#L171-L189)
  and the [relative diagonal square](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/CategoryTheory/Limits/Shapes/Diagonal.lean#L290-L300).
* Direct Lean, declaration, axiom and source checks are recorded on #69.
  The project import check lists this and 16 previous modules outside the
  shared library import closure. Integration belongs to bootstrap. No full build was run.
