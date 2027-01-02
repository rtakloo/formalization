# The split quadric height and its common integral model

[Issue 78](https://github.com/rtakloo/formalization/issues/78) ·
[Lean module](../Manin/HomQuadricIntrinsicHeight.lean) ·
[Global comparison](IpadHomQuadricGlobalCanonical.md) ·
[Affine metric](IpadHomQuadricSchemeMetric.md)

**Proved for the two glued lines of #76.** The signed comparison is an
isometry on every fiber. The max metric comes from one finite-type
model at every finite place. On the open adelic orbit the logarithmic
height of the distinguished section is $2u$, unchanged by rational
rescaling.

**Conditional for an independently constructed anticanonical sheaf.**
The last part of the module proves descent and height transport from
explicit local data. The comparison with relative differentials and
the diagonal kernel remains open, as specified below.

## Fibers over the actual product

Let $X$ be #69's product of two projective lines over $k$. For every
extension $K/k$ in the same universe and every $k$-point with values
in $K$, `hom_qip_exists` presents the morphism
$x:\operatorname{Spec} K\to X$ by rows $p,q$ in some chart $i=(c,d)$
with $p_c q_d\ne0$. The lemmas `hom_qip_mem` and `hom_qip_scale`
recover chart membership and uniqueness up to separate row scalars.

For a transition law $T$, `HomQihFiber T x` consists of compatible
evaluation-linear functionals on sections of the reciprocal line on
neighborhoods of $x$. The ring map is given by the scheme morphism.
The following checks identify which fiber this construction computes.

* `hom_qih_pair` computes the pairing with a local section of the dual.
  By `hom_qih_universal`, a family of additive maps from sections of
  the original sheaf, compatible with restriction and scalar evaluation,
  factors uniquely through evaluation in this fiber by a $K$-linear map.
* `homQihCoord` identifies it with $K$ in any admissible chart.
  `homQihBaseChange` identifies its scalar extension to $L/K$ with
  the fiber at the composite point. The map on pure tensors is
  independent of the chart and respects sections and the signed map
  by the extension lemmas and `hom_qih_baseChange_independent`.
* Write $j=(c',d')$, $\epsilon_i=(-1)^{c+d}$,
  $t_{ij}=p_{c'}q_{d'}/(p_cq_d)$. On the Jacobian line the coefficient
  changes by $J_{ij}=\epsilon_i\epsilon_j t_{ij}^{-2}$
  (`hom_qih_jac`, `hom_qih_frame`). The map `homQihGlobal`
  multiplies by $\epsilon_i$ in chart $i$. It agrees with #76 on
  sections and with the scalar extension of #66's affine isomorphism
  on the **entire** fiber by `hom_qih_global_section` and `hom_qih_tensor`.

Write $\Delta=p_0q_1-p_1q_0$, $f_i=\Delta/(p_cq_d)$. The squared
local equations give a single global section `homQihDiagonal`.
Its inverse image `homQihSigma` has coefficient $\epsilon_i f_i^2$
by `hom_qih_at` and #73. This construction also works on the diagonal,
where its value is zero.

## Action and metric

For $g\in\mathrm{SL}_2(K)$ acting on the right on both rows,
put $B=p_cq_d/((pg)_{c'}(qg)_{d'})$ with $j$ admissible at the target.
`homQipRight` and `homQihMove` give the point and fiber maps. The
forward multiplier is $\epsilon_i\epsilon_j B^2$, the product of the
two slopes computed in #73 over a nontrivially normed field. The
formulas work algebraically over any field. `hom_qih_act_rows`,
`hom_qih_move_one` and `hom_qih_move_mul` prove independence and
the right action laws. The signed comparison intertwines this with
$B^2$ (`hom_qih_cartier_act`). The section is equivariant
(`hom_qih_invariant`). The norm may change under translation.

For a normalized place value $\alpha$, let $P=\max_a\alpha(p_a)$,
$Q=\max_b\alpha(q_b)$ and $m_i=\alpha(p_cq_d)/(PQ)$.
`homQihMetric` has chart formula $\alpha(z)m_i^2$ for coefficient
$z$. Independence and the comparison factor one follow from
`hom_qih_norm`, `hom_qih_metric` and `hom_qih_isometry`.
By `hom_qih_local_norm` and #73, on the open orbit with projection $M$,

$$
 \|a\sigma\|=\alpha(a)\left(\frac{\alpha(\Delta)}{PQ}\right)^2
 =\frac{\alpha(a)}{(\max_{r,s}\alpha(M_{rs}))^2}.
$$

`hom_qih_place_metric` relates this to the factor at each completion.
For $y$ in `HomOhcAdelicQuadric` over a number field $k$ and every
$a\in k^\times$, `hom_qih_product` and `hom_qih_number_field` give
finite logarithmic support, rescaling invariance and

$$
 -\sum_v\log\|a\sigma(y_v)\|_v=2u(y),\qquad
 \prod_v\|a\sigma(y_v)\|_v^{-1}=\exp(2u(y)).
$$

The second equality is a `HasProd`. The product formula uses the
squared modulus at a complex place. The height calculation excludes
the diagonal. See [v1, pp. 17–20](https://arxiv.org/pdf/2612.37749v1#page=17)
for the place normalization, adelic metric condition and (1.7), and
[p. 65](https://arxiv.org/pdf/2612.37749v1#page=65) for transport.

## One model for all points

Take $S=\mathcal O_k$, realized as the integral closure of $\mathbb Z$
in $k$ by `homQipS` and `hom_qip_fraction`. The two chart coordinates
generate `homQimChart S i` in the Laurent ring. Adding the next chart
localizes at the product of the coordinates inverted in the change
of chart. `hom_qim_localization` and `hom_qim_pullback` identify the
principal opens and triple intersections used by `homQimGlue`.
`hom_qim_finite_type` proves local finite type and quasi-compactness
over $S$. The generic fiber is $X$ by the global and chart pullback
squares `hom_qim_global_square` and `hom_qim_chart_square`.

The signed integral laws `homQimJacob` and `homQimDiv S 2` give module
sheaves and an isomorphism `homQimGlobal`. Coefficient pullback along
the actual scheme map commutes with restriction, change of chart and
the sign map. `hom_qih_base_div`, `hom_qih_base_jac` and
`hom_qih_base_generator` identify the generic transitions and frames.
These are explicit local section comparisons. They do not invoke a
general pullback theorem for module sheaves.

At **every finite place**, every local point, including a diagonal
point, admits an integral chart presentation. A presentation is integral
exactly when both selected coordinates attain their row maxima
(`hom_qih_integral`). The chart ring then maps into the valuation ring
by `hom_qih_model_point`. The lemmas `hom_qih_model_section` and
`hom_qih_base_lattice` identify the span of the pulled integral frame
with the unit ball. This holds for every integral presentation, including
ties. Thus `hom_qih_every_place` has empty exceptional set for the
model frames. The value of $a\sigma$ being a unit outside a finite
set in #73 is a different assertion whose exceptional set depends on
$y,a$.

## Exact remaining comparison

For module sheaves $M,N$ on $X$, `HomQidFrame` requires linear coordinates
on **all subopens** of each of the four charts commuting with restriction.
`HomQidMatches` requires the transition law above for $M$ and $t_{ij}^{-2}$
for $N$. The sheaf condition gives `homQidIso` from these local data.
`hom_qid_local` recovers the specified coordinates and `hom_qiu_universal`
shows that the same fiber represents evaluation for the original sheaf.

With just the $M$ data, `hom_qid_number_field` proves the height formula
for the transported section `homQidSigma`. With both sets of data,
`homQidSigned` and `hom_qid_signed` identify the sheaves and carry this
section to the transported square. No metric comparison is assumed.
To apply this to the independent intrinsic objects one still needs

1. restriction-compatible localization of the dual relative Kähler
   determinant with the indicated Jacobian transitions,
2. identification of the global diagonal ideal with the affine kernels
   of #69, compatible with squaring and duality, with the canonical
   inclusion having the specified coordinates $f_i^2$, and
3. agreement of any independent scheme linearization with the action
   on field-valued fibers constructed here.

There is no independent integral differential calculation or formal
topology and continuity comparison here. In local coordinates the max
formula is continuous by continuity of the absolute value, finite maxima
and division by nonzero denominators. Other metrics, measures, Tamagawa
factors and counting statements are outside this result.

## Inputs and verification

The starting iPad tip and #76 are `750485ac5d88d2f45a8b47114d3aafcaf6977c5d`.
I used #73 at `52ede03844cb00373af42678714503a2b72e75b8`, #65 at
`286feb6e37c59ce582fa83fd4608871e875296bd` and bootstrap at
`767b000ce8bc3418ea12bdcb85d3fd5a87032d2a`. The targeted checks use
Lean 4.19.0 and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
The issue records the exact commands, audit and review results.
