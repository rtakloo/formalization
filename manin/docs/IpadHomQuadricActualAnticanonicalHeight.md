# The anticanonical max height on the split quadric

[Issue #89](https://github.com/rtakloo/formalization/issues/89) ·
[Lean module](../Manin/HomQuadricActualAnticanonicalHeight.lean) ·
[Source, v1, pp. 17–19](https://arxiv.org/pdf/2612.37749v1#page=17)

For $X=\mathbf P^1_k\times_k\mathbf P^1_k$ with diagonal $\Delta$,
`homQahIso k` is an isomorphism of module sheaves on $X$

$$
  \omega_{X/k}^{-1} \simeq
  \mathcal{H}om_{\mathcal O_X}(\mathcal I_\Delta^2,\mathcal O_X).
$$

It carries `homQahSigma k` to the inclusion of $\mathcal I_\Delta^2$
into $\mathcal O_X$. Over a number field, `hom_qah_number_field`
proves continuity, invariance under rational rescaling and the value
$\exp(2u)$ on the restricted adelic open orbit. This is the specialization
of (1.7) with $\kappa_\Delta=2$ and the **induced square of the diagonal
max metric**. Independent changes of metric would require additional
factors.

## Which sheaves and which section?

The independent constructions in [#86](IpadHomQuadricIntrinsicCanonical.md)
and [#87](IpadHomQuadricDiagonalIdeal.md) give the inputs for the recognition
theorem in [#78](IpadHomQuadricIntrinsicHeight.md).

| Sheaf | Frame and proof of the transitions |
|---|---|
| Dual of the relative Kähler determinant | `homQicAntiFrame k`, `hom_qic_anti_matches k` |
| Dual of the square of the scheme diagonal ideal | `homQdiFrame k 2`, `hom_qdi_matches k 2` |

For a chart $i=(c,d)$, use rows $p,q$ with $p_c q_d\ne0$.
Set $x=p_{1-c}/p_c$, $y=q_{1-d}/q_d$,
$f_i=(p_0q_1-p_1q_0)/(p_cq_d)$ and $\epsilon_i=(-1)^{c+d}$.
On every affine subopen, the coordinate of $\lambda$ on the left
is its value on $dx\wedge dy$ (`hom_qah_wedge`). On the right
it is the value on the generator $f_i^2$ of the ideal square.
`hom_qah_local` multiplies the first coordinate by $\epsilon_i$
on **every** chart subopen. `hom_qah_res` proves restriction compatibility
on arbitrary opens. `hom_qah_section` and `hom_qah_sigma` identify the
global image and the local coefficient $\epsilon_i f_i^2$. Squaring
the inclusion is justified by the product and tensor results of #87.

The fibers represent semilinear evaluation on germs by `hom_qic_universal`
and `hom_qdi_universal`. `hom_qah_fiber` proves that the signed map of #78
is the map induced by this sheaf isomorphism. `hom_qah_at` identifies
the image of the distinguished section. Scalar extension has two parts.

* On replacing $k$ by $K$, the chart-ring map `homQdiScalar` of #87
  comes from $K\otimes_k A_i(k)\simeq A_i(K)$. It preserves the coordinates,
  determinant equation and overlap denominators. `hom_qah_base_iso` and
  `hom_qah_base_sigma` prove commutation for the two actual sheaves in
  these chart frames. The differential calculation for a compatible
  square of algebras is `hom_qic_extend` of #86.
* At a point with residue values in $K$, `hom_qah_tensor` proves
  commutation on **every** tensor for any $K\to L$. Apply it with
  `homQgcDiv k 2`. `hom_qah_extend` carries $c\otimes\sigma(x)$ to
  $c\,\sigma(x_L)$. The fields and chart test rings occupy one Lean
  universe.

## The right action

Let $R$ be any commutative parameter ring and $A$ a test algebra over
$R$ and $k$. Start with a chart map $A_i(k)\to A$ and normalized
rows. Multiply both rows on the right by $g\in\mathrm{SL}_2(R)$.
On the part mapping to chart $j$, write $a,b$ for the selected new
entries, both units. Normalize by dividing the two rows by $a,b$.

1. `hom_qah_unimodular` and `hom_qah_action_cover` prove that the
   four principal opens suffice. If a proper ideal contained both
   entries of a transformed row, multiplying by $g^{-1}$ would put
   $1$ in the ideal.
2. `hom_qah_slope` and `hom_qah_action` differentiate relative to $R$.
   The entries of the matrix are thus constants. On the same target
   chart map as in #87 the two equations are
   $dx'\wedge dy'=J\,dx\wedge dy$ and $f_j'^2=B^2 f_i^2$, where
   $B=(ab)^{-1}$ and $J=\epsilon_i\epsilon_j B^2$. The forward dual
   multipliers are $J$ and $B^2$. The square
   $\epsilon_j(Jz)=B^2(\epsilon_i z)$ is proved for every coefficient
   in $A$. Neither the wedge nor the equation needs cancellation on a
   test algebra.
3. `hom_qah_comp` and `hom_qah_cocycle` prove composition for normalized
   rows and signed units. `hom_qah_identity`, `hom_qah_overlap` and `hom_qah_transition`
   recover the identity and the actual two transition laws on common
   subopens. `hom_qah_natural` and `hom_qah_signed_map` prove compatibility
   with ring maps.
4. On field-valued points #78 defines its Cartier action by conjugating
   the Jacobian action. `hom_qah_move` uses #86's algebraic differential
   calculation and `hom_qah_cartier` compares the conjugated map with the
   squared denominator multiplier on **all** vectors. In particular the
   comparison holds on a diagonal fiber where the evaluated inclusion
   vanishes. `hom_qah_equivariant` and `hom_qah_invariant` give equivariance
   and invariance of the section. The norm can change under translation.

These results use the action on affine chart tests and on point fibers.
A bundled action morphism on the product with a group scheme, an
isomorphism of its two global sheaf pullbacks, and a general sheaf
base-change API remain outside this construction.

## Metric and adelic height

Write $\alpha$ for the normalized place value, $P=\max_r\alpha(p_r)$
and $Q=\max_r\alpha(q_r)$. In the dual wedge frame the norm of a
vector with coordinate $z$ is

$$
  \alpha(z)\left(\frac{\alpha(p_cq_d)}{PQ}\right)^2.
$$

`hom_qah_metric`, `hom_qah_norm` and `hom_qah_isometry` give this formula,
definiteness, homogeneity and the comparison with the square metric.
The archimedean convention uses the norm to the power of the local
multiplicity, hence the squared complex modulus. For each completion,
the topology on the total space is the quotient topology from all
admissible row pairs with a fiber coordinate. `hom_qah_cover` gives
surjectivity and `hom_qah_every_place` proves continuity on this space,
including zero vectors and diagonal fibers.

The common finite-type model is `homQimX (homQipS k)` over $\mathcal O_k$,
with its Jacobian and squared divisor laws from #78. `hom_qah_pull`
computes the generic coefficient on every subordinate subopen.
`hom_qah_chart`, `hom_qah_pull_res` and `hom_qah_pull_iso` prove
independence, restriction and compatibility of the integral comparison.
The model generator has coefficient one. At **every** finite place and
every point, `hom_qah_finite` gives an integral presentation and proves
that in any such presentation this generator spans precisely the unit
ball over the valuation ring. Integral presentations include ties of
the maxima. The finite set where a particular scaled section value
fails to be a unit can still depend on the point and scalar.

Over each field, `hom_qpg_points` identifies trace-one projection matrices
with ordered distinct lines. Theorems `hom_qip_exists` and `hom_qip_scale`
give row presentations of actual scheme points and uniqueness up to
separate nonzero scalings. The diagonal equation cuts out coincident lines.
For an open-orbit projection matrix $M$, `hom_qsm_rows` supplies a
presentation in charts attaining the two maxima. In any admissible chart,
`hom_qah_diagonal` gives
$\|s_\Delta\|=(\max_{r,s}\alpha(M_{rs}))^{-1}$. Thus #78's
`homOhcQuadricBoundary` uses the degree-one diagonal section of #87.
`hom_qah_any` and `hom_qah_factor` identify the norm of $c\sigma$ for
any admissible presentation as $\alpha(c)\|s_\Delta\|^2$.
The arithmetic statements concern `HomOhcAdelicQuadric`, the families
of trace-one, determinant-zero matrices integral at almost all places.
For $c\in k^\times$, `hom_qah_product` gives almost-everywhere unit
values, finite logarithmic support, negative log sum $2u$ and a
`HasProd` with limit $\exp(2u)$. The product formula in #78 removes
$c$. On a stage integral off a fixed finite set, only that set and the
finite exceptional set for the ultrametric inequality enter $u$.
`hom_qah_continuous_height` proves continuity for the resulting
restricted product topology by reduction to a finite sum on each stage.

This addresses the max-metric application of (1.7) on the given
open-orbit presentations. It does not construct a quotient-scheme
isomorphism, prove all of Proposition 1.1, or compute a measure or
Peyre constant.

## Inputs and verification

| Input | Revision |
|---|---|
| Bootstrap | `eca77ac814b8266a9284d2ebc764dfd171db724c` |
| #78 | `55e822dd07b7333cee093d01e1e6baf2bf58a5db` |
| #86 and starting iPad tip | `df251497e68f3e7098e826310b0fb4b059091123` |
| #87 | `df046e530d74bdda4c38795dac163883d2f4360d` |
| Lean | `4.19.0` |
| Mathlib | `c44e0c8ee63ca166450922a373c7409c5d26b00b` |

Direct Lean checking passed for the module and all 73 named declarations.
The targeted kernel audit found 99 distinct safe declarations with
axioms `propext`, `Quot.sound` and `Classical.choice`. It excluded 54
generated code helpers and found no source-authored unsafe declarations.
See #89 for independent review and publication. Bootstrap owns shared
imports and registration. No full project build was run.
