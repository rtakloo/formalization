# The relative canonical line on the split quadric

[Issue #86](https://github.com/rtakloo/formalization/issues/86) ·
[Lean declarations](../Manin/HomQuadricIntrinsicCanonical.lean)

For every field $k$, let $X=\mathbf P^1_k\times_k\mathbf P^1_k$ be
`homQpsX k` of [#69](IpadHomQuadricProductSchemeIso.md).
**The two isomorphisms `homQicOmegaIso` and `homQicAntiIso` compare
the determinant of relative differentials and its dual with the two
glued sheaves of [#76](IpadHomQuadricGlobalCanonical.md).** They are
isomorphisms of modules on the scheme. In particular,
`homQicAntiFrame k` and `hom_qic_anti_matches k` supply the frame and transition proof
for the anticanonical comparison in item 1 of [#78](IpadHomQuadricIntrinsicHeight.md) without a
coordinate hypothesis.

## Definition on an affine basis

Use the affine opens $V$ contained in at least one product chart.
They form a basis since the charts cover and affine opens form a basis
(`hom_qgc_cover` and `hom_qic_cover`). Write $A=\Gamma(X,V)$, with
$k$-algebra structure induced by $V\to X\to\operatorname{Spec} k$.
The three definitions on this basis are

| Sheaf | Value on a basis open | Compatibility under restriction $A\to B$ |
|---|---|---|
| `homQicOmegaOne` | $\Omega^1_{A/k}$ | Map of Kähler modules, $da\mapsto d\bar a$ |
| `homQicOmega` | $\bigwedge_A^2\Omega^1_{A/k}$ | Exterior square of that map |
| `homQicAnti` | $\operatorname{Hom}_A(\bigwedge_A^2\Omega^1_{A/k},A)$ | Evaluation on every restricted two-form gives the restricted scalar |

The first sheaf has rank **two**. The other two have rank one.
On an arbitrary open $W$ take families over all basis opens in $W$
satisfying these relations (`HomQicCompat`). Restriction forgets
components. This is a direct construction of the sheaves from the
affine definitions. It does not require a pre-existing differential
sheaf API, a functorial exterior power for general sheaves, or freeness
of $\Omega^1_{\Gamma(W)/k}$ for nonaffine $W$.

Here is why the construction recovers the affine modules and satisfies
descent.

1. For an affine $V$ in chart $i$, the map from the polynomial chart
   to $A$ induces an open immersion on spectra (`hom_qic_open`).
   For a square-zero thickening, the lifted map of spectra still lands
   in the same open since the thickening is surjective on points.
   The lift is unique by the monomorphism property. This proves formal
   étaleness in `hom_qic_etale`. The Kähler base-change equivalence
   then gives the ordered basis $du_i,dv_i$ on **every** such $V$
   (`hom_qic_basis`).
2. In those bases all three relations are coordinatewise restriction.
   For the determinant use `hom_qic_frame_res`. For its dual,
   `hom_qic_dual_iff` proves that the test on all elements is equivalent
   to the test on the generator. The compatibility predicate itself
   uses only the module and restriction relation.
3. On each subopen of a chart, glue the scalar coordinates on the
   affine basis using the structure sheaf. This gives the linear
   equivalence `homQicLocal` and its naturality `hom_qic_nat`.
   On a basis open `hom_qic_affine` proves that the resulting
   identification with the original module is evaluation at that open.
   To glue for an arbitrary cover, first glue after restricting to each
   basis open. Uniqueness on smaller basis opens makes these answers
   compatible (`hom_qic_on_chart`, `hom_qic_descent`). This yields actual
   sheaves of modules on $X$.

`homQicD` takes differentials on arbitrary opens by applying the affine
universal derivations to restricted functions. The four `hom_qic_d_*`
lemmas prove naturality, additivity, vanishing on constants and Leibniz.
For comparison with a separately defined sheaf of universal derivations,
one would need a natural identification on each affine open with its
Kähler module, carrying the sheaf derivation to the ring derivation.
The pinned library provides the ring construction. This file works
directly with its extension from the basis.

## Signs and comparison

Write $(x_{i,1},x_{i,2})=(u_i,v_i)$ and $w_i=du_i\wedge dv_i$. In a changed coordinate the derivative
of inversion is $-x^{-2}$, and an unchanged coordinate contributes
one. The two factors multiply in the fixed order of the two rows.
On each common affine subopen, `hom_qic_jac` pulls the regular
two-form identity back along the actual overlap map of #69 and proves

$$
 w_j=J_{ij}w_i,\qquad
 J_{ij}=(-1)^{[i_1\ne j_1]+[i_2\ne j_2]}
 \prod_{a\, :\, i_a\ne j_a} x_{i,a}^{-2}.
$$

Thus determinant **coefficients** transform by $J_{ji}$ and the value
of a dual functional on $w_j$ transforms by $J_{ij}$.
`hom_qic_matches` tests equality on affine subopens to obtain exactly
these identities on arbitrary common opens. The law of #76 already
proves $J_{j\ell}J_{ij}=J_{i\ell}$ and compatibility with restriction.
The two `HomQidMatches` results therefore give the global comparisons
by the descent theorem of #78. Theorem `hom_qid_local` recovers the
specified coordinates from each isomorphism on every chart subopen.

## Scalar extension and the right action

* For an affine pushout $B=K\otimes_k A$, `hom_qic_tensor` identifies
  $1\otimes dx$ under Mathlib's Kähler base-change equivalence.
  `hom_qic_extend` sends $t\,dx\wedge dy$ to
  $\bar t\,d\bar x\wedge d\bar y$ even for a general compatible square.
* For a $K$-point over $k$, `hom_qic_universal` proves that the fiber
  in #78 corepresents evaluation-linear maps on germs of this dual.
  `hom_qic_extension` gives compatibility of the section map with
  **every** extension $K\to L$ used there. In particular no assumption
  of algebraic closure or completeness enters the comparison.
  `hom_qic_baseChange` gives the pure-tensor formula for the linear
  isomorphism on those fibers.
* For a matrix in $\mathrm{SL}_2(K)$, work in any commutative
  $K$-algebra where the target denominators are invertible.
  `hom_qic_mobius` differentiates the transformed coordinate using
  the universal derivation. The signed minor is the product of
  the source and target signs. `hom_qic_wedge_action` multiplies the
  two slopes and `hom_qic_multiplier` evaluates the result at a point.
  This is precisely `homQsmJac`, the forward dual multiplier in
  `hom_qih_act` of #78, as expressed by `hom_qic_act`.

The action result is an algebraic chart calculation and a comparison
on point fibers. A comparison of linearizations over a separately
constructed scheme action $X\times\mathrm{SL}_2\to X$ would still
require that action and identification of its chart pullbacks.
The field-extension results concern affine base change and the
point fibers of #78. No general functorial pullback theorem for
arbitrary ringed spaces is asserted. The diagonal and the metric are
separate assignments.

## Checked inputs

| Source | Revision |
|---|---|
| Bootstrap | `eca77ac814b8266a9284d2ebc764dfd171db724c` |
| iPad at claim | `be03b6621c9d96882295b3608b344357ccd4d605` |
| #69 | `9811450438295f4f081044d065f5026ed8029ab7` |
| #76 | `750485ac5d88d2f45a8b47114d3aafcaf6977c5d` |
| #78 | `55e822dd07b7333cee093d01e1e6baf2bf58a5db` |
| #84 | `c90eafba2361a48fe28e374b965d4b8aebde971b` |
| Lean | `4.19.0` |
| Mathlib | `c44e0c8ee63ca166450922a373c7409c5d26b00b` |

The issue records the exact checks and review. Bootstrap owns the
shared imports and register.
