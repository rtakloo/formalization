# The max metric on the affine anticanonical fibers

[Issue #73](https://github.com/rtakloo/formalization/issues/73) ·
[Lean module](../Manin/HomQuadricSchemeMetric.lean) ·
[Affine sheaf isomorphisms](IpadHomQuadricCanonicalSheaf.md) ·
[Coordinate metric](IpadHomQuadricCanonicalMetric.md)

For the split quadric $X=\mathbf P^1_k\times_k\mathbf P^1_k$, let $D$
be the relative diagonal. The comparison factor on every affine tensor
fiber is **one**. For the section $\sigma$ corresponding to $s_D^2$,
its induced max norm gives logarithmic adelic height $2u$ on the open
orbit. This proves the metric comparison for the affine isomorphisms of
#66. Identifying the intrinsic global bundles with this family and
descending the isomorphisms are still open.

## What is evaluated

For a chart $i=(c,d)$ in [#69](../Manin/HomQuadricProductSchemeIso.lean),
let $A_i$ be its ring, $I_i$ the kernel of the diagonal pullback map,
and $W_i=\bigwedge^2_{A_i}\Omega^1_{A_i/k}$. The source and target on
this affine are the associated sheaves of
$W_i^\vee$ and $(I_i^2)^\vee$. Write $w_i=du_i\wedge dv_i$ for the
ordered regular wedge, $f_i$ for the regular equation of the diagonal,
and $\epsilon_i=(-1)^{c+d}$. The signed map $E_i$ of #66 satisfies

$$
   (E_i\lambda)(f_i^2)=\epsilon_i\,\lambda(w_i).
$$

* `homQsmSigma` is $E_i^{-1}$ applied to the inclusion $I_i^2\hookrightarrow A_i$.
  `hom_qsm_sheaf` proves that the **actual affine sheaf map**
  takes its regular section to that inclusion on every open subset.
  `hom_qsm_regular` gives its coefficient $\epsilon_i f_i^2$.
* For any field extension $K/k$, rows $p,q$ with $p_cq_d\ne0$
  define a $k$-algebra map $r_i:A_i\to K$. In the common universe
  of Lean's schemes, `hom_qsm_point`, `hom_qsm_point_scale`, and
  `hom_qsm_base` show that $\operatorname{Spec}K\to X$ lies over
  the given base map and is independent of the admissible chart and
  the two choices of row representatives.
* `hom_qsm_isometry` compares **all vectors** under
  $1\otimes E_i:K\otimes_{A_i}W_i^\vee\to K\otimes_{A_i}(I_i^2)^\vee$,
  using the algebra structure $r_i$. A vector with coordinate $z$
  in the dual wedge frame acquires coordinate $\epsilon_i^{-1}z$
  in the dual ideal frame. The sign has absolute value one.
  The proof applies to points on $D$ as well. At these points
  $\sigma$ vanishes, so its multiples alone do not span the fiber.

## Chart compatibility and local height

Use a nonnegative multiplicative absolute value $\alpha$ as in
[the place data](IpadHomQuadricCanonicalMetric.md). Set
$P=\max_a\alpha(p_a)$, $Q=\max_b\alpha(q_b)$,
$\Delta=p_0q_1-p_1q_0$, $m_i=\alpha(p_c q_d)/(PQ)$.
Each dual norm in the isometry is $\alpha(z)m_i^2$ in its own frame.

On the intersection with $j=(c',d')$, `hom_qsm_unit`
and `hom_qsm_jac` evaluate the actual regular transition units of #66 as

$$
   t_{ij}=\frac{p_{c'}q_{d'}}{p_cq_d}, \qquad
   J_{ij}=\epsilon_j\epsilon_i^{-1} t_{ij}^{-2}.
$$

`hom_qsm_glue` proves norm equality for any two local
functionals satisfying the regular overlap relation, also after
multiplication by a common local scalar. For $\sigma$ the relation
is verified in the overlap ring by `hom_qsm_regular_change`.
Only the coordinates selected by the two charts must be nonzero.
The resulting formula from `hom_qsm_local` is

$$
  \|z\sigma\|=\alpha(z)\left(\frac{\alpha(\Delta)}{PQ}\right)^2.
$$

For $\Delta\ne0$, the associated matrix $M$ projects onto the first
line along the second. `hom_qsm_matrix` gives exactly
$\alpha(z)/(\max_{a,b}\alpha(M_{ab}))^2$, independent of the row
representatives. For $z\ne0$, the inverse of this norm is the local
multiplicative height of the chosen section.

## Group action on the open orbit

Under the simultaneous right action of $g\in\mathrm{SL}_2(K)$,
use chart $i$ at $(p,q)$ and $j$ at $(pg,qg)$. Put

$$
  B=\frac{p_c q_d}{(pg)_{c'}(qg)_{d'}},\qquad
  J_g=\epsilon_i\epsilon_j B^2.
$$

Over a nontrivially normed field, `hom_qsm_derivative` computes
the derivative of each fractional linear map at the given point.
The first slope is $(-1)^{c+c'}(p_c/(pg)_{c'})^2$, and the product
of the two slopes is $J_g$. The forward action on a dual wedge
therefore sends the coefficient $z$ to $J_gz$. The signed
identification intertwines this with multiplication by $B^2$
by `hom_qsm_equivariant`. The latter is the action on the
nonzero vectors of the quotient model of $\mathcal O(2,2)$
from #48 by `hom_qsm_twist`. The identity and composition laws
are `hom_qsm_identity` and `hom_qsm_comp`. For composition,
the intermediate chart must be admissible at the intermediate pair.

The determinant of the two rows is invariant. The regular section
and every constant multiple transform equivariantly by
`hom_qsm_invariant`. The norm after translation is the matrix
formula at $M\cdot g$ by `hom_qsm_translated`.
There is no assertion that an arbitrary $g$ preserves the max norm.

## Adelic comparison

For every number field $k$, adelic point $y$ of the open orbit
in `HomOhcAdelicQuadric` and $a\in k^\times$, choose at each place
a chart attaining both row maxima. `hom_qsm_rows` constructs
such a presentation for every projection matrix. Its frame has
weight one. The norm `homQsmPlace` uses the tensor fiber over
the corresponding completion through the field embedding of #42.

`hom_qsm_finite_place` shows that, outside a finite set depending
on $y,a$, **every** such presentation has integral normalized row
coordinates and a nonzero coefficient of $a\sigma$ whose value and
inverse both belong to $\mathcal O_v$. This uses the actual valuation
subring. The exceptional set is independent of the maximizing charts.

`hom_qsm_finite`, `hom_qsm_height`, and `hom_qsm_product` give
finite logarithmic support and the two equalities

$$
   -\sum_v\log\|a\sigma(y_v)\|_v=2u(y), \qquad
   \prod_v\|a\sigma(y_v)\|_v^{-1}=\exp(2u(y)).
$$

The product is a Lean `HasProd` over all places. The normalized
absolute values include the square at complex places.
`hom_qsm_number_field` specializes the product formula under
rational rescaling. These are the height conventions of
[the manuscript](https://arxiv.org/pdf/2612.37749v1), pp. 18–20
and p. 65, for the induced max metric.

## Remaining global comparison

For an intrinsic statement on $X$, the affine restriction and descent
steps of [#66](IpadHomQuadricCanonicalSheaf.md) are required. More
precisely, for every extension $K/k$ and point $x:\operatorname{Spec}K\to X$
in each admissible chart one needs fiber identifications natural in
restriction, carrying the intrinsic bundle map and section to
$1\otimes E_i$ and $1\otimes\sigma_i$. For the group comparison these
identifications must intertwine the global linearization with the
computed derivative and the action on the dual of the squared ideal, for every
$g$ and every admissible source and target chart. The pointwise
calculation supplies the multipliers.

For an integral-model interpretation, one also needs a common model
away from finitely many places whose lattices in every integral
chart fiber are generated by the indicated dual frames. The
almost-all-place result for each $y,a$ does not construct that
model. No result is claimed for unrelated metrics, self-dual Haar
normalizations, Tamagawa factors, general Proposition 1.1 or counting.

## Pins and checks

The iPad dependencies are #66 `418097c6c8e2c87b796f4c67e14ddba1f7111eea`,
#65 `286feb6e37c59ce582fa83fd4608871e875296bd`, and #69
`9811450438295f4f081044d065f5026ed8029ab7`. Bootstrap was pinned at
`62a92d4ee64b3138d4e0c901fe6e9c26837730b8`. The toolchain uses Lean
4.19.0 and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
