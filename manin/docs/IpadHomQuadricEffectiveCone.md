# Effective classes and the anticanonical threshold on the split quadric

[Issue #103](https://github.com/rtakloo/formalization/issues/103) ·
[Lean module](../Manin/HomQuadricEffectiveCone.lean) ·
[Manuscript v1](https://arxiv.org/pdf/2612.37749v1)

Let $X=\mathbf P^1_k\times_k\mathbf P^1_k$ over a field $k$ and let
$\Delta$ be its diagonal. In the intrinsic ruling basis the closed
effective cone and the nef cone both equal $\mathbf R_{\geq 0}^2$.
For $L=-K_X$ the threshold is $1$ and the face invariant is $2$.

## Sections of the actual line bundles

The scheme is `homQpsX k`. Its Picard group is the quotient of locally
free rank-one sheaves by isomorphism from [#84](IpadHomQuadricAffinePicard.md).
The operation on this quotient agrees with the sheaf tensor product.
The isomorphism `homQatDegree` supplies the integral basis. We use its
coordinates, cast to real numbers by `homQecReal`, for the real Picard
space. Effective integral class means that the corresponding line bundle
has a nonzero global section. This is the linear-system convention on
the integral scheme $X$ (`hom_qon_integral`).

* For each $n=(a,b)\in\mathbf Z^2$, `homQecGlue` lifts the monomial
  transition cocycle to units on the actual pairwise intersections.
  The sheaf `homQecTwist` has class of degree $n$ by `hom_qec_degree`.
  On $U_i$ with $i=(c,d)$ the two affine coordinates are
  $p_{1-c}/p_c$ and $q_{1-d}/q_d$. Write $x=p_1/p_0$ and $y=q_1/q_0$
  as rational functions. The theorem `hom_qec_overlap` tests equality on
  the entire overlap by equality in the Laurent ring. It uses injective
  maps on sections, so no assumption on the number of rational points
  is needed.
* For $a,b\ge 0$ the sections `homQecSection k a b j` are the corner
  monomials $p_{j_1}^a q_{j_2}^b$. On chart $i$ their coordinates are
  $x^{a(j_1-i_1)} y^{b(j_2-i_2)}$. These are regular chart elements,
  and their ratios on overlaps give the required transition law.
  The $j$th section has coordinate $1$ on $U_j$
  (`hom_qec_generator`). Taking $(a,b)=(1,0)$ gives $p_0,p_1$ and
  taking $(a,b)=(0,1)$ gives $q_0,q_1$.
* Conversely, a nonzero global section has a nonzero coordinate $f$
  on $U_{00}$ since the overlap law then determines every coordinate.
  With $g$ the coordinate on $U_{11}$, the law reads
  $f=x^a y^b g$. The exponents of $f$ are nonnegative and those of
  $g$ are nonpositive. A surviving exponent $m$ of $f$ therefore
  satisfies $0\le m_1\le a$ and $0\le m_2\le b$
  (`hom_qec_bounds`). The comparison on the intrinsic quotient yields
  an actual sheaf isomorphism to the twist of the same degree.
  Transport on global sections gives `hom_qec_sections` for **every**
  rank-one sheaf, and `hom_qec_effective` gives the class criterion.

## The closed cones

We use the affine-open definition of ampleness. At every point some
section of some positive power has an affine nonvanishing neighborhood
equal to its nonvanishing locus. The locus is the union of the
basic opens of the local coordinates, which test invertibility in
the local rings. In `HomQecAmple` the power is specified by equality
of intrinsic sheaf classes. The chosen representative admits frames
on all four charts by #84.

If $a,b>0$, the two positive powers in the local expression for
$p_{j_1}^a q_{j_2}^b$ invert precisely the changed coordinates.
The affine spectrum computation `hom_qec_denom` and the actual
intersection map of [#69](IpadHomQuadricProductSchemeIso.md) give
$X_{p_{j_1}^a q_{j_2}^b}=U_j$ in `hom_qec_open`. These opens cover $X$.
Conversely ampleness gives a nonzero section of a positive power,
so the original bidegree is nonnegative.

The two real cones are formalized as closed conical hulls of effective
and ample classes respectively. For nef we use the closure of the
ample cone convention in real Picard coordinates. The proof does not
formalize equivalence with a separate curve-intersection definition.
The hull intersects all closed convex cones containing zero and the
given classes. Both generating sets lie in the closed quadrant and
contain every strictly positive integral pair. Scaling $(n+1,1)$
and $(1,n+1)$ by $1/(n+1)$ gives the two limiting axes.
Theorems `hom_qec_eff` and `hom_qec_nef` then give both equalities.

## Canonical classes and the two face conventions

The kernel sheaf of the diagonal defines its ideal $I$. The universal
pairings of [#87](IpadHomQuadricDiagonalIdeal.md) identify the tensor
square of $I$ with $I^2$ and the class of each power with the inverse
class of its dual. By [#88](IpadHomQuadricOpenPicard.md) the dual of
$I$ has bidegree $(1,1)$. The sign change in `homQecOmegaIso` identifies
the relative Kähler determinant of [#86](IpadHomQuadricIntrinsicCanonical.md)
with $I^2$. On its dual we use `homQahIso` from
[#89](IpadHomQuadricActualAnticanonicalHeight.md), the comparison used
for the metric. Thus `hom_qec_canonical` and `hom_qec_degrees` give
$K_X=-2\Delta=(-2,-2)$ and $L=2\Delta=(2,2)$ as classes. Neither
a metric normalization nor a counting premise enters the computation.

* [§16, p. 77](https://arxiv.org/pdf/2612.37749v1#page=77) takes the
  infimum of real $r$ with $K_X+rL$ in the closed effective cone.
  The class of $L$ is interior and nef by `hom_qec_positive`.
  The admissible set is exactly $[1,\infty)$ by `hom_qec_threshold`.
  The adjoint class at the infimum is zero. Its annihilator intersects
  the dual cone in the **entire** dual quadrant. The span of this face
  has real dimension two (`hom_qec_face`, `hom_qec_b`).
* The compact slice is the segment $t_1,t_2\ge 0$ with
  $2t_1+2t_2=1$. Every point maximizes $\langle-K_X,t\rangle$, with
  maximum one (`hom_qec_slice`, `hom_qec_compact`, `hom_qec_maximum`).
  The dimension used for $b$ is that of the cone over this segment.
* [§10, p. 53](https://arxiv.org/pdf/2612.37749v1#page=53) describes
  $b$ by codimension in the primal cone. The singleton origin is convex,
  extreme and least among faces containing the adjoint class.
  Its span has codimension two (`hom_qec_codimension`). The formula
  counting critical boundary components in (10.1) uses a unipotent
  compactification with a boundary basis, a different hypothesis.

## Boundary and scope

The restriction degree on $U=X\setminus\Delta$ is $b-a$ for bidegree
$(a,b)$ by `hom_qop_restrict`. In particular $\Delta$ and $-K_X$
restrict to trivial classes (`hom_qec_boundary`). The unique boundary
class lies strictly inside the effective quadrant. Its ray alone misses
both rulings. The additional Picard coordinate survives on $U$, even
though $-K_X$ itself only uses the boundary class.

The ordered-pair model has torus stabilizer for the diagonal right
$\mathrm{SL}_2$ action. The table and argument on
[pp. 63–64](https://arxiv.org/pdf/2612.37749v1#page=63) exclude tori
from (H) because their derived group is trivial. The broader spherical
setting of §16 allows such stabilizers. The calculation concerns the
compactification $X$. It does not compute analogous invariants of the
open variety, construct an orbit quotient, prove Theorem 18.1, or
establish a counting asymptotic or a nonsplit case.

## Pinned inputs

| Source | Revision |
|---|---|
| iPad starting tip | `63d49f21c5ef7b04d7b85acec00b2a938324a964` |
| Bootstrap | `7eae0b1b7083b82db2f805c1741cf98164638e1d` |
| #84 | `c90eafba2361a48fe28e374b965d4b8aebde971b` |
| #86 | `df251497e68f3e7098e826310b0fb4b059091123` |
| #87 | `df046e530d74bdda4c38795dac163883d2f4360d` |
| #88 | `75d951f9278b6a0782dbe1739692854306678b10` |
| #89 | `98ab655e9b3c9173b787453e33a334e2e17d9758` |

The five Lean inputs agree with the pinned bootstrap files except
for the docstring of `hom_qah_number_field` in #89. The direct imports
are #88, #89 and Mathlib's convex cone, dimension and extreme-set modules.
Lean 4.19.0 and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`
are pinned. The issue records targeted checks and review. Shared imports
and register entries belong to bootstrap.
