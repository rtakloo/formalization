# Global line sheaves on the four product charts

[Issue #77](https://github.com/rtakloo/formalization/issues/77) ·
[Lean module](../Manin/HomQuadricGlobalPicard.lean)

**What is proved.** Let $X=\mathbf P^1_k\times_k\mathbf P^1_k$ for a field
$k$, with the standard opens $U_i$ of [#69](IpadHomQuadricProductSchemeIso.md).
Among **actual sheaves of modules on $X$**, consider those admitting a frame
on each $U_i$. Their isomorphism classes form a group isomorphic to
$\mathbb Z^2$. Every transition system of [#67](IpadHomQuadricPicardComparison.md)
is realized, and two such sheaves are isomorphic precisely for equivalent
transition systems. The proof constructs the sheaves, their restrictions and
the global isomorphisms.

**What remains.** To remove the condition on this particular cover one
still needs the affine sections theorem for arbitrary locally free
rank-one sheaves. The precise remaining premise is `HomQgpAffineStep`.
Thus the calculation of the whole intrinsic Picard group is conditional.

## Effective descent

* `homQgpPull` identifies structure sections over the image of an open
  immersion with the sections on its source. `hom_qgp_pull_res` proves
  naturality. The pair and triple images are the literal intersections
  in $X$ by the pullback squares in #69. Thus `hom_qgp_cycle_iff` uses
  exactly the restrictions to the three faces in #67.
* For a cycle $g$, the sections over **every** open $W$ are tuples
  $s_i\in\mathcal O_X(W\cap U_i)$ satisfying $s_i=g_{ij}s_j$ after
  restriction to every common subopen. The coefficient $g_{ij}$ converts
  coordinates in frame $j$ to coordinates in frame $i$. Addition, scalar
  multiplication and restriction are componentwise. To glue, first glue
  each component in the structure sheaf. Local equality then proves the
  twist condition, and uniqueness holds component by component.
  `homQgpSheaf` is a Mathlib `X.Modules` object. Projection to $s_i$
  on $W\subseteq U_i$ is a natural linear equivalence, inverse to
  $r\mapsto(g_{ji}r)_j$ by the triple identity.
* For a given sheaf $M$, `HomQgpFrame` consists of linear equivalences
  with structure sections on all subopens of the charts, commuting with
  restriction. The section map `homQgpEncode` in those coordinates is
  bijective by gluing in $M$ and commutes with restrictions.
  `homQgpReconstruct` is the resulting categorical isomorphism.
  `hom_qgp_roundtrip` recovers the original transition units.
* An isomorphism is multiplication in frames by chart units $r_i$.
  `hom_qgp_unit_res` computes every restriction from its chart value.
  The required equality $r_i h_{ij}=g_{ij}r_j$ is precisely #67's
  coboundary relation. Conversely `hom_qgp_equiv` rescales the source
  frame by these prescribed units and composes the two reconstruction
  isomorphisms. Its conclusion is an existence statement (`Nonempty`).
  The proof uses the given units to build the isomorphism. A separate
  computation of the resulting map on a prescribed section is absent.
  `hom_qgp_unique`
  proves that global morphisms agreeing on the chart restrictions agree
  everywhere. Uniqueness is for fixed local maps, since line bundles
  have automorphisms.

## Operations and generators

`HomQgpPic` quotients the sheaves admitting these frames by **categorical
isomorphism**, forgetting the choice of frames. `homQgpEquiv` transports the
group structure from #67. There is a geometric check on this operation.
For cycles $g,h$ the product of section tuples $s_i t_i$ is a section for
$gh$, naturally in the open. Over every subopen of a chart this pairing
exhibits the target as the tensor product of the two section modules,
and the tensor equivalences agree on overlaps. These are
`hom_qgp_product_res`, `hom_qgp_tensor` and `hom_qgp_tensor_overlap`.
Thus the construction uses the local tensor product. Inversion sends
$g$ to $g^{-1}$ and the same pairing gives the locally perfect pairing
into the unit transition system. This agrees with the transpose of the
inverse in `hom_qpi_dual`. No abstract monoidal structure or internal
Hom construction on the entire Mathlib category is used.

The global sheaves for the diagonal transitions and the first tautological
row transitions have bidegrees $(1,1)$ and $(-1,0)$. They form an integral
basis by `hom_qgp_degrees` and `hom_qgp_basis`. The normalized row coordinates
satisfy $w_j=g_{ij}w_i$ on arbitrary common subopens. In contrast, the
diagonal **section** has coordinates $f_i=g_{ij}f_j$. These are the
kernel generators from #69 and #67, including both mixed charts.
`homQgpDiagonalSection` is a single global section and
`hom_qgp_off_diagonal` says its restriction is a basis over every
subopen of every $D(f_i)$. This gives the diagonal trivialization
on the complement, locally with the same section everywhere. It does
not compute the Picard group of the open orbit, prove that no further
powers of the row become trivial there or supply a linearization.

## The precise remaining affine step

`HomQgpRankOne` quantifies over an arbitrary trivializing neighborhood
of each point. `HomQgpIntrinsic` quotients all such sheaves by
isomorphism. For each such $M$ and each of the four affines $W=U_i$,
write $R=\Gamma(W,\mathcal O_X)$. The missing lemma has two clauses.

1. Some $R$-module $N$ has $M(W)\otimes_R N\simeq R$. The intended
   $N$ is the module of sections of the dual.
2. For every $R$-linear equivalence $a:R\to M(W)$ and every open
   $V\subseteq W$, the map $r\mapsto r\,a(1)|_V$ from
   $\Gamma(V,\mathcal O_X)$ to $M(V)$ is bijective.

For clause 1 one needs the affine quasi-coherent sections comparison,
including tensor products, for locally free modules. Clause 2 needs the
affine comparison with the associated sheaf of the module of sections,
then the equivalence from a chosen basis on that affine. It does not
require $V$ affine. The pinned Mathlib
[associated sheaf construction][tilde] gives the forward construction and
stalk information. I did not locate the reverse comparison needed here.
The condition is stated as an explicit proposition, with no assumption
that descent or the Picard calculation holds.

From these clauses `hom_qgp_affine` applies #67's algebraic frame theorem
to the actual sections using the open immersion, then proves naturality
of the resulting frames by semilinear restriction. Under this premise
`homQgpIntrinsicComparison` identifies the two quotients and
`homQgpIntrinsicDegree` gives a bijection to the integer pairs.
Only the fixed-cover quotient carries the unconditional group equivalence
in this module. A comparison with an independently defined sheaf tensor
functor and the general [v1 Proposition 1.1, pp. 13–15][v1] remain outside
this result.

## Inputs and checks

* The iPad base is `52ede03844cb00373af42678714503a2b72e75b8`.
  [#67](../Manin/HomQuadricPicardComparison.lean) at
  `39fa021b581c8bc3a5157715dff734d474884c25` and
  [#69](../Manin/HomQuadricProductSchemeIso.lean) at
  `9811450438295f4f081044d065f5026ed8029ab7` agree with bootstrap
  `767b000ce8bc3418ea12bdcb85d3fd5a87032d2a`.
* Lean 4.19.0, commit `6caaee842e94`, and Mathlib
  `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The main APIs used are
  [scheme modules][modules], [unique gluing][gluing] and
  [open immersions][open].
* The issue report records the direct checks with the dependency overlay.
  Shared imports and register integration belong to bootstrap. No full
  project build was run.

[tilde]: https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/AlgebraicGeometry/Modules/Tilde.lean
[modules]: https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/AlgebraicGeometry/Modules/Sheaf.lean
[gluing]: https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Topology/Sheaves/SheafCondition/UniqueGluing.lean
[open]: https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/AlgebraicGeometry/OpenImmersion.lean
[v1]: https://arxiv.org/pdf/2612.37749v1#page=13
