# Galois modules of the split quadric and its open complement

[Issue #93](https://github.com/rtakloo/formalization/issues/93) ·
[Lean module](../Manin/HomQuadricGaloisPicard.lean) ·
[Picard group of the product](IpadHomQuadricAffinePicard.md) ·
[Cartier diagonal](IpadHomQuadricDiagonalIdeal.md) ·
[Restriction to the open](IpadHomQuadricOpenPicard.md)

For a number field $F$, take $E=\bar F$, $X_E=\mathbf P^1_E\times_E\mathbf P^1_E$
and $U_E=X_E\setminus\Delta_E$. The action constructed here changes
coefficients in the transition functions of locally free rank-one sheaves.
For this action, the sequence

$$
0\longrightarrow\mathbf Z\xrightarrow{m\mapsto[\mathcal O(m\Delta_E)]}
\operatorname{Pic}(X_E)\xrightarrow{j^*}\operatorname{Pic}(U_E)
\longrightarrow 0
$$

is exact and Galois equivariant. Both degree isomorphisms identify the
actions with the trivial actions. In coordinates the maps are

$$
\mathbf Z\xrightarrow{m\mapsto(m,m)}\mathbf Z^2
\xrightarrow{(a,b)\mapsto b-a}\mathbf Z.
$$

Use `hom_qgv_absolute` for exactness and the action of
`Field.absoluteGaloisGroup F`. The proof applies over every field.
`homQgvActionX` and `homQgvActionU` also work for any extension $E/F$
in the same universe, including a separable closure. These actions are
`MulDistribMulAction` structures on the multiplicatively written Picard
groups. The group structures and actions are local instances in the file.
`hom_qgv_continuous` proves joint continuity for the absolute Galois group
with its Krull topology, in particular for discrete Picard groups.

## What is acted on

The product uses `HomQgpIntrinsic` from #77 with the comparison of #84.
The open uses `HomQorPic (homQopU k)` from #88. In each case the quotient is by actual
isomorphisms of sheaves on the scheme. The group law represents tensor
product. We construct homomorphisms `homQgvBaseX` and `homQgvBaseU` on
these quotients for every field embedding $\sigma:k\to K$.

1. `hom_qgv_coeff` proves coefficient substitution on the Laurent
   polynomial ring. It fixes the exponents of $x=P_1/P_0$ and $y=Q_1/Q_0$.
   The map extends to the fraction field. The support conditions defining
   the overlap rings are preserved. On chart $(c,d)$ the local diagonal
   equation $(y-x)x^{-c}y^{-d}$ goes to the corresponding equation over
   $K$. This also gives maps of the rings with that equation inverted.
2. `homQgvCycles` changes the values of every transition unit and
   preserves the triple relation. `homQgvCech` descends to classes by
   carrying every frame change $a_j/a_i$ to $\sigma(a_j)/\sigma(a_i)$.
   This construction applies to both covers. Restriction commutes with
   the operation by `hom_qgv_res`.
3. `hom_qgv_read_x` and `hom_qgv_read_u` identify the two comparisons
   with the transitions read from **any** choice of frames on the four
   charts. The comparisons are group isomorphisms. For the open, the
   definition uses the degree comparison from #88. To prove the
   transition formula, lift the given cocycle class to the product,
   lift the change of frame to actual units and glue the local maps.
4. `homQgvChartX`, `homQgvPairX`, `homQgvChartU` and `homQgvPairU`
   realize the coefficient maps on the actual section rings via their
   injective evaluations in the function field. Theorems `hom_qgv_left`,
   `hom_qgv_right` and `hom_qgv_localize` prove compatibility with the
   two chart restrictions and restriction to the punctured overlap.
   `hom_qgv_equation` tracks the Cartier equation itself.
   `hom_qgv_lift_id` and `hom_qgv_lift_comp` give functoriality by
   injectivity of the target evaluation. Under $S\otimes_R R\simeq S$,
   `hom_qgv_scalar` identifies scalar extension of multiplication by
   a unit with multiplication by its image.
5. `hom_qgv_realize_x` glues the transformed transitions to an actual
   sheaf on the product. On the open, `hom_qgv_frame` realizes any chosen
   cocycle in the class by changing a frame. Consequently
   `hom_qgv_realize_u` supplies a representative and frames with exactly
   the prescribed transition sections on all punctured overlaps.

## Descent and equivariance

For $\mathcal O(a,b)$ the transition from $(c',d')$ to $(c,d)$ is
$x^{a(c'-c)}y^{b(d'-d)}$. It has coefficient $1$. Theorem
`hom_qgv_twist` proves preservation of this cocycle before taking classes.
The twists exhaust the product classes by #84. The restriction map is
surjective by #88. These two facts give degree preservation on both
schemes and the functoriality of the class maps.

`hom_qgv_rulings` shows that the two twists $(1,0),(0,1)$ and the dual
of the actual diagonal ideal come from $F$ and are fixed. In fact
`hom_qgv_bijective_x` and `hom_qgv_bijective_u` show that every class
comes from a unique class over $F$. Uniqueness here concerns isomorphism
classes. It does not assert uniqueness of descent data on a sheaf.

The convention is a left action with $(\gamma\delta)(a)=\gamma(\delta(a))$
on coefficients. `hom_qgv_fixed` proves triviality after passing to classes.
`hom_qgv_equivariant` gives equivariance of the boundary map, restriction
and both degree isomorphisms. `hom_qgv_exact` identifies the image of the
boundary homomorphism with the kernel of the restriction of sheaves and
proves injectivity and surjectivity at the two ends.

## Comparison still needed

The pinned [Mathlib module sheaf API][scheme] has no assembled action of
the absolute Galois group on the Picard group of a scheme. There is an
abstract [pullback for sheaves of modules on sites][sites] under adjoint
hypotheses. To compare with that construction, one still needs to identify
the split schemes over $E$ with the scheme base changes from $F$, identify
the induced morphisms for $\operatorname{Spec}(\gamma)$ on all these charts
and restrictions, and prove that pullback of a framed sheaf along them has
the transitions of `homQgvPairX` and `homQgvPairU`. The transition
calculation gives the class after such a comparison. This file does not
construct a functor on all sheaves or prove equality with that abstract
pullback.

[Proposition 1.1 of v1][v1], pp. 13–15, uses the **character** lattice
$X^*(H)=\operatorname{Hom}_{\bar F}(H_{\bar F},\mathbf G_m)$ in the
identification of $P_U$ in case (H). Its dual for a torus is the
cocharacter lattice. Equation (1.1) also has the term $X^*(G)$ on the
left. The calculation here starts at the single boundary generator. It
does not compute the group of characters of $G$.

The table on p. 63, the explanation on p. 64 and Remark 14.5 distinguish
the torus in $\mathrm{SL}_2$ from case (H). The stabilizer comparison in
(1.3) is a separate step. For the standard ordered rows, `hom_qop_character`
from #88 computes $t^{b-a}$ for $\operatorname{diag}(t,t^{-1})$ acting on
the field-valued fiber. The map in (1.3) goes from characters to line
bundles. To identify the inverse of the open degree map with it, one
still needs the orbit identification with $T\backslash\mathrm{SL}_2$ and
the comparison of the restricted row bundle with the homogeneous line
bundle for $t\mapsto t$, compatible with the right action and Galois
action. No nonsplit assertion, general linearization, cohomology
vanishing or Brauer calculation is inferred here.

## Pins and verification

* iPad base `98ab655e9b3c9173b787453e33a334e2e17d9758` and bootstrap
  `09b5b518cc43ee4de2fba0964bcdb78365634898`.
* #84 `c90eafba2361a48fe28e374b965d4b8aebde971b`,
  #87 `df046e530d74bdda4c38795dac163883d2f4360d` and
  #88 `75d951f9278b6a0782dbe1739692854306678b10`.
* Lean 4.19.0 and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
  Direct imports are `Manin.HomQuadricOpenPicard` and
  `Mathlib.FieldTheory.AbsoluteGaloisGroup`. Targeted verification and
  independent review are reported on #93. Shared imports, registration
  and the full build belong to bootstrap integration.

[scheme]: https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/AlgebraicGeometry/Modules/Sheaf.lean
[sites]: https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Algebra/Category/ModuleCat/Sheaf/PullbackContinuous.lean
[v1]: https://arxiv.org/pdf/2612.37749v1#page=13
