# Stabilizer characters on the split quadric

[Issue #96](https://github.com/rtakloo/formalization/issues/96) ·
[Lean module](../Manin/HomQuadricStabilizerBundle.lean) ·
[Scheme quotient][orbit] · [Open Picard group](IpadHomQuadricOpenPicard.md) ·
[Right action](IpadHomQuadricGlobalAction.md) · [Galois action](IpadHomQuadricGaloisPicard.md)

Let $X=\mathbf P^1_k\times_k\mathbf P^1_k$ for a field $k$, let
$j:U=X\setminus\Delta\hookrightarrow X$, and write
$T(t)=\operatorname{diag}(t,t^{-1})$. Under #81's identification
$U=T\backslash\mathrm{SL}_2$, the character $\chi_m(T(t))=t^m$ gives
a line $L_m$ with

$$
L_m\simeq j^*\mathcal O_X(-m,0)\simeq j^*\mathcal O_X(0,m),\qquad
\deg_U(L_m)=m.
$$

In particular $\chi_1$ gives the **first tautological line** on the open.
The two hyperplane lines have weights $-1$ and $+1$, in that order.

## Orientation and descent

[Equation (1.3) and its explanation, v1 p. 14][paper] use
$(z,hg)\sim(\chi(h)z,g)$ and the right action on the group factor.
Thus the fiber of the identity coset has right action $e\cdot h=\chi(h)e$.
Here $T$ acts on the left of $\mathrm{SL}_2$. In the matrix convention
of #81 the orbit point is $g^{-1}\operatorname{diag}(1,0)g$ and the
two projective points are the ordered rows of $g$.

For a map $x:S\to X$ and a subopen $V$ of the inverse image of the
$i=(c,d)$ chart, write $P_i,Q_i$ for the rows with entries $P_{ic}=1$,
$Q_{id}=1$. Put $\delta_i=\det(P_i,Q_i)$. The lemmas
`hom_qsb_det`, `hom_qsb_mem` equate the open condition on $V$ with
invertibility of $\delta_i$ in $\Gamma(S,V)$. The open is literally the
one of #81 by `hom_qsb_open`. On it use the section

$$s_i=\begin{pmatrix}P_i\\ \delta_i^{-1}Q_i\end{pmatrix}.$$

* `hom_qsb_lift` proves that the lift of #81 is
  $T(\delta_i^{-1})s_i$. The proof uses the free transitive action on
  each nonempty fiber of ring points over an arbitrary commutative ring.
* `hom_qsb_proj` computes the projection on the spectrum of the ring
  of sections. Precomposing with the canonical map from $V$ gives
  `hom_qsb_section`, an equality of scheme morphisms with $x|_V$.
  In particular these are actual local lifts for $j$.
* For right translation $y=xg$, take a target chart $j'$ and write
  $P_i g=uP_{j'}$, $Q_i g=vQ_{j'}$ in the common ring of sections.
  Both coefficients are units. The open condition passes to the target
  by `hom_qsb_stable` and `hom_qsb_stable_all`. Then
  $\delta_i=uv\delta_{j'}$ and $s_i g=T(u)s_{j'}$ by
  `hom_qsb_det_change` and `hom_qsb_translate`.
  The original lifts give $\delta_i^{-1}u\delta_{j'}$ in
  `hom_qsb_original`. Specializing $g=1$ recovers the overlap cocycle,
  with $u=P_i(j'.1)$ for the normalized lifts.

The relation in (1.3) sends coordinates in frame $i$ to coordinates
in frame $j'$ by $z\mapsto u^m z$. The transition functions are
`homQsbLaw`, and `homQsbAssociated k m` glues the four copies of
$\mathcal O$ by this rule. It is an object of the category of module
sheaves on $U$. The proof of `hom_qsb_rank` uses the actual local
linear equivalences of sections. The same first-row formula extends
over $X$ even when the determinant is zero.

`homQsbIso` is the resulting right action isomorphism on the glued
test-scheme sheaves. Its mixed-chart formula is `hom_qsb_map`.
Identity and composition are equalities of morphisms in
`hom_qsb_map_one` and `hom_qsb_map_mul`. Unit and character coefficients
commute with arbitrary changes of test scheme by `hom_qsb_unit_base`
and `hom_qsb_coeff_base`. For any commutative $k$-algebra, the image
of the identity matrix is the origin of chart $(0,1)$ by `hom_qsb_base`.
`hom_qsb_fixed` proves that it is fixed and `hom_qsb_fiber` computes
multiplication by $t^m$ on the section module over this base point.
These calculations allow nilpotents.

## Comparison of actual lines

For all integers $A,B$, `homQsbTwist` realizes the compact line as
the first tautological cocycle to power $B-A$ times the diagonal
cocycle to power $B$. The bidegree is checked by `hom_qsb_bidegree`.
`hom_qsb_first_eval` identifies the first coefficient with $u$ at
$g=1$, taking account of the reversed indices in [#77](IpadHomQuadricGlobalPicard.md)'s coordinate
convention. `hom_qsb_diag_eval` identifies the diagonal coefficient
by its product with the local equation. On $U$, multiplication by
$\delta_i^B$ carries the $L_{B-A}$ coordinates to the compact frames.

`homQsbBiIso` constructs this isomorphism for test schemes mapping into
$U$. The source has right multiplier $u^{B-A}$. In ordinary ruling
frames the target has multiplier $u^{-A}v^{-B}$. The mixed-frame
equivariance identity in `hom_qsb_equivariant` is

$$
\delta_{j'}^B u^{B-A}=u^{-A}v^{-B}\delta_i^B.
$$

The proof works for sections on every common subopen.
`homQsbRestriction` identifies the glued pullback to an open with
#88's restriction functor on module sheaves. Consequently
`homQsbRulingIso` is a sheaf isomorphism on the actual open.
`homQsbCompare` also gives the comparison with the powers of the first
tautological cocycle on *every* open of $X$. The sign on the chart
$i=(c,d)$ is $\epsilon_i=(-1)^{c+d}$, with $c,d\in\{0,1\}$.

| Target on the open | Character exponent | Map from the character frame | Right multiplier in the target frame |
|---|---:|---|---|
| $\mathcal O(1,0)$ | $-1$ | $1$ | $u^{-1}$ |
| $\mathcal O(0,1)$ | $1$ | $\delta_i$ | $v^{-1}$ |
| $\mathcal O(n\Delta)$ | $0$ | $\delta_i^n$ | $(uv)^{-n}$ |
| $(\bigwedge^2\Omega^1_{X/k})^\vee$ | $0$ | $\epsilon_i\delta_i^2$ | $\epsilon_i\epsilon_{j'}(uv)^{-2}$ |

For $n\ge0$, `homQsbDiagonal` uses the actual dual of the ideal power,
and `homQsbAnticanonical` uses the intrinsic determinant dual of #86.
`hom_qsb_div` and `hom_qsb_anti` compute the two maps to their glued
presentations. The multipliers are those of `hom_qga_linear` and
`hom_qga_anti` of #91. Its inverse-direction denominator is
$(uv)^{-1}$ by `hom_qga_den_mul` and `hom_qga_den_self`. In
`hom_qsb_div_equivariant` and `hom_qsb_anti_equivariant` the two
commuting squares are equalities of sheaf maps. The inverse of
`homQgaSigned` changes from the dual ideal frame to the determinant
dual frame. Both directions use the same sign since $\epsilon_i^2=1$.
Compatibility with #89's `homQahIso` is `hom_qga_signed_pull`.

## Classes, base change and scope

`hom_qsb_class`, `hom_qsb_degree` and `hom_qsb_character` identify
$m\mapsto[L_m]$ with the inverse of #88's degree isomorphism.
`hom_qsb_weight` gives $B-A$ on **every** compact class. The two
rulings are specialized in `hom_qsb_rulings`. For arbitrary
representatives `hom_qsb_restrict` gives existence of a sheaf
isomorphism, with no specified linearization on that representative.
The explicit equivariance above concerns the specified frames.
`hom_qsb_base_change` proves compatibility on Picard classes with
#93's extension maps along all field embeddings.
`hom_qsb_fixed_class` gives Galois invariance of these classes.

The construction here takes the locally free sheaf with the above
descent law as the model of the associated line. The pinned Mathlib
scheme API has no contracted product for this construction. The
remaining categorical comparison would identify the total space of
this sheaf with a quotient representing the sheafification of
$(\mathbf A^1\times\mathrm{SL}_2)/T$ for the displayed relation,
respecting the projection and right action. No such quotient
representability theorem is used or asserted. The action on tests uses
#91's framed pullback construction. Comparison with the abstract
pullback functor for the new character action is separate. This split
example does not establish Proposition 1.1 for nonsplit homogeneous
spaces or classify the characters of a general stabilizer.

## Inputs and verification

The four direct imports are `Manin.HomQuadricSchemeOrbit`,
`Manin.HomQuadricGlobalAction`, `Manin.HomQuadricGaloisPicard` and
`Manin.HomQuadricOpenPicard`. The pins are

* #81 `ef277b4c5018270c43966500cfe1a95229ce0e1d`
* #88 `75d951f9278b6a0782dbe1739692854306678b10`
* #89 `98ab655e9b3c9173b787453e33a334e2e17d9758`
* #91 `371b6ce9d5d9e808e45614fdc5ffd633a7e6637d`
* #93 `716af71ee734441171493ddd76269b1ddeee86e2`

The claim used iPad `63d49f21c5ef7b04d7b85acec00b2a938324a964`
and bootstrap `7eae0b1b7083b82db2f805c1741cf98164638e1d`.
Lean is 4.19.0 with Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
The issue thread records the targeted checks and independent review.
Shared imports and registration belong to bootstrap integration.

[paper]: https://arxiv.org/pdf/2612.37749v1#page=14
[orbit]: https://github.com/rtakloo/formalization/blob/ef277b4c5018270c43966500cfe1a95229ce0e1d/manin/Manin/HomQuadricSchemeOrbit.lean
