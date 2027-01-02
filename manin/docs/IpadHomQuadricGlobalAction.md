# The right action on the split projective quadric

[Issue #91](https://github.com/rtakloo/formalization/issues/91) ·
[Lean module](../Manin/HomQuadricGlobalAction.lean) ·
[Relative determinant](IpadHomQuadricIntrinsicCanonical.md) ·
[Diagonal ideal](IpadHomQuadricDiagonalIdeal.md) ·
[Signed comparison](IpadHomQuadricActualAnticanonicalHeight.md)

Let $X=\mathbf P^1_k\times_k\mathbf P^1_k$, let $G=\mathrm{SL}_{2,k}$,
and write $p:X\times_k G\to X$ for projection. The morphism
`homQgaAction k` is the right action $m$ multiplying both projective
rows by the same matrix. For $x:T\to X$, a matrix $g$ of global sections
of $T$, and $y=xg$, the module gives isomorphisms
$x^*L\to y^*L$. Taking $T=X\times_k G$, $x=p$ and the universal
matrix pulled back by the second projection gives $p^*L\to m^*L$.
The following table uses the forward direction throughout.

| Line $L$ | Lean isomorphism for `e : homQgaAct x g = y` | Multiplier from chart $i$ to $j$ |
|---|---|---|
| $\mathcal I_\Delta^n$ | `homQgaLinearIso n true e` | $D^n$ |
| $\mathcal{H}om(\mathcal I_\Delta^n,\mathcal O_X)$ | `homQgaLinearIso n false e` | $B^n$ |
| $(\det\Omega^1_{X/k})^\vee$ | `homQgaAntiIso e` | $\epsilon_i\epsilon_j B^2$ |

Here $D$ is the product of the two chosen entries of the transformed
rows after normalizing the source entries to $1$. The reverse product
$B$ uses $g^{-1}$ and the normalized target rows. Thus $DB=1$ by
`hom_qga_den_mul` and `hom_qga_den_self`. The sign
$\epsilon_{(c,d)}=(-1)^{c+d}$ accounts for the orientation of each
coordinate. These formulas include the diagonal, where the distinguished
section vanishes.

## Construction of the scheme morphism

`homQgaGroup` is the spectrum of the polynomial ring in the four matrix
entries modulo $ad-bc-1$. The theorem `hom_qga_universal` represents
matrices of determinant one over $\Gamma(T,\mathcal O_T)$ by morphisms
over the specified map $T\to\operatorname{Spec} k$. Thus the resulting
action laws use the group law of $\mathrm{SL}_2$ on **all** test schemes.

* `hom_qga_change` and `hom_qga_same` compare maps into the two
  affine opens of the actual Proj. They use the pullback describing
  the homogeneous overlap and the adjunction between $\Gamma$ and Spec.
* `hom_qga_local` first chooses a source chart around a point.
  In the stalk the transformed coordinates cannot both belong to the
  maximal ideal. On a resulting basic open one coordinate is a unit.
  `hom_qga_target` constructs a morphism using the normalized row.
  `hom_qga_patch_unique` proves agreement after restriction to a common
  test scheme. `hom_qga_exists` glues via `Scheme.Cover.glueMorphisms`.
  This construction handles points whose rows have no common choice
  of projective coordinates on the entire test scheme.
* `hom_qga_fst` and `hom_qga_snd` identify the two projections of
  `homQgaAct`. The action is over $k$ by `hom_qga_over`. Its
  compatibility with arbitrary precomposition is `hom_qga_act_pre`.
  `hom_qga_action` and `hom_qga_insert` compute the product morphism.
  `hom_qga_action_one` and `hom_qga_action_mul` are the identity and
  composition equations, tested on arbitrary morphisms to the factors.
* `hom_qga_diagonal` restricts the action to the diagonal.
  `hom_qga_subscheme` proves that $xg$ factors through the diagonal if
  and only if $x$ does, for every $T$. This tests the closed subscheme
  even on nonreduced bases.

## Sheaves and cocycles

The pullback model is the module sheaf obtained by gluing the pulled-back
frames. `homQgaPullLaw x L` applies the structure sheaf maps to the
transition coefficients of $L$ on inverse images of the chart opens.
`homQgaPullFrame` sends actual sections over any $U\subset X$ to
sections over any $V\subset x^{-1}U$. Theorems `hom_qga_pull_frame`
and `hom_qga_pull_frame_res` give its coordinate formula and restriction
compatibility. `hom_qga_pull_chain` checks iterated pullback in these
presentations. The data for the actual sheaves are `homQdiPowerFrame`,
`homQdiFrame` and `homQicAntiFrame` with their matching proofs from
[#87](https://github.com/rtakloo/formalization/issues/87) and
[#86](https://github.com/rtakloo/formalization/issues/86).

`hom_qga_chart` proves that wherever the two maps land in the specified
charts, both normalized target rows are obtained by division by units.
`hom_qga_power` computes the identity matrix transitions.
`hom_qga_scale_mul` gives their general multiplication law.
`homQgaTransition` constructs the mixed transition data from this
calculation. `hom_qga_send` glues the local outputs uniquely, yielding
morphisms of module sheaves on **all** opens. `hom_qga_linear_one`,
`hom_qga_linear_mul`, `hom_qga_anti_one` and `hom_qga_anti_mul`
are equalities of those morphisms. `hom_qga_den_base` and
`hom_qga_scale_base` give the coefficient equalities under any change
of test scheme. `hom_qga_linear_base` and `hom_qga_anti_base` show
that sections whose coordinates correspond by pullback still correspond
after the action, on every common pair of frames.

The signs come from the isomorphism in
[#89](https://github.com/rtakloo/formalization/issues/89).
`hom_qga_signed_pull` identifies the pulled-back comparison on arbitrary
sections, and `hom_qga_equivariant` is its commuting square of sheaf maps.
`hom_qga_ideal` checks the inclusions of the actual ideal powers into
the structure sheaf in local coordinates. `hom_qga_delta`,
`hom_qga_sigma` and `hom_qga_invariant` identify and preserve the
inclusion section and its counterpart `homQahSigma` on every open.

## Differential and fiber tests

`hom_qga_wedge` evaluates the constructed morphism on a chart over any
commutative $k$-algebra $A$, with a matrix over any parameter ring $R$
acting on $A$. It computes the relative wedge and the squared determinant
equation on the same target chart. For $\rho:T\to S$ and a matrix on $S$,
`hom_qga_relative` proves on each mixed chart open $V\subset T$ that
the wedge of the two transformed coordinate differentials over
$\Gamma(S,\mathcal O_S)$ has exactly the signed coefficient of
`hom_qga_anti`. Taking $S=G$ keeps the group parameter constant when
differentiating along $X$.

`hom_qga_right_points` identifies the action on field-valued points
with `homQipRight`. `hom_qga_field_factor` computes the reverse
denominator in the field. `hom_qga_fiber` and `hom_qga_cartier_fiber`
compare every vector and section having the same frame coordinate,
using the intrinsic fibers of [#78](IpadHomQuadricIntrinsicHeight.md).

## Scope and verification

The construction uses explicit pullbacks of framed line bundles.
A comparison with an abstract pullback functor would require a natural
isomorphism from that functor's pullback of each framed module to the
sheaf for `homQgaPullLaw`, identifying its unit on sections with
`homQgaPullFrame`. No comparison with a general site-theoretic adjunction
is claimed. The quotient-scheme orbit, Haar measures, Brauer groups and
metric or height equalities are separate questions.

The sole direct import is `Manin.HomQuadricActualAnticanonicalHeight`.
The pins are #86 `df251497e68f3e7098e826310b0fb4b059091123`,
#87 `df046e530d74bdda4c38795dac163883d2f4360d`,
#89 `98ab655e9b3c9173b787453e33a334e2e17d9758` and bootstrap
`09b5b518cc43ee4de2fba0964bcdb78365634898`. Lean is 4.19.0 with
Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The verification
record on #91 covers direct Lean elaboration, declaration types, transitive
axioms and independent review. At iPad tip `73e06ff` with this module added,
`python3 check.py --plan` stops at the shared library import check.
The bootstrap integrator needs to add this module and its prerequisites
to the import closure and register the declarations.
