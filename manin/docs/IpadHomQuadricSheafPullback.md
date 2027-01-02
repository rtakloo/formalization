# Sheaf pullback for the split quadric

[Issue #95](https://github.com/rtakloo/formalization/issues/95) ·
[Lean module](../Manin/HomQuadricSheafPullback.lean) ·
[Scheme action](IpadHomQuadricGlobalAction.md) ·
[Intrinsic determinant](IpadHomQuadricIntrinsicCanonical.md) ·
[Cartier ideal](IpadHomQuadricDiagonalIdeal.md)

Let $X=\mathbf P^1_k\times_k\mathbf P^1_k$ over a field $k$.
A map $x:T\to X$ has no affineness, flatness or reducedness hypothesis.
The direction of the action for $y=xg$ is $x^*M\to y^*M$.

## Which pullback?

For an arbitrary scheme morphism $x:T\to X$, `homQspRings` uses the
continuous inverse image functor on opens and the structure map
$\mathcal O_X\to x_*\mathcal O_T$, forgetting commutativity to enter
Mathlib's ring-sheaf API. The ambient categories are `X.Modules` and
`T.Modules`. The functors `homQspPush` and `homQspPull` are
`SheafOfModules.pushforward` and `SheafOfModules.pullback` from
Mathlib. The adjunction `homQspAdj` is
`SheafOfModules.pullbackPushforwardAdjunction`. Its existence is inferred
in the pinned library, with the local typeclass instances for concrete
categories used in Mathlib's own scheme modules.

For a line $M$ with compatible frames $F$ on a four-open cover $O_i$
and transition law $L$, write $P_x$ for the module sheaf given by
`homQgcSheaf (homQgaPullLaw x L)`. The hypotheses on the frames concern
only $M$ on $X$. The comparison needs no pullback or equivariance
hypothesis. For the three lines below the existing results on $X$ supply
all these data.

* `homQspFrameUnit` packages #91's semilinear maps on sections as a
  morphism $M\to x_*P_x$.
* `homQspUniversal` gives an equivalence
  $\operatorname{Hom}_T(P_x,N)\simeq\operatorname{Hom}_X(M,x_*N)$ for
  **every** module sheaf $N$. Given $f:M\to x_*N$, multiply a local
  coordinate of a section by the restriction of $f(e_i)$, with $e_i$
  the source frame. The two descriptions on an overlap agree by
  `hom_qsp_change`. The sheaf condition of $N$ glues them on arbitrary
  opens in `hom_qsp_descend`. The local generation calculation
  `hom_qsp_generate` proves uniqueness.
* `homQspIso` is the adjoint of this unit, with inverse obtained by
  applying that descent to Mathlib's unit. `hom_qsp_unit` characterizes
  the isomorphism and `hom_qsp_section` computes it on every
  $V\subseteq x^{-1}U$, for any section over $U\subseteq X$.

## The lines and the action

| Intrinsic object on $X$ | Comparison $x^*M\simeq P_x$ | Action on the library pullback |
|---|---|---|
| $\mathcal I_\Delta^n$ | `homQspLinearCompare n true x` | `homQspLinearIso n true d` |
| $\mathcal Hom(\mathcal I_\Delta^n,\mathcal O_X)$ | `homQspLinearCompare n false x` | `homQspLinearIso n false d` |
| $(\bigwedge^2\Omega^1_{X/k})^\vee$ | `homQspAntiCompare x` | `homQspAntiIso d` |

Here $n$ is any natural number and `d : homQgaAct x g = y`.
The first two objects reduce to `homQdiPower` and `homQdiDual` of #87.
The last is `homQicAnti` of #86, the sheaf of compatible families of
duals of exterior squares of Kähler modules on the subordinate affine
basis, with its restriction relations from #86. We pull back that
sheaf. In particular this is not a claim that $x^*\Omega^1_{X/k}$ equals
$\Omega^1_{T/k}$, or that the map $x^*\mathcal I_\Delta^n\to\mathcal O_T$
remains injective. Both distinctions matter even for points on the diagonal.

The maps are characterized by the commuting squares `hom_qsp_linear`
and `hom_qsp_anti` with the explicit action of #91. Thus they recover
its mixed-frame multipliers $D^n$, $B^n$ and
$\epsilon_i\epsilon_j B^2$, respectively, including on nonreduced tests.
The relative wedge calculation for the third is `hom_qga_relative`
of #91, where the matrix entries come from the parameter scheme.

## Change of test scheme and cocycle

For $\rho:S\to T$, `homQspComp ρ x` is the natural isomorphism
$(x\circ\rho)^*\simeq\rho^*x^*$ from uniqueness of the left adjoint.
`homQspIterAdj` uses Mathlib's composition of adjunctions and the natural
isomorphism `homQspPushComp` between the two pushforwards. That isomorphism
acts as the identity on sections. The normalization on units is
`hom_qsp_comp_unit`, and `hom_qsp_comp_adj` gives the hom-set formula.
The framed transition on the adjoint side is `homQspTransition`.
Its equality with the iterated map on units is `hom_qsp_chain`, using
the composition formula for structure sheaf morphisms.
Write $C_x:x^*M\to P_x$ for `homQspIso`, $c_x$ for the composition
isomorphism and $b$ for the adjoint $\rho^*P_x\to P_{x\circ\rho}$ of
`homQspTransition`. The equality `hom_qsp_base` is
$$b\circ\rho^*(C_x)\circ c_x=C_{x\circ\rho}.$$

For the action isomorphism $a_g$, `hom_qsp_linear_base` and
`hom_qsp_anti_base` prove
$$
  \rho^*(a_g)\circ c_x=c_y\circ a_{\rho^*g}.
$$
The proof first establishes equalities of sheaf maps into pushforwards in
`hom_qsp_linear_transition` and `hom_qsp_anti_transition` by local
equality twice, once for each cover. Then `hom_qsp_reindex` uses the
adjunction to obtain the displayed equality. This works for all scheme
maps $\rho$, including changes to nonreduced schemes.

The suffixes `_one` and `_mul` on `hom_qsp_linear` and `hom_qsp_anti`
give the identity and the right-action order $a_h\circ a_g=a_{gh}$.
After the comparison they follow from #91's multiplication law.
The two `_cocycle` theorems use functoriality of pullback and the
change-of-test equality to compute the composite after any base change.
Taking $T=X\times_k\mathrm{SL}_2$, $x$ the first projection and $g$ the
universal matrix from the second projection gives the action over the
scheme morphism `homQgaAction` itself.

## Signed comparison and section

`hom_qsp_signed` identifies the pullback of `homQahIso` under
Mathlib's functor with #91's signed isomorphism. It uses naturality
of the hom-set equivalence and #91's formula on unit sections.
`hom_qsp_equivariant` is the commuting square on the intrinsic pullbacks.
`hom_qsp_invariant` proves that the pullbacks of the actual section
`homQahSigma` correspond on each open of the test scheme, also at its zeros.

This is a comparison for the sheaves and linearizations already
constructed in #86, #87, #89 and #91. It neither defines a general
relative cotangent functor on schemes nor claims a comparison with
a separately defined derived pullback. No quotient, measure, metric
or height assertion is used.

## Pins and verification

The direct imports are `Manin.HomQuadricGlobalAction` and
`Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous`.
The pins are #86 `df251497e68f3e7098e826310b0fb4b059091123`,
#87 `df046e530d74bdda4c38795dac163883d2f4360d`,
#89 `98ab655e9b3c9173b787453e33a334e2e17d9758` and
#91 `371b6ce9d5d9e808e45614fdc5ffd633a7e6637d`. The worker started at
`63d49f21c5ef7b04d7b85acec00b2a938324a964` with bootstrap
`7eae0b1b7083b82db2f805c1741cf98164638e1d`.
Lean is 4.19.0 with Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
The issue thread records the module check, declaration and dependency
audit and independent review. Bootstrap integration owns library imports
and register entries.
