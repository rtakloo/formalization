# The relative diagonal as an effective Cartier divisor

[Issue #87](https://github.com/rtakloo/formalization/issues/87) ·
[Lean module](../Manin/HomQuadricDiagonalIdeal.lean)

Let $k$ be any field and $X=\mathbf P^1_k\times_k\mathbf P^1_k$.
Write $\delta:\mathbf P^1_k\to X$ for the diagonal of $\mathbf P^1_k/k$.
The input for #78 is now
`homQdiFrame k 2` with `hom_qdi_matches k 2` on the sheaf
$\mathcal Hom_{\mathcal O_X}(\mathcal I_\Delta^2,\mathcal O_X)$.
Theorem `hom_qdi_section` sends the inclusion to `homQihDiagonal k`.
The construction works in every characteristic.

## The kernel on every open

For any morphism $f:Y\to X$, `homQdiK f W` is the kernel on sections
$\Gamma(W,\mathcal O_X)\to\Gamma(f^{-1}W,\mathcal O_Y)$.
For the $n$th sheaf power, `homQdiIdeal f n W` tests at every point of
$W$ whether the section belongs on a neighborhood $V\subseteq W$ to
$\operatorname{ker}(f^*_V)^n$. Restriction preserves this condition
by naturality and extension of ideals. Gluing in the structure sheaf
gives the module sheaf `homQdiSheaf`. At $n=1$, uniqueness on the
inverse image cover recovers the original kernel on **all** opens
(`hom_qdi_one`). No global factorization over a general open is presumed.

Here `homQdiDelta` is Mathlib's pullback diagonal for the morphism in
[#69](../Manin/HomQuadricProductSchemeIso.lean). On each affine chart
#69 proves the pullback property, surjectivity of the coordinate
restriction and its kernel. Locality on the target yields
`hom_qdi_closed`. In `hom_qdi_pull` the other open immersion identifies
the test scheme with the preimage of the whole chart. Pullback along
that immersion reflects zero. Theorem `hom_qdi_value` compares the
resulting pullback of #76's regular functions with the inverse of
$\Gamma(\operatorname{Spec} A)\simeq A$. Thus `hom_qdi_chart` computes
the kernel on the actual open inside $X$.

For $i=(c,d)$ the open $U_i$ is given by $p_c q_d\ne0$. Put
$u=p_{1-c}/p_c$ and $v=q_{1-d}/q_d$. The four generators
$f_i=(p_0q_1-p_1q_0)/(p_cq_d)$ are as follows.

| $i$ | $f_i$ | Coordinate relation on the diagonal |
|---|---|---|
| $(0,0)$ | $v-u$ | $v=u$ |
| $(0,1)$ | $1-uv$ | $uv=1$ |
| $(1,0)$ | $uv-1$ | $uv=1$ |
| $(1,1)$ | $u-v$ | $u=v$ |

These are `hom_qsc_equation` and `hom_qps_equation_iff`. In particular,
the two mixed charts see the common punctured affine line. On every
common subopen the ratio is encoded by the regular unit identity
$f_i=d_{ij} f_j$, with $d_{ij}=p_{j_1}q_{j_2}/(p_cq_d)$
(`hom_qgc_equation`). This identity does not divide by $f_j$.

## Localization and regularity

* The diagonal is quasi-compact by closed immersion. Mathlib's
  [kernel ideal data][ideal] therefore compute the section kernel on
  affine opens. Theorem `hom_qdi_affine` uses `IdealSheafData.map_ideal`
  for every affine subopen and extension of principal ideals.
* The chart ring is a domain by [#84](../Manin/HomQuadricAffinePicard.lean).
  The element $f_i$ is nonzero by `hom_qcs_nonzero` and the chart
  comparison. Nonempty basic opens preserve both facts by localization.
  Injectivity of multiplication by $f_i^n$ descends to any subopen by
  sheaf uniqueness (`hom_qdi_regular`), including the empty open.
* At a point of $W\subseteq U_i$, refine a neighborhood witnessing local
  membership to a principal open in $U_i$. The affine computation gives
  a local quotient by $f_i^n$. On intersections cancellation forces
  equality of the quotients, which glue. Conversely the generator
  restricts from the affine kernel power. Hence `hom_qdi_principal`
  identifies the sheaf power on $W$ with $(f_i^n)$, and `hom_qdi_kernel`
  identifies the diagonal kernel there with $(f_i)$. Closed immersion
  and these regular local equations give the effective Cartier property.

## Tensor products and the canonical section

On a subopen of $U_i$, multiplication by $f_i^n$ is an isomorphism
onto the power ideal. Its inverse gives `homQdiPowerFrame`. A section
$s=r_i f_i^n$ has $r_j=d_{ij}^n r_i$, the reciprocal of the law for
$\mathcal O(n\Delta)$ in [#76](../Manin/HomQuadricGlobalCanonical.lean).
This gives `homQdiPowerIso` by descent.

The dual `homQdiDual k n` is constructed independently. A section over
$W$ gives a $\Gamma(V,\mathcal O_X)$-linear functional on the power
ideal for each $V\subseteq W$, commuting with all further restrictions.
Theorem `hom_qdi_fun_glue` glues these families by gluing their values
on every $V$. On a chart subopen, evaluation on $f_i^n$ determines
the family by linearity and naturality (`hom_qdi_eval`). Any prescribed
value defines such a family by multiplying the ideal coordinate by
the restricted value. The frames `homQdiFrame` therefore transform by
$d_{ji}^n$, exactly the law `homQgcDiv k n`. The isomorphism
`homQdiIso` uses [#78](../Manin/HomQuadricIntrinsicHeight.lean)'s
recognition theorem.

In #84's sheaf tensor universal property, `hom_qdi_tensor` proves that
multiplication represents $\mathcal I^m\otimes\mathcal I^n$ by
$\mathcal I^{m+n}$. Theorem `hom_qdi_inverse` proves that evaluation
represents the tensor of the dual and the ideal power by the unit
sheaf. The section `homQdiSection k n` is inclusion on every subopen.
Its coordinate is $f_i^n$ by evaluation, and `hom_qdi_product_section`
identifies inclusion on a product with multiplication of the two
values. In particular the square has coordinate $f_i^2$ even where
the evaluated determinant vanishes.

## Extension of scalars and the right action

1. For a field extension $K/k$, `homQdiTensor` identifies
   $K\otimes_k A_i(k)$ with $A_i(K)$ via the two polynomial
   presentations. The induced homomorphism preserves the two
   coordinates, the determinant equation and each overlap denominator.
   Theorems `hom_qdi_base_kernel` and `hom_qdi_scalar` identify the
   extended ideals for all powers in the #69 algebras and in the
   structure rings of the actual product charts, respectively.
2. Theorem `hom_qdi_universal` identifies #78's fiber by its universal
   property for evaluation on the actual functional sheaf. For any
   further extension of a point's field, `hom_qdi_extend` carries
   $c\otimes s(x)$ to $c\,s(x')$ under #78's tensor equivalence.
3. Theorem `hom_qdi_chart_action` uses any commutative $k$-algebra
   $R$ and $g\in\mathrm{SL}_2(R)$. Normalize both source rows at $i$.
   If the two selected target entries after right multiplication are
   units $a,b$, the constructed target chart map divides the new rows
   by those entries. Its determinant is $(ab)^{-1}$ times the old
   determinant. The corresponding extended kernel powers in $R$
   agree, even for nonreduced tests. For field points with arbitrary
   row representatives, `hom_qdi_action` gives the forward factor
   $(p_cq_d/((pg)_{j_1}(qg)_{j_2}))^n$. Theorem `hom_qdi_invariant`
   proves preservation of the actual squared section under
   `homQihCartierAct`.

The test algebras and field extensions use the same Lean universe as
the base field. The extension and action results apply to the indicated chart algebras,
test maps and fibers. They do not package a global category-theoretic
base-change isomorphism of sheaves or a group-scheme linearization.
The relative Kähler comparison belongs to #86. The Picard group of the
complement and the quotient-scheme orbit identification are separate.

## Pinned inputs and integration

* iPad base `be03b6621c9d96882295b3608b344357ccd4d605` and bootstrap
  `eca77ac814b8266a9284d2ebc764dfd171db724c`.
* #69 `9811450438295f4f081044d065f5026ed8029ab7`, #76
  `750485ac5d88d2f45a8b47114d3aafcaf6977c5d`, #77
  `87d8f38e14b5e42f984b235660e542484c936a09`, #78
  `55e822dd07b7333cee093d01e1e6baf2bf58a5db` and #84
  `c90eafba2361a48fe28e374b965d4b8aebde971b`.
* Lean 4.19.0 and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
  See the [ideal sheaf API][ideal] and the
  [polynomial tensor equivalence][tensor].
* Targeted verification and review are reported on #87. Bootstrap owns
  shared imports and registration. No full project build was run.

[ideal]: https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/AlgebraicGeometry/IdealSheaf.lean
[tensor]: https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/RingTheory/TensorProduct/MvPolynomial.lean
