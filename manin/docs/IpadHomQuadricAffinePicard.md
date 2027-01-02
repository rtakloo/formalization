# The Picard group of the split quadric

[Issue #84](https://github.com/rtakloo/formalization/issues/84) ·
[Lean module](../Manin/HomQuadricAffinePicard.lean) ·
[Global comparison in #77](IpadHomQuadricGlobalPicard.md)

For every field $k$, let $X=\mathbf P^1_k\times_k\mathbf P^1_k$ be
[the scheme of #69](IpadHomQuadricProductSchemeIso.md).
The map `homQatDegree k` identifies the group of isomorphism classes of
all locally free rank-one module sheaves on $X$ with $\mathbf Z^2$.
The input condition `HomQgpRankOne` asks for a trivializing neighborhood
of each point. Theorem `hom_qap_affine` **proves** the two clauses of
`HomQgpAffineStep k`. Theorem `hom_qap_rank` then shows that every such
sheaf admits frames on all four standard opens.

## From arbitrary neighborhoods to an affine dual basis

Let $W$ be an affine open in a scheme, $R=\Gamma(W,\mathcal O)$ a
domain and $P=M(W)$ for a locally free rank-one sheaf $M$. This part
works without the polynomial chart hypothesis.

1. Use the principal open basis and quasi-compactness of $W$ to choose a
   finite trivializing cover $D(f_i)$ with $f_i\ne 0$ (`hom_qap_cover`).
   On these opens the structure sections are localizations. Restriction
   to a further $D(f)$ with $f\ne0$ is injective on scalars and hence on
   vectors in a frame. Pairwise intersections are principal opens for
   $f_i f_j\ne0$. This allows `hom_qap_glue` and `hom_qap_glue_ring` to
   check agreement after one more restriction. The same argument with
   sheaf uniqueness gives injectivity of $P\to M(D(f))$.
2. Fix $f=f_i$ and write $u$ for the chosen generator on $D(f)$ and
   $b$ for its coefficient functional. On each $D(f_j)$ one can clear
   denominators of the coordinate of $u$ and of the value of $b$ on
   the $j$-th generator. The second calculation gives an exponent
   working for **every** $y\in P$ by linearity. Take a common positive
   exponent $m$ across this finite cover. Gluing yields $x_i\in P$
   extending $f^m u$ and $e_i:P\to R$ extending $y\mapsto f^m b(y)$.
   Injectivity of scalar restriction proves linearity of $e_i$.
3. In `hom_qap_pair`, restriction to $D(f)$ gives
   $e_i(x_i)=f^{2m}$ and $e_i(y)x_i=e_i(x_i)y$. Both identities hold
   already over $W$ by injectivity. The exponents may depend on $i$.
   The powers still define the same cover, so they generate the unit
   ideal. Rescaling the functionals by coefficients of a partition of
   unity gives $\sum_i e_i(x_i)=1$ and $\sum_i e_i(y)x_i=y$
   (`hom_qap_data`).
4. The second formula splits a finite free presentation.
   `hom_qap_sections` proves finite generation, projectivity, and a
   linear equivalence $P\otimes_R P^\vee\simeq R$. The equivalence in
   `hom_qap_tensor` is evaluation with inverse sending $1$ to
   $\sum_i x_i\otimes e_i$. To verify the inverse on pure tensors,
   `hom_qap_swap` proves $\lambda(y)z=\lambda(z)y$ for every
   $\lambda\in P^\vee$ by first multiplying by each $e_i(x_i)^2$.

## Freeness and reconstruction

For $W=U_i$ the structure ring is isomorphic to the chart ring of
#69, a domain. [The algebra argument of #67](IpadHomQuadricPicardComparison.md)
applies `hom_qpi_frame` to the equivalence just proved, using
`hom_qpg_chart_trivial` for the polynomial chart in its rational
function field. Thus `hom_qap_chart` also gives $R\simeq P$.
No external Quillen–Suslin or Picard triviality assumption is needed.

For **any** basis $a:R\simeq P$, the section $a(1)$ has unit coefficient
in each frame on $D(f_i)$. Indeed the extension of $f_i^m u_i$ is an
$R$-multiple of $a(1)$ and $f_i$ is invertible there. Over any
$V\subseteq W$, the map $r\mapsto r\,a(1)|_V$ is therefore bijective
locally. Its unique local inverse values glue in the structure sheaf.
`homQapRestrict` gives the resulting linear equivalence on $V$, and
`hom_qap_restrict` proves compatibility with further restriction. No
affineness of $V$ is required.

For each standard chart $W$ we also compare with Mathlib's associated
sheaf of the actual module of sections. Let $j:\operatorname{Spec}R\to X$ be the
canonical immersion with image $W$. For every open $T$ in this spectrum,
`hom_qap_reconstruct` gives
$\widetilde P(T)\simeq M(j(T))$, additive and linear via the inverse
of the structure ring isomorphism of $j$. The maps commute with
restrictions and carry `ModuleCat.Tilde.toOpen` of any $s\in P$ to
$s|_{j(T)}$. This uses the associated sheaf comparison for a free
module from [#76](IpadHomQuadricGlobalCanonical.md), after proving the
existence of frames.

## Tensor products and generators

For any two sheaves $M,N$ with the four frames, `homQatLine` realizes the
product of their transition systems. The pairing `homQatProd` multiplies
the two coordinates after restriction to each chart. Theorem
`hom_qat_tensor` proves the sheaf universal property. For **every** module
sheaf $Q$, any bilinear pairing on all opens commuting with restriction
factors uniquely through a sheaf morphism to $Q$. On chart subopens every
section of the product is a pure product. This forces the local maps to
agree on overlaps. The sheaf condition glues their values on arbitrary
opens and yields the required natural linear map. The argument does not
assume that taking global sections commutes with tensor products.

Using the affine step, `homQatGroup` transports the group law of #77 to
the intrinsic quotient. Theorems `hom_qat_exists` and `hom_qat_mul`
identify the result with tensor product. Any other universal tensor
object is isomorphic by `hom_qat_unique` and has this same class.
The group equivalence `homQatDegree` has underlying function
`homQgpIntrinsicDegree`. By `hom_qat_degrees` and `hom_qat_basis`,
the diagonal and first tautological row of #77 have bidegrees
$(1,1)$ and $(-1,0)$ and generate freely.

The reciprocal system gives a dual line. In the two frames,
`hom_qat_eval` identifies the pairing with multiplication, and
`hom_qat_inverse_tensor` exhibits Mathlib's actual
`SheafOfModules.unit` as the tensor product via this pairing.
`hom_qat_one` and `hom_qat_inverse` compute the corresponding classes.
These are direct proofs in the category of module sheaves. No general
monoidal structure or internal Hom functor for that category is
constructed, and comparison with a separate such API would still
require its universal property.

## Scope and inputs

The calculation concerns the actual product scheme over a field and
the two transition systems specified in #77. It does not compute the
Picard group of the open orbit, identify an independently constructed
diagonal ideal sheaf with that transition system, or prove the general
manuscript [Proposition 1.1](https://arxiv.org/pdf/2612.37749v1#page=13).

* The iPad tip at claim and [#76](../Manin/HomQuadricGlobalCanonical.lean)
  are `750485ac5d88d2f45a8b47114d3aafcaf6977c5d`.
  [#77](../Manin/HomQuadricGlobalPicard.lean) is pinned at
  `87d8f38e14b5e42f984b235660e542484c936a09` and
  [#69](../Manin/HomQuadricProductSchemeIso.lean) at
  `9811450438295f4f081044d065f5026ed8029ab7`.
* Bootstrap is `3adcc6d0cb74d91f33758028117ea77d579edca9`, Lean
  4.19.0 (`6caaee842e94`) and Mathlib
  `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The principal open
  arguments use [AffineScheme.lean][affine] and [unique gluing][glue].
  The associated sheaf uses [Tilde.lean][tilde].
* Targeted checks are recorded on the issue. Bootstrap owns the shared
  imports and dependency register. No full project build was run.

[affine]: https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/AlgebraicGeometry/AffineScheme.lean
[glue]: https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Topology/Sheaves/SheafCondition/UniqueGluing.lean
[tilde]: https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/AlgebraicGeometry/Modules/Tilde.lean
