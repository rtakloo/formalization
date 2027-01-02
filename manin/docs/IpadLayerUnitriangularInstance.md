# A nonabelian local layer for the upper unitriangular group

[Issue #75](https://github.com/rtakloo/formalization/issues/75) ·
[Lean module](../Manin/LayerUnitriangularInstance.lean) ·
[Manuscript v1, §5, pp. 33–34, (5.1)–(5.2)](https://arxiv.org/pdf/2612.37749v1#page=33)

For the split group $N=\mathrm{UT}_3$ over a number field $K$,
`layerUT_cofinite` applies [`cofinite_localLayer`](../Manin/LayerPlaces.lean)
to an arbitrary rational direction $\xi$ in the specified lower
central level. This supplies the group and polynomial part of the higher
layer argument of Lemma 5.1. The construction uses only the indicated
matrices and the field operations. It needs no general exponential
correspondence for unipotent groups.

## The coordinates and the commutator

Write $g=(x,y,z)$ for
$$
  M(g)=\begin{pmatrix}1&x&z\\0&1&y\\0&0&1\end{pmatrix}.
$$
`layerUT_matrix_iff` and `layerUT_mat_injective` identify these triples
exactly with the indicated matrices. The group laws are
$$
 gh=(x+x',y+y',z+z'+xy'),\qquad
 g^{-1}=(-x,-y,xy-z).
$$
`layerUT_mat_mul` and `layerUT_mat_inverse` check ordinary matrix
multiplication and both inverse identities. For a subring $O$ of the
field, `layerUTIntegral O` is a subgroup. By `layerUT_integral_iff`
membership is equivalent to all nine entries belonging to $O$.
This works for $O=O_v$ without requiring $O_v$ to be a $K$-algebra.

Use $(a,b,c)$ for the strictly upper triangular matrix $A$ in the
same entry order. The Lie bracket equals $AB-BA$ and has coordinates
$(0,0,ab'-a'b)$. Over fields of characteristic zero the formulas
$$
  \exp(A)=1+A+A^2/2,\qquad
  \log M=(M-1)-(M-1)^2/2
$$
give inverse coordinates by adding $ab/2$ or subtracting $xy/2$ in
the third entry. `layerUT_log_mul` proves
$$
  \log(gh)=\log g+\log h+\tfrac12[\log g,\log h].
$$
In particular `layerUT_log_commutator` checks the **positive** sign
for $ghg^{-1}h^{-1}$. Its logarithm is exactly the bracket. For
$\xi=E_{23}$ and $\ell$ the $(1,3)$ entry, `layerUT_detects`
checks that (5.2) is the nonzero additive function $g\mapsto x$.

The group and Lie lower central series both start at level zero
with the whole object. Level one consists of the triples $(0,0,z)$.
Every such element occurs as a commutator or bracket. Level two is
trivial, and the two level-one groups are nontrivial over a field.
Thus the higher layer of interest in the manuscript is $k=2$, or
$n=0$ in [the Lean convention](SectionFive.md).

## One rational direction at all places

For a field extension $F/K$, `layerUTTensor K F` maps the three
local coordinates to the corresponding coefficients of
$E_{12},E_{23},E_{13}$ in $F\otimes_K\mathfrak n(K)$.
The three extended coordinate functionals recover the entries.
Pure tensors lie in the image, and the map preserves brackets.
Thus `layerUTLocalLog` is a bijection onto the required tensor
product. `layerUT_local_series` identifies the inverse images of
all the Lie lower central levels with the group levels.

Take $F=K_v$ for a finite place $v$ and write $\xi=(a,b,c)$.
The single line $h_v(t)=\exp(t\xi)$ has matrix coordinates
$$
 (ta,tb,tc+t^2ab/2).
$$
The coefficients are mapped from $K$. The polynomial identity
and log identity hold at every place, including places above $2$.
For fixed $\xi$, `layerUT_coefficients` excludes finitely many
places using the support of each polynomial and the denominators
of its coefficients. `layerUT_integral_line` gives membership in
$N(O_v)$ for **every** integral parameter outside a finite set.
The integrality assertion need not include places above $2$.

| Input of `cofinite_localLayer` | Proof in this example |
| --- | --- |
| `hb` | `layerUT_hb` takes $1/2$ with zero BCH remainder. |
| `hi` | `layerUT_hi` sends inversion to negation. |
| `hh` | `layerUT_hh` gives $t\cdot(1\otimes\xi)$ in the tensor product. |
| `hpoly` | `layerUT_hpoly` evaluates the same three rational polynomials everywhere. |
| `hU` | `layerUT_hU` uses the actual integral subgroup. |

## Scope and verification

`layerUT_cofinite` keeps the two arithmetic arguments explicit.
`layerUT_standard` supplies `layer_htate` from [#71](IpadLayerTateAnnihilator.md)
at `a100104459dfe91e308f4487005fcc14261e036e` and `layer_hdiff` from
[#70](IpadLayerDifferentCompletion.md) at
`cafe983e95a4d8fe64f9ca3cc0dacb5877d46204`. Its next central subgroup
is the actual group lower central series. The only direction hypothesis
is membership of $\xi$ in the rational Lie level $n$. Neither the adelic
representation nor the integral inequality for arbitrary unipotent
groups is constructed here.

At claim time the iPad revision was
`9811450438295f4f081044d065f5026ed8029ab7` and the bootstrap
dependency overlay was pinned to
`ddcdc75b7f460000bef9cd99ad6546095fc1422d`. The target is Lean 4.19.0
with Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Verification
is specific to this module. Shared integration and a full project
build remain separate.
