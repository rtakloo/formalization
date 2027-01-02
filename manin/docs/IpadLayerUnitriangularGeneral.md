# The higher local layer for every upper unitriangular group

[Issue #79](https://github.com/rtakloo/formalization/issues/79) ·
[Lean module](../Manin/LayerUnitriangularGeneral.lean) ·
[v1, §5, pp. 33–34, Lemma 5.1](https://arxiv.org/pdf/2612.37749v1#page=33)

For $N=\mathrm{UT}_n$ over a number field $K$, `layerUTN_standard`
takes any rational direction $a$ in Lie lower central level $p$.
At cofinitely many finite places it gives `LocalLayer` for the local
trace character, the entrywise integral subgroup and the actual group
lower central level $p+1$. The manuscript's higher-layer parameter is
$k=p+2$. The construction works for every finite $n$, in particular
$n\ge 3$. No assumption about an adelic representation enters.

## Matrices and exact depths

Let $B_d$ consist of matrices supported where $j-i\ge d$, with
$i,j\in\{0,\ldots,n-1\}$. Then $B_p B_q\subseteq B_{p+q}$ and $B_n=0$.
`LayerUTN` is the subgroup of invertible matrices with $g-1\in B_1$.
Every $1+x$ with $x\in B_1$ is such a unit by nilpotence.
Inversion is the finite geometric sum in $1-g$, so entrywise membership
in any subring gives a subgroup. In particular this construction does
not require the local integer ring to be a field algebra.

The Lie algebra `layerUTNLie` is the subalgebra $B_1$ with bracket
$xy-yx$. The two lower central series start at level zero with the
whole group or algebra. The following equalities hold over any field.

| Lean result | Level $p$ |
| --- | --- |
| `layerUTN_lie_series` | $B_{p+1}$ |
| `layerUTN_group_series` | $1+B_{p+1}$ |

The upper inclusions follow from the multiplication rule. For the
reverse inclusions the proofs generate matrix units by brackets
and transvections by group commutators. In the group, addition of two
entries in $B_q$ differs from multiplication by an error in $B_{2q}$.
Descending induction from $B_n=0$ corrects this error inside the
required subgroup. The first trivial level is $n-1$ for $n\ge 1$.
`layerUTN_lie_depth` proves the exact criterion $n\le p+1$,
and `layerUTN_group_depth` gives it in characteristic zero via the logarithm.

## Why the quadratic correction suffices

Work now over a characteristic-zero field. Use the finite exponential
$E(x)=\sum_{m<n}x^m/m!$ on $B_1$. For $x-y\in B_d$,
$$
 E(x)-E(y)-(x-y)\in B_{d+1}.
$$
`layerBand_exp_diff` proves this termwise. It gives injectivity by
successive improvement of $d$. To solve $E(x)=g$, start at zero and
replace $x$ by $x+g-E(x)$, gaining one band at each step. The inverse
of the resulting bijection defines the logarithm. This avoids assuming
a formal power series identity for logarithms. The identities
$\log(E(x))=x$, $E(\log g)=g$ and $\log(g^{-1})=-\log g$ hold exactly.

The inverse also has a single rational polynomial in the matrix $g-1$.
With $A_0(X)=0$, set
$$
 A_{j+1}(X)=X+1-E(A_j(X))+A_j(X),\qquad
 L_n(X)=A_n(X)\bmod X^n.
$$
The approximation error at step $j$ belongs to $B_{j+1}$.
Since $(g-1)^n=0$, reducing modulo $X^n$ preserves evaluation.
For $n>0$ the resulting degree is strictly below $n$.
`layerUTN_poly_log` and `layerUTN_finite_bch` prove
$L_n(g-1)=\log g$ and the full matrix identity
$\log(E(x)E(y))=L_n(E(x)E(y)-1)$. This gives a finite polynomial
without requiring an expansion in nested Lie brackets.

For $x=\log g$ and $y=\log h$, set $D(A)=xA+Ay$. The two multiplication
operators commute and their $n$th powers vanish. Thus $\exp(D)(1)=E(x)E(y)$
by Mathlib's commuting nilpotent exponential theorem.
`layerLR_product` uses the safe cutoff $2n+3$ for this operator sum.
The first-order term is $x+y$. The second power gives
$D^2(1)=(x+y)^2+[x,y]$. If $[x,y]\in B_d$, then for every $m\ge 3$
the difference $D^m(1)-(x+y)^m$ lies in $B_{d+1}$ by
`layerLR_tail`. Consequently for $d=p+2$ the BCH identity needed here is
$$
 \log(gh)\equiv x+y+\tfrac12[x,y]\pmod{B_{p+3}}.
$$
`layerUTN_bch` uses filtration reflection for the exponential to pass
to this congruence. The remainder can be nonzero when $n>3$.
The statement concerns exactly the truncation in `LayerBCH`, with
the bracket hypothesis explicit.

## One rational direction at all finite places

For an extension $F/K$, `layerUTNTransfer` sends a strictly upper
matrix $x$ over $F$ to $\sum_{i<j}x_{ij}\otimes E_{ij}$ in
$F\otimes_K\mathfrak{ut}_n(K)$. Extended coefficient functionals recover
all entries. The map is bijective, preserves the bracket and identifies
all Lie levels. Composing with the matrix logarithm gives the local
logarithm in exactly the tensor product required by the existing criterion.
`layerUTN_log_series` identifies each matrix Lie level with its group
counterpart.

Write $a$ for the fixed rational direction, $F=K_v$ and
$h_v(t)=E(ta)$. The actual $(i,j)$ matrix entry of this line is the
evaluation of the single polynomial
$$
 P_{ij}(X)=\sum_{m=0}^{n-1}\frac{(a^m)_{ij}}{m!}X^m\in K[X].
$$
The $n^2$ polynomials include the diagonal and the lower zero entries.
Characteristic zero makes every factorial invertible in $K$ and $K_v$,
even at residue characteristics dividing one of the factorials.
Integral coefficients can fail at a finite set depending on $K,n,a$.
The exceptional set is independent of $t$. The zero direction gives
the identity matrix for every parameter.

For $a\ne 0$, `layerUTN_integral_iff` proves the stronger equivalence
$$
 h_v(t)\in\mathrm{UT}_n(\mathcal O_v)
 \quad\Longleftrightarrow\quad t\in\mathcal O_v
$$
outside one finite set. Choose a nonzero coefficient on the shallowest
nonzero superdiagonal of $a$. Its entry in the exponential is exactly
$t a_{ij}$, since higher powers lie in deeper bands. Removing also the
denominators of $a_{ij}^{-1}$ proves the converse.

| Input to [the local criterion](../Manin/LayerPlaces.lean) | Checked result |
| --- | --- |
| `hb` | `layerUTN_hb` gives the half-bracket term for each local logarithm. |
| `hi` | `layerUTN_hi` sends inversion to negation. |
| `hh` | `layerUTN_hh` gives $t\cdot(1\otimes a)$, and `layerUTN_line_add` proves the one-parameter group law. |
| `hpoly` | `layerUTN_hpoly` gives the rational matrix polynomials at every place. |
| `hU` | `layerUTN_hU` uses actual entrywise membership at every place. |

The application uses [#74](IpadLayerConductorApplication.md)'s
`layer_trace_localLayer`, which supplies the conductor and different
comparisons to `cofinite_localLayer`. Its set of good places can be
intersected with the set above. The direction need only belong to
the indicated rational Lie level. Detection by a particular nonzero
functional, realization of the adelic representation and the full
averaging estimate in Lemma 5.1 remain separate. No assertion about
all unipotent groups follows from the calculation for this family.

## Source pins and verification

* [#75](IpadLayerUnitriangularInstance.md) at
  `de13634098a4b996e0d4e01b4286f0d644ca30e9` gives the preceding
  three-dimensional example. This proof uses matrices in variable size
  directly.
* The arithmetic input [#74](../Manin/LayerConductorApplication.lean)
  is pinned at `8bbb4a5d7836f7a1b68e8e6bf8a0d9c66d9ac0ad`. Its 18 project
  sources, counting that module itself, agree between the iPad base
  `52ede03844cb00373af42678714503a2b72e75b8` and bootstrap
  `767b000ce8bc3418ea12bdcb85d3fd5a87032d2a`.
* Lean 4.19.0, commit `6caaee842e94`, and Mathlib
  `c44e0c8ee63ca166450922a373c7409c5d26b00b` supply the matrix,
  Lie, tensor and [nilpotent exponential](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/RingTheory/Nilpotent/Exp.lean)
  APIs. The issue report records the module checks. Shared import and
  register integration remain with bootstrap.
