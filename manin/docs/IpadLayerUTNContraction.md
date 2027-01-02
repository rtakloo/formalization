# The higher-layer contraction for upper unitriangular groups

[Issue #85](https://github.com/rtakloo/formalization/issues/85) ·
[Lean module](../Manin/LayerUTNContraction.lean) ·
[Manuscript v1, §5, pp. 33–34, (5.1), Lemma 5.1 and (5.2)](https://arxiv.org/pdf/2612.37749v1#page=33)

For any number field $K$, take $N=\mathrm{UT}_n$ with indices starting at zero.
For every higher layer $2\le k<n$, the $(0,k)$ matrix entry gives a
central-layer character. The corresponding coset test is simply
$f(g)=g_{01}$. **One exceptional set works for every size and level**
for this choice. The proof excludes only primes containing the different
of $K/\mathbb Q$. It makes no necessity claim for that exclusion in the
inequality.

## Indices and logarithms

Write $B_d$ for matrices supported where the column index exceeds the row
index by at least $d$. Both Lean series start at level zero with the whole
group or algebra. The series equalities in [#79](IpadLayerUnitriangularGeneral.md)
give the following translation with $k=p+2$.

| Role | Lean level | Lie space | Group |
|---|---|---|---|
| Direction $\xi$ | $p$ | $B_{p+1}$ | $N_{k-1}$ |
| Character on $Z$ | $p+1$ | $B_{p+2}$ | $N_k$ |
| Remainder killed by the functional | $p+2$ | $B_{p+3}$ | $N_{k+1}$ |

The exact range is $p+2<n$ by `layerUTN_entry_range`. At $p+2\ge n$
the middle Lie space is zero. The case $k=1$ of Lemma 5.1 uses a
different inequality.

* `layerUTN_log_onto` uses the finite exponential as a right inverse.
  For arbitrary $g,h$, the bracket of their logs belongs to Lie level 1.
  The BCH congruence of #79 at parameter zero puts the remainder after
  the half-bracket in level 2. Adding the half-bracket back puts
  $\log(gh)-\log g-\log h$ in level 1 by `layerUTN_log_defect`.
* For any extension $F/K$ of characteristic zero,
  `layerUTN_local_onto` and `layerUTN_local_defect` use the bijective
  transfer from $\mathfrak{ut}_n(F)$ to
  $F\otimes_K\mathfrak{ut}_n(K)$ and its compatibility with each Lie
  level. The extended entry functional gives the corresponding entry
  of the matrix logarithm by `layerUTN_local_entry`.
* `layerUTN_log_leading` compares $\exp(x)$ with $1+x$ in the first
  possible band for $x=\log g$. In particular for $z\in N_k$,
  $(\log z)_{i,i+k}=z_{i,i+k}$.

## Applying the family theorem

`layerUTN_cofinite` applies
[`cofinite_higher_contraction`](../Manin/CofiniteContraction.lean)
to the matrix group over $K$ and its completions. The general theorem
fixes a family of unitary representations before choosing the direction
and the set of good places. For each rational functional on the Lie
algebra that detects level $p+1$ and vanishes
on level $p+2$, it finds one rational $\xi$ at level $p$ before
discarding finitely many places. The functions in (5.2) are nonzero
and additive on $K$-points and at the good finite places.
The local function uses the scalar-extended functional and
$1\otimes\xi$. The group and analytic inputs in `LocalLayer` come
from `layerUTN_standard` of #79, which uses
[#74's conductor](IpadLayerConductorApplication.md). The finite set
here may depend on the chosen direction. The coordinate specialization
`layerUTN_cofinite_entry` supplies both functional conditions and writes
the local eigencharacter using the matrix entry of $z$ itself.

## An explicit choice and a uniform set of primes

For any $i$ with $l=i+p+2<n$, put $j=i+1$,
$\ell(X)=X_{il}$ and $\xi=E_{jl}$. Then $\ell(E_{il})=1$ and
$\ell(B_{p+3})=0$. The bracket formula is
$$
  \ell([X,\xi])=X_{ij},\qquad
  \ell([\log(\exp(E_{ij})),\xi])=1.
$$
These are `layerUTN_entry_bracket` and `layerUTN_entry_witness`.
By `layerUTN_entry_function`, (5.2) gives $g_{ij}$ over every
characteristic-zero extension. This is a polynomial in the matrix
entries over $K$. `layerUTN_entry_add` and `layerUTN_entry_nonzero`
prove the additive law and nonvanishing on field points.

Here the separating line is $h(t)=1+tE_{jl}$ since $E_{jl}^2=0$.
`layerUTN_entry_line_mem` gives its integrality over every subring
containing $t$, so no factorial or coordinate denominators enlarge
the exceptional set. At each prime away from the different, #74's
`layer_separation_iff` supplies the conductor test for the positive
finite trace character $\theta_v$. `layerUTN_entry_layer` combines
this with the BCH identities and identifies the logarithmic level
with the actual group series. Applying the single-place contraction
to this particular line fixes $f$ explicitly.

For any measurable structure on $N(K_v)$, a unitary representation
$R$ on a complex Hilbert space, and a vector $\Phi$ fixed by
$N(\mathcal O_v)$ with $R(z)\Phi=\theta_v(z_{il})\Phi$ for **all**
$z\in N_k(K_v)$, `layerUTN_entry_contraction` gives
$$
  \left\|\int R(g)\Phi\,d\mu(g)\right\|^2
   \le \|\Phi\|^2\sup_{u\in K_v}\mu\{g:g_{ij}-u\in\mathcal O_v\}
$$
for any probability measure $\mu$ with integrable orbit map. Lean
uses `μ.real` on these sets. In the absence of a measurability
assumption on the sets this is the real value of the outer measure.
`layerUTN_all_sizes` takes $i=0$ and quantifies over all sizes,
valid levels, spaces, representations, vectors and measures after
the cofinite restriction on $v$.

## Scope and verification

The polynomial formula and field-point identities do not construct a
group-scheme morphism in Lean. Realizing the manuscript's adelic
quotient, identifying (5.1) with the stated local character, and
verifying the representation, vector and integrability assumptions
for that application remain open. No Haar normalization or result for
arbitrary unipotent groups is asserted.

The input commits are [#79](../Manin/LayerUnitriangularGeneral.lean)
`117ea6b141f492ef38bb0ea40287a9a95711d53c`,
[#74](../Manin/LayerConductorApplication.lean)
`8bbb4a5d7836f7a1b68e8e6bf8a0d9c66d9ac0ad`,
iPad at claim `750485ac5d88d2f45a8b47114d3aafcaf6977c5d` and
bootstrap `3adcc6d0cb74d91f33758028117ea77d579edca9`.
The issue records direct checks under Lean 4.19.0 and Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`.
Shared library imports and registers remain with bootstrap.
