# The integral model and local measures for upper unitriangular groups

[Issue #90](https://github.com/rtakloo/formalization/issues/90) ·
[Lean module](../Manin/LayerUTNIntegralLocal.lean) ·
[Manuscript v1, §5, Lemma 5.1 and (5.2)](https://arxiv.org/pdf/2612.37749v1#page=33)

**The matrix model, compact open subgroup, filtration, congruence indices
and Haar normalization work at every finite place.** For the particular
entry character in [#85](IpadLayerUTNContraction.md), the contraction
uses only the exclusion of primes supporting the different. The comparison
of the entire log lattice uses a second finite exclusion for factorials.
Neither exclusion depends on the representation or the averaging law.

## One matrix model

Write $B_d(A)$ for matrices over a commutative ring $A$ supported on
$j-i\ge d$, with row and column indices starting at zero. We use

$$
 H_p(A)=1+B_{p+1}(A),\qquad U(A)=H_0(A).
$$

* `layerUnGroup n A p` is an actual subgroup of matrix units. The
  finite geometric sum computes the inverse. `layerUnBase` applies any
  ring homomorphism entrywise, including reduction to nonreduced rings.
  `layerUn_global` shows that the maps from $U(\mathcal O_K)$ to
  $U(K_v)$ through $U(K)$ and through $U(\mathcal O_v)$ agree.
* `layerUn_group_series` gives the lower central series at every index
  over **any** such ring. It extends the band argument of
  [#79](IpadLayerUnitriangularGeneral.md) to rings. Products raise the
  band index additively. Successive commutators with elementary matrices
  give the required transvections. In lifting an additive decomposition
  of a band matrix to a group product, the error belongs to a strictly
  deeper band. Descending induction therefore gives equality.
* For a subring $O$ of a field $F$, `layerUn_range` and
  `layerUnSubEquiv` identify $U(O)$ with the entrywise integral subgroup
  `layerUTNO n O` inside $U(F)$. `layerUnSub_series` computes the
  intrinsic series of this subgroup as the condition $g-1\in B_{p+1}(F)$.
  In particular this identifies the subgroup used by #85 at $O=\mathcal O_v$.

This is a construction on ring points. No representability theorem or
comparison with an abstract algebraic group is used.

## Topology and congruences

Let $D_p=\{(i,j):0\le i,j<n,\ i+p+1\le j\}$. The coordinate map
sends $g$ to the entries of $g-1$ on $D_p$. The inverse fills the allowed
positions and adds the identity. These are the usual root parameters.
Indeed, ordering the elementary factors by decreasing row makes every
cross product of the corresponding matrix units zero. This last
observation explains the coordinates, while Lean constructs them directly
by matrix entries.

`layerUnHomeo` proves $H_p(A)\simeq A^{D_p}$ as topological spaces for
any topological commutative ring. Matrix units carry the topology induced
by recording a matrix and its inverse. The finite geometric sum proves
continuity of the inverse component as a function of the entries.
`layerUnPlaceHomeo` and `layerUnPlaceHomeo_apply` give precisely the
entry map for the actual subgroup `layerUTNSubgroup n v`, with the
product of additive integer lattices as target. Compactness follows
from `place_integer_compact`. Openness in $U(K_v)$ follows by testing
finitely many entries. The sets $g_{ij}-u\in\mathcal O_v$ in the estimate
are open as well (`layerUn_coset_open`).

For $I\subset A$ an ideal, `layerUnCong n p I` is the kernel of the
surjective reduction $H_p(A)\to H_p(A/I)$. By `layerUnCong_mem` it
consists exactly of matrices with $g-1$ entrywise in $I$. The root
coordinates commute with reduction. For $A=\mathcal O_v$, let
$C_{p,r}$ be this kernel for $I=\mathfrak m_v^r$, and write
$q_v=\operatorname{N}\mathfrak p_v$. For all $p,r\ge0$,

$$
 [H_p(\mathcal O_v):C_{p,r}]
   =(q_v^r)^{|D_p|},\qquad |D_p|=\binom{\max(n-p,0)}2 .
$$

`layerUn_digit` splits off a residue digit using arbitrary sections
and cancellation of a nonzero uniformizer. Induction gives the residue
cardinality at every depth including zero. `layerUn_place_index` combines
this with the group quotient and `layerUn_root_card` counts the roots
by replacing column $j$ by $j-p$. Empty bands have index one.

## Which measure has mass one

For the Borel structure, `layerUn_haar` constructs a left Haar measure
on $U(K_v)$ normalized by the compact open subgroup $U(\mathcal O_v)$.
The **restriction** to that subgroup is a probability on the ambient
space. The construction of local compactness uses the same compact
neighborhood of the identity.

Separately, `layerUn_place_mass` constructs Haar probability $\nu_p$
on each compact $H_p(\mathcal O_v)$ simultaneously at all depths $r$ with

$$
 (q_v^r)^{\binom{\max(n-p,0)}2}\,\nu_p(C_{p,r})=1.
$$

The congruence condition is closed since the ideal is a compact image
under multiplication by a uniformizer power. The finite coset partition
then has equal masses by left translation (`layerUn_index_mass`).
This computation is intrinsic to each band. Transport of a product
measure through the coordinate homeomorphism is outside the result.

In [v1, §2, p. 19](https://arxiv.org/pdf/2612.37749v1#page=19)
the trace character gives each additive integer lattice self-dual mass
$\operatorname{N}(\mathfrak d_v)^{-1/2}$. Section 5, p. 33 takes the
product in exponential coordinates. This factor is one off the different
and can differ from one at a ramified place. Identifying the manuscript
measure with a pushforward in those coordinates and tracking that factor
at exceptional places remain separate from the compact-open normalization.

## Exponential and logarithm

`layerUn_exp_base` and `layerUn_log_base` compare the field maps in
#79 under any characteristic-zero extension $F/K$. The image of
$\exp a$ is the value of the extended exponential line at $1$, and
the tensor logarithm of the image of $g$ is $1\otimes\log g$.

For $O\subset F$, `LayerUnDen n O` asks for $(i!)^{-1}\in O$ for
$0\le i<n$. Under this condition, `layerUn_exp_mem` uses the truncated
exponential. `layerUn_log_iff` proves that $g$ is integral exactly
when every entry of $\log g$ is integral. For the forward implication,
put $y_0=0$ and $y_{k+1}=g-\exp(y_k)+y_k$. The approximation theorem
of #79 puts $\log g-y_k$ in $B_{k+1}$. Thus each iterate is strictly
upper triangular, remains integral, and gives the log by step $n$.
The converse uses $\exp(\log g)=g$.

`layerUnBad K n` is the union of the support of the different and
the places where some one of these reciprocal factorials is nonintegral.
`layerUn_bad_finite` uses the finite support of coefficient denominators
and the different. Outside this set, `layerUn_completed_log` reads off
the integral lattice by evaluating all scalar-extended entry functionals
on the completed tensor logarithm of #79.

## Local input to #85

For every $v$ with $\mathfrak D_{K/\mathbb Q}\not\subseteq\mathfrak p_v$,
choose $j=i+1$ and $l=j+p+1<n$. The direction is $E_{jl}$ and the
character entry is $(i,l)$. `layerUn_apply` specializes
`layerUTN_entry_contraction` without a factorial hypothesis. Its
representation assumptions are exactly a unitary action $R$ on a
complex Hilbert space, a vector $\Phi$ fixed by the image of the
integral model, and the eigenrelation
$R(z)\Phi=\theta_v(z_{il})\Phi$ for every $z$ with
$z-1\in B_{p+2}(K_v)$. For **any** probability $\mu$ with integrable
orbit map it gives

$$
 \left\|\int R(g)\Phi\,d\mu(g)\right\|^2
 \le \|\Phi\|^2\sup_{u\in K_v}\mu\{g:g_{ij}-u\in\mathcal O_v\}.
$$

The sets are Borel for the stated topology. With arbitrary measurable
structure, #85 uses the real value of outer measure. The estimate
permits averaging laws distinct from the normalized restriction above.
Constructing the manuscript's adelic representation, proving its
invariance, eigenrelation and integrability, and treating general
unipotent groups remain outside this result.

## Reproducibility

| Input | Revision |
|---|---|
| [#79](../Manin/LayerUnitriangularGeneral.lean) | `117ea6b141f492ef38bb0ea40287a9a95711d53c` |
| [#85](../Manin/LayerUTNContraction.lean) and iPad tip at claim | `be03b6621c9d96882295b3608b344357ccd4d605` |
| Bootstrap | `eca77ac814b8266a9284d2ebc764dfd171db724c` |
| Lean | `4.19.0` |
| Mathlib | `c44e0c8ee63ca166450922a373c7409c5d26b00b` |

The issue is the handoff point for the direct Lean checks, independent
review and bootstrap integration request. Shared imports and register
entries remain with bootstrap.
