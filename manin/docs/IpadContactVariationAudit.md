# First-contact mass and the box estimate (issue 19)

[Manuscript v1](https://arxiv.org/pdf/2612.37749v1), pp. 94–96 and 130–131.
The exponents agree. Clarify that the replacement changes **unnormalized** masses
and keeps conditional laws. Neither a change of leading constant nor an erratum
is indicated by this comparison.

## From residue tubes to (20.1)

Use the group case and good models of Lemma 3.2 (pp. 22–24), after all fixed
shrinkings and exclusions, including ramification, level and conductors.
On p. 94 the finite character group $P_U$ gives local convergence factor 1,
so $d\omega_{H,v}=d\nu_v=H_v^{-1}dg_v$. The quotient probability
$dy=dg/\tau(G)$ is separate. For a rational prime take the product over
$v\mid p$. The integral block $K_p$ has shift zero and actual mass
$k_p=1+O(p^{-2})$ by (3.2) and boundedly many places. The unit reference
coefficient of (3.3) absorbs an error and cannot replace this exact atom.

* Index $T_p$ by $(j,\mathfrak p)$ with $\mathfrak p$ in $F_j$ of absolute
  norm $p$, hence above a place with $q_v=p$. These label fixed geometric
  components. Count repeated fields separately. Thus $n_p=|T_p|\le
  \sum_j[F_j:\mathbb Q]$. A retained point meets just that component
  transversally with normal order one, integral elsewhere above $p$.
  The good metric gives $H_p=p^{\kappa_j}$ and $u_p=(\log p)e_j$.
* For $n=\dim G$, count the smooth open of the fixed branch over the residue
  field of size $q$. Use [Ghorpade–Lachaud, corrected arXiv:0808.2169v1](https://arxiv.org/pdf/0808.2169v1),
  Thm. 11.1 p. 35. For a geometrically integral projective closure of dimension
  $r=n-1$, degree $b$, in $\mathbb P^N$ with $m$ equations of maximum degree
  $\delta$, the error from $\pi_r=1+q+\cdots+q^r$ is bounded by
  $(b-1)(b-2)q^{r-1/2}+9\,2^m(m\delta+3)^{N+1}q^{r-1}$.
  Prop. 12.1 p. 38 bounds deleted projective sets by degree times
  $\pi_{r-1}$ (sum degrees across components). Spread out finitely many
  presentations, preserving geometric integrality, dimension and bounds on
  closures and deletions off bad places. Degree language alone does not supply
  those presentations. This gives $q^r+O(q^{r-1/2})$ on the open. In dimension
  zero the fixed geometrically integral branch is a point. This check uses
  [32] directly, without relying on a separate reading of [48].
* For lifting see the live, unpaginated Stacks Project [Lemma 29.37.21](https://stacks.math.columbia.edu/tag/054L)
  and [Theorem 41.15.1](https://stacks.math.columbia.edu/tag/025H).
  In smooth relative coordinates choose the normal equation first (its
  differential extends to a basis on the smooth Cartier locus, giving an
  étale chart by the Jacobian criterion). Base change along each lift of
  the coordinates modulo $\pi^a$. The specified residue section lifts
  uniquely through the nilpotent thickening by étaleness. Pass to the
  inverse limit on the affine chart by completeness. The unit Jacobian,
  good metric and volume-one integral coordinate convention give tube mass
  $q^{-n}$, a measure input beyond lifting. Of $q^n$ equal next digits,
  $(q-1)q^{n-1}$ give order one.
* Thus the mass per type including the other integral factors is
  $m_t=p^{-1}(1+O(p^{-1/2}))$. Higher order costs $O(p^{-2})$, as do
  codimension-two reductions, contacts with $q_v\ge p^2$ and two different
  contacting places by multiplication. Fixed extra deletions of lower
  dimension cost $O(1/p)$ **relative** within a type, hence $O(p^{-2})$
  absolute. Include any such discarded chart mass once in the omitted
  block $o$. The original total is $1+n_p/p+O(p^{-3/2})$.

## A93 and what the tags forget

Arithmetic cc01a4201f5d80b65fdf83fa12271c93c24b4e8f, Manin/UnitaryContactVariation.lean
(lines 15–57 under manin). In Option (Option T), none keeps $k$, some none
takes $o$ to zero, and some (some t) takes $m_t$ to $k/p$. New total
$k(1+n_p/p)$ need not equal the old total. With real $p\ge1$, finite
$|T|\le d$, nonnegative $C,D,E$, the **inputs** are
$|m_t-1/p|\le Cp^{-3/2}$, $|k-1|\le Dp^{-2}$ and $|o|\le Ep^{-2}$.
The conclusion is full mass variation, without a half,
$$
 |o|+\sum_t|m_t-k/p|\le [E+d(C+D)]p^{-3/2}.
$$
Indeed the reference perturbation per type is at most $Dp^{-3}$.
This algebra needs neither primality nor positivity of masses. It supplies
no geometric partition or evaluation map.

Disintegrate the original measure over these tags. Keep the same probability
kernel on each retained tag including the integral one. Constant height makes
the type restriction after normalization Haar restriction, whose image weights
on right cosets are intersection fractions (p. 94). Neither equal weights nor
saturation by cosets is required. Average the full test over omitted points
with their actual shifts before discarding that tag. Null tags need harmless
kernel choices, and retained types need positive mass after the cutoff.
Disjoint tags give the displayed variation on the partition with common
kernels. Pushforward can only decrease it, and height shifts alone can merge
different primes of the same field.

For (20.2)–(20.3) p. 95 one still needs the state and rational frame
$Y_{0,\rm fin}c_sK=g_{\rm fin}K$ modulo right $\Gamma_s$, with the inverse
in the archimedean coordinate. States need not have equal mass or agree with
the abelian quotient fibers. The character sum in (20.4) is the Brauer
indicator times $\beta(X)/s_G$. It is separate from mass replacement.
Use Lemma 20.1 (20.5) p. 96 pointwise with uniformizer sign
$\chi_v(g_v)=\chi_j(\mathfrak p)$ and final ray modulus. Together with fixed
exceptional data this identifies the quotient class from ray data. These
are manuscript inputs to transport the test, not consequences of A93.

## Section 35 and the separate A94 checkpoint

Verified arithmetic 237fab36d1aeb705500ff576bdbf062b9e8c87c7,
Manin/UnitaryContactExpansion.lean lines 20–59, 89–103, 113–117, 147–170.
For finite primes $F$ above cutoff $R$, use nonnegative original masses and
the same complex conditional tuple test $f$ on both sides. UnitaryContactBox
requires for **every** nonempty changed subset $J$ and fixed assignment $a$
$$
 \sum_b\left(\prod_{p\in F\setminus J}m_p(b_p)\right)|f(a,b)|\le M.
$$
Here $m_p$ includes all original tags. Bounding a signed average or just
bounding $f$ misses the absolute complementary mass. Expanding in signed
differences gives $M(\prod_{p\in F}(1+r_p)-1)$ with local variations $r_p$.
For $c=E+d(C+D)$ the resulting bound is
$M\exp(c\sum_{n\in\mathbb N}n^{-3/2})c\sum_{p>R,\ p\ {\rm prime}}p^{-3/2}$
(Lean's zero term vanishes).

To justify the premise on p. 130, take absolute values inside conditional
integration, fix actual changed points, translate the box center by their
shifts and insert zero-shift integral blocks in those slots. Apply (3.1)
p. 21 and Cor. 3.4 (3.6) pp. 26–27 to the original measure. Divide by
$\prod_{p\in J}k_p$, uniformly bounded below by summable deviations after
cutoff. Average back over the fixed tags. Uniformity in the center, stage
and changed set is essential. Exhaust by integral tails retaining their
reference factors, justify measurability, product integration and convergence
for both measures using absolute domination on translated support.
Only then does one obtain the squarefree tuples with one choice per rational
prime, $u=u_*+(\log N\mathfrak d_j)_j$ and weight
$\prod_{p\notin S_{\mathbb Q}}k_p\prod_j(N\mathfrak d_j)^{-1}$.
These measure and limit steps remain formalization obligations.

Separate readings covered the two finite estimates and the point-count/lift
comparison respectively. Source inspection only. No Lean build or proof check.
