# Joint contact boxes and passage to the limit

Issue 27 · [arithmetic 16c37a40c67d6ec9b07437261305abff54c94497](https://github.com/rtakloo/formalization/tree/16c37a40c67d6ec9b07437261305abff54c94497/manin/Manin)
· [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1#page=130),
§20 pp. 94–96 and §35 pp. 130–131.

**Finding.** A95 derives the absolute complementary bound from a measured
splitting and cell identities. A96 passes the finite estimate through two
supplied limits and gives a separate uniform cutoff lemma. The arithmetic
integrals, their convergence and (35.1) remain to be identified or proved.
No manuscript correction found. This extends the [local](IpadContactVariationAudit.md)
and [finite](IpadContactExpansionAudit.md) audits without changing their
one-prime constants.

## UnitaryContactBox.lean

**One constant for simultaneous insertion (20–57).** Enumerate the good
place reference masses by $r_n>0$, allowing unused indices of value one.
Require $\sum_n|r_n-1|<\infty$ and pairwise disjoint finite sets $P_p$
grouping the places. For any subset $D$ of a finite prime set the source
derives
$$
 c_0=\exp(-\sum_n|\log r_n|)\le\prod_{p\in D}\prod_{n\in P_p} r_n.
$$
The lemma reference_log_summable in ReferenceTail.lean
supplies log summability. Disjointness converts the product to one over
a finite union. The lower bound is positive and at most one, including
the empty case. Match $r_n$ to (3.2) p. 22, group to the actual $k_p$
on p. 94 and use the same enumeration or a common majorant throughout.
A positive lower bound on individual factors alone would not suffice.

The second theorem treats a whole changed block as one factor. Given a
measurable product equivalence, product measure identity, additive height
$a_D(w)+b_D(z)$, zero $a_D$ on $L_D$, mass at least $c_0$ there and
finite uniform mass bound $M_0$ on all translates of a closed ball of
radius $s$, insert $L_D$ without changing radius. The complementary ball
has mass at most $M_0/c_0$ by deleted_ball_bound in DeletePlace.lean.
Supply the full bound using (3.1) p. 21 and a containing box. This is
the argument of (3.6) pp. 26–27 applied jointly. Iterating a one-place
estimate with a constant cost at each deletion would lose uniformity.

**Scalar placement (67–109).** The theorem assumes $\nu=\rho\,\omega$
for finite nonnegative $\rho$ and, for every $D$, a measurable equivalence
$e_D$ with $(e_D)_*\omega=\mu_D\otimes\eta_D$ and s-finite $\eta_D$.
It derives
$$
 (e_D)_*\nu=\mu_D\otimes\tau_D,\qquad \tau_D=\rho\,\eta_D.
$$
The exact unscaled identity $\mu_D(L_D)=\prod_{p\in D}\prod_{n\in P_p}r_n$
is an input. The global scalar appears once on the complement. In (2.3)
p. 20 it is $\rho_{P_U}$, equal to one for the stated group product
because $P_U\otimes\mathbb Q=0$. Thus (2.4) gives $H^{-1}dg$.
Keep this separate from the compactification measure (2.2) with
$\rho_{P_X}$ and the quotient probability $dg/\tau(G)$ on p. 94.

**What the cell premise costs (81–150).** For every $D$, even empty,
let $x$ be changed tags, $y$ unchanged tags, and $w$ an actual changed
point with probability law $Q_{D,x}$. With $m_p$ original masses, the
assumed htest is
$$
 \left(\prod_{p\in F\setminus D}m_p(y_p)\right)f(x,y)
 =
 \int\!\left[\int_{E_{D,y}\cap b_D^{-1}\overline B(t-a_D(w),s)}
 g_D(w,z)\,d\tau_D(z)\right]dQ_{D,x}(w).
$$
The assignment is recombined in the original prime order. No changed
mass multiplies this conditional average. The theorem requires nonnegative
original masses, measurable $b_D$, measurable pairwise disjoint cells,
probability laws, $|g_D|\le C_0$ with $C_0\ge0$, and integrability of
the inner integral as a function of $w$ (hint). It does not construct
the laws, require a covering by the cells, or independently certify
joint measurability of the actual test. The application should establish
measurability and integrability before identifying the iterated integrals.

For each $w$ the disjoint intersections fit in one shifted ball. Summing
their absolute integral bounds **before** averaging and using the triangle
inequality gives UnitaryContactBox with
$M=C_0(M_0/c_0)_{\rm toReal}$ in the extended-mass convention. Use one
such real bound for all stages and parameters. The scalar is already
included in $M_0$.

To realize htest, disintegrate the original product over the actual tags.
Keep normalized restrictions on the integral and contact pieces, with
the same image on right cosets under replacement. Page 94 allows unequal
weights and partial coset intersections. Use the actual omitted distribution
with its varying shift in the original integral. Zero unchanged mass forces
zero on the right. On a changed null tag choose a probability version and
compatible test values satisfying htest for all splits, without dividing by
zero. An arbitrary zero extension of $f$ alone need not satisfy this
stronger premise. Check compatibility of all these representations with
the **same** tuple test, level, quotient projection, exceptional coordinates
and translations. The theorem requires no independence of the quotient
observable itself.

## UnitaryContactExhaustion.lean

* **Fixed cutoff (35–67).** For $R$ fixed, $F_n$ need only consist of
  primes above $R$. No nesting or coverage follows. The local types and
  masses are fixed across stages. The common test $f_{i,n}$ can depend
  on external parameter $i$ and stage. The cardinality, mass estimates
  and nonnegativity are required for **all** primes above $R$. The box
  bound is assumed for all $i,n$. Supply it using the preceding theorem.
* **Two independent premises.** For each $i$, horig requires convergence
  of the finite original evaluations and hrepl convergence of the replaced
  evaluations along the same stages to their respective complex values.
  The proof takes the norm of the difference and passes its uniform
  inequality to the limit. No uniform exhaustion rate is needed. Calling
  an arbitrary sequence an exhaustion cannot establish either premise.
* **Actual exhaustion.** At fixed truncations and center, take increasing
  finite sets covering exactly the primes outside $S_{\mathbb Q}$. Require
  integral coordinates beyond the stage, retaining their product of
  $k_p$ and conditional integrals. For the original integral prove that
  these cylinders exhaust the restricted product with an integrable
  absolute box majorant. For the replacement identify the compatible
  conditional evaluations with the squarefree tuple sum, including
  $\prod_{p\notin S_{\mathbb Q}}k_p\prod_j(N\mathfrak d_j)^{-1}$
  and the shifted log norms (p. 130). At fixed compact exceptional data
  and bounded translated support the retained norm coordinates are
  bounded, giving a finite set of possible ideals once this description
  is established. With right-level invariance and the integral tail
  factors in place, the replaced sum then stabilizes once all relevant
  primes enter the stage. The file supplies neither cylinder identification.
* **Exceptional set.** Include bad, level, test-support and conductor
  primes and all primes through $R$. Take $R$ beyond the fixed exceptions
  or extend unused indices harmlessly by empty types, $k=1,o=0$.
  The numerical bound enlarges the source complement to all primes
  above $R$. This is valid domination, not permission to change an
  exceptional factor.
* **Uniform removal (15–29, 71–80).** Dominated convergence applies to
  the numerical prime tail only. With $c=E+d(C+D)$ in the earlier
  one-prime notation, the separate final theorem assumes for every $R,i$
  the error bound
  $M\exp(c\sum_{n\in\mathbb N}n^{-3/2})c\sum_{p>R,\ p\ {\rm prime}}p^{-3/2}$
  with fixed $M,c$ (Lean's zero term vanishes). It gives for each positive
  tolerance one eventual cutoff working for all $i$. If estimates start
  only beyond a fixed threshold, extend the two families equally below it
  or use the eventual version of the same argument. The conclusion controls
  their difference, not convergence of each family as the cutoff varies.

Page 131 takes $B\to\infty$ with truncations and mesh fixed, then sends
the mesh to zero and removes cutoffs. The preceding uniform error estimate
is compatible with that order. It cannot replace the fixed-cutoff
cancellation, finite-net uniformity, mesh approximation or other truncation
estimates. No exchange of these limits is required.

Separate readers checked the measure comparison and limiting argument.
This is a static audit of the pinned sources. The estimate uses v1's
volume and local inputs as premises and no additional external result.
No Lean execution or global asymptotic verification.
