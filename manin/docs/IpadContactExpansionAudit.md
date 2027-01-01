# A94 and the finite replacement in Proposition 35.1

Issue 21. [Arithmetic 237fab36d1aeb705500ff576bdbf062b9e8c87c7](https://github.com/rtakloo/formalization/blob/237fab36d1aeb705500ff576bdbf062b9e8c87c7/manin/Manin/UnitaryContactExpansion.lean)
against [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1#page=130),
(20.1) p. 94 and the first paragraph of the proof on p. 130.
The finite argument agrees. The last theorem uses a potentially larger
prime tail. The preceding product bound recovers the paper's indexing.

## What changes from issue 19

The [A93 audit](IpadContactVariationAudit.md) gives the geometric input
and primary references for the one-prime estimates (corrected Ghorpade–Lachaud
[0808.2169v1](https://arxiv.org/pdf/0808.2169v1), Thm. 11.1 p. 35 and
Prop. 12.1 p. 38, Stacks [054L](https://stacks.math.columbia.edu/tag/054L)
and [025H](https://stacks.math.columbia.edu/tag/025H) for lifting).
A94 adds the expansion file and imports A93 unchanged. No further external
theorem is needed for the finite algebra. The theorem names below refer
to source statements and their proof terms. No build was run.

## Why the complements use the original measure

Lines 18–46 allow any finite set $F$ of naturals, finite dependent tag
types, real masses $m,n$ of either sign and one complex test $f$ on tuples.
Write $T(m)=\sum_x f(x)\prod_p m_p(x_p)$ and $\delta=n-m$.
Distributing $n=m+\delta$ in every slot gives unitary_contact_expansion,
$$
 T(n)-T(m)=\sum_{\emptyset\ne J\subseteq F}\sum_x f(x)
 \prod_{p\in J}\delta_p(x_p)\prod_{p\in F\setminus J}m_p(x_p).
$$
The empty term cancels even for $F=\emptyset$. For two primes the terms
are $\delta_1m_2,m_1\delta_2,\delta_1\delta_2$ inside the test.
A sequential telescope would instead need control of mixed complements.

Lines 50–85 split each tuple into changed tags $a$ and complementary tags
$b$. UnitaryContactBox requires for every nonempty $J$ and **every** $a$
$$
 \sum_b\prod_{p\notin J,\ p\in F}m_p(b_p)\,|f(a,b)|\le M.
$$
With $m\ge0$, triangle inequalities and this premise leave
$M\sum_a\prod_{p\in J}|\delta_p(a_p)|=M\prod_{p\in J}v_p$,
$v_p=\sum_x|\delta_p(x)|$ (unitary_contact_term_bound).
No sign condition on $n$ is needed here. With $M\ge0$ and $r_p\ge v_p$,
unitary_contact_product_bound (89–103) sums these bounds to
$M[\prod_F(1+r_p)-1]$. There is no half factor or separate product of
total original masses. For nonempty $F$, taking $J=F$ forces a pointwise
bound. A pointwise bound alone need not control the original complementary
mass, even for $f=1$.

## Constants and exceptional sets

In unitary_contact_replacement (147–170), the assumptions are primes
$p>R$, at most $d$ types per prime, nonnegative original masses and
$M,C,D,E\ge0$, the box premise and the following local inputs.

| Tag | Signed change | Assumed bound |
|---|---|---|
| none, integral zero shift | $0$ | $\lvert k_p-1\rvert\le Dp^{-2}$ |
| some none, omitted | $-o_p$ | $\lvert o_p\rvert\le Ep^{-2}$ |
| some (some t), retained | $k_p/p-m_{pt}$ | $\lvert m_{pt}-p^{-1}\rvert\le Cp^{-3/2}$ |

The integral atom survives with mass $k_p$. A93 bounds the extra
reference perturbation by $Dp^{-3}$ per type. Reversing the absolute
difference in A93 gives $r_p=c p^{-3/2}$ with $c=E+d(C+D)$.
For $s=\sum_F r_p$, lines 105–143 use
$\prod_F(1+r_p)-1\le e^s-1\le e^s s$. With $U=\sum_{n\in\mathbb N}
n^{-3/2}$ (zero contributes zero in Lean), the final bound is
$$
 M e^{cU} c\sum_{p\ {\rm prime},\ p>R}p^{-3/2}.
$$
The exponential uses summability over naturals. Only the linear factor
uses the prime tail. For p. 130 impose $F\subseteq S_{\mathbb Q}^c$
among rational primes. Before enlarging the linear factor, use
$s\le c\sum_{p\notin S_{\mathbb Q}}p^{-3/2}$ instead. The final theorem's
prime condition alone allows exceptional primes above $R$.

## Application checklist and verdict

* Identify the measurable partition and conditional expectations of the
  actual (35.1) test, with its center and exceptional data. Preserve the
  normalized coset image on each retained type. For $o_p>0$ use the full
  original omitted distribution including its shifts. Even zero-difference
  assignments enter the box quantifier. Set the test to zero on tuples
  containing a tag null under both local laws. An original null tag made
  positive needs a new kernel. For contacts $p>C^2$ ensures positivity
  from the assumed estimate, and $p^2>D$ ensures $k_p>0$.
* A fixed further shrinking costing at most $A/p$ relatively removes
  at most $A(1+C)p^{-2}$ per type. Move that mass into the omitted tag,
  increase $E$ by at most $dA(1+C)$ and allow $C$ to increase by
  $A(1+C)$. Recompute the common conditional laws on the smaller types.
  Arbitrarily varying charts need uniform presentations, deletion bounds,
  a common good range and uniform test control.
* Corollary 3.4 (3.6), pp. 26–27, states a one-place bound. For the
  simultaneous version fix actual changed points, shift the center by
  minus their total shift, and insert integral blocks in the missing slots.
  Apply (3.1) p. 21 to a box covering the translated support with a bounded
  absolute test majorant. Divide by $\prod_J k_p$. After the cutoff this
  is uniformly safe since $\sum_p Dp^{-2}<\infty$ and
  $\log k_p\ge-2Dp^{-2}$ for $Dp^{-2}\le1/2$. Individual lower bounds
  alone would not suffice. Average back using the conditional triangle
  inequality. This supplies a route to the required uniform $M$.
* Keep integral tail factors outside finite stages, justify disintegration
  and convergence of both exhausted integrals with absolute control, and
  keep the constants uniform as the center, stage and cutoff change.
  The finite bound alone gives neither the adelic replacement nor the
  cancellation in (35.1).

No confirmed manuscript correction. A clarification on p. 130 could specify
the summable deviations in the product lower bound. Independent readings
checked the finite estimates and the uniform measure hypotheses separately.
