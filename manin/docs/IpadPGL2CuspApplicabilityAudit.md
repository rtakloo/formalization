# The direct cusp estimate for the PGL₂ blowup

Issue 25 · [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1#page=135),
Example 36.1 and Proposition 36.2, pp. 135–139 ·
[bootstrap 18c39a3bfda15ebbec5defd7cdd2fe55aa624295](https://github.com/rtakloo/formalization/tree/18c39a3bfda15ebbec5defd7cdd2fe55aa624295/manin).

**Result.** The estimate below supplies (21.2) for this example without
the general gap argument. No change to v1 is indicated. I found no
example-specific Lean application at the pin. The paper's unconditional
conclusion for the blowup and the conditional status of general (G)
are compatible.

## Which probability must be small?

Definitions 21.1–2 and Theorem 21.3 (pp. 96–97) fix $\zeta>0$, nondegenerate
intervals $I_j\subset[1,2]$, narrow ray classes, modulus, exceptional
places, their cosets and level. For $B>1$ take
$B^\zeta\le N_j\le B^{1/\zeta}$ with
$\ell(\log N)\ge\zeta\log B$ for every nonzero left side in (18.4).
Use ideals coprime to the modulus in the given classes and norm intervals
$N_j I_j$, with squarefree **product** of norms. Average equally over
tuples, using independent normalized contact coset laws at their primes
and the prescribed remaining cosets. Push to frames via (20.3).
The target for every fixed $\varepsilon>0$ is
$$
 \sup_{N\ {\rm admissible}}
 \mathrm{wt}_N\{D(x)>\varepsilon\log B\}=o(1).
$$
There is no simultaneous assertion for arbitrary $\varepsilon(B)\downarrow0$.
The depth is the positive part of the largest negative log of the
adjoint minima in (21.1), using maximum coordinate norms.

For the right action the center is $a=b=0$. With $D_2$ exceptional,
$D_1=2h-D_2$ and $-K=2D_1+D_2$. The extra ray $h-D_2=(D_1-D_2)/2$
gives $x_1\ge x_2$ in addition to $x_2\ge0$ on the dual side.
The margin yields $N_1/N_2\ge B^\zeta$ after reducing the fixed
margin if necessary. Both fields are rational. For every allowed pair
of coprime squarefree norms $a_1,a_2$,
$$
 a_1/a_2\ge B^\zeta/2,\qquad A=a_1a_2\le4B^{2/\zeta}.
$$
This lets us work conditionally on each pair.

## Contact law and short vectors (pp. 135–138)

In the chart $a=a'b$ the determinant is $b(a'd-c)$. The generic orders
are one on each boundary divisor, distinct from anticanonical coefficients
$(2,1)$. Primitive matrices of determinant valuation one have elementary
divisors $1,p$. Their column lattices are precisely inverse images of
lines modulo $p$. Changing the integral column basis preserves the right
coset and conversely. Left integral multiplication acts transitively,
so the unrestricted Haar law gives each line $1/(p+1)$.

For label 1 a nonzero first row modulo $p$ leaves the $p$ lines $[1:t]$
with conditional weight $1/p$ each. For label 2 a zero first row forces
$[0:1]$ with probability one. Further fixed open shrinkings can increase
event probabilities by at most $\prod_{p\mid A}(1+C/p)=B^{o(1)}$
after adjusting the exceptional set. Indeed for each $\delta>0$ the
factors are at most $p^\delta$ outside a fixed finite set, and $A$ is
polynomially bounded. Use this domination once for the whole event.

Let $M$ be the integral vectors reducing into the selected lines. Each
condition has index $p$ and the Chinese remainder theorem gives index $A$.
Write $m$ for the Euclidean shortest nonzero length, $0<u\le1$ and
$R=u\sqrt A$. Every $(x,y)\in M$ has $a_2\mid x$. A nonzero vertical
vector has $a_1\mid y$, hence length at least $a_1$ with
$a_1/\sqrt A\ge B^{\zeta/2}/\sqrt2$. This rules it out uniformly for
large $B$, even when $u=1$.

For $x\ne0$ put $e=\gcd(x,y,a_1)$. For $p\mid a_1/e$ at most one
allowed line contains the nonzero reduction, possibly none. The unshrunk
membership probability is at most $e/a_1$. Since $ea_2\mid x$ and
$e\mid y$, there are no candidates when $R<ea_2$. Otherwise their number
is at most
$$
 2\lfloor R/(ea_2)\rfloor(2\lfloor R/e\rfloor+1)
 \le 6R^2/(e^2a_2).
$$
This includes $y=0$. The union bound before shrinkage is therefore
$$
 \Pr(m\le u\sqrt A)\le 6u^2\sum_{e\mid a_1}1/e
 \le 6u^2(1+\log a_1).
$$
Including shrinkage gives $O(u^2 B^{o(1)})$ uniformly. At $a_2=1$
the blowup still excludes the vertical line at label 1. The separate
$\mathbb P^3$ calculation on p. 138 allows all $p+1$ lines and must count
vertical vectors too. There the nonzero reductions cost at most $e/a_1$
and for $e\le R$ both coordinates divisible by $e$ give $O((R/e)^2)$
nonzero candidates, yielding the same order.

## From the column lattice to the frame

A shortest vector is primitive in $M$. Complete it to a basis and reduce
the other vector's parallel component to at most $m/2$ in absolute value.
Its transverse length is $A/m$, so minimality gives
$m^2\le m^2/4+(A/m)^2$. The basis matrix $L$ has norm $O(A/m)$ and
inverse norm $O(1/m)$. For nonzero integral traceless $U$,
$$
 1\ll\|U\|\le\|L^{-1}\|\,\|LUL^{-1}\|\,\|L\|,
 \qquad \|LUL^{-1}\|\gg m^2/A.
$$
Use an operator norm and fixed-dimensional equivalence with (21.1).
Conjugation realizes the traceless endomorphisms of $M$. At moving primes
$L$ has the specified column lattice, up to a scalar irrelevant to Ad.
Elsewhere away from fixed data it is unimodular. By
$Y_{0,\rm fin}c_sK=g_{\rm fin}K$, the local frame lattices for
$\mathrm{Ad}(Y_0)\Lambda_s$ agree there. At the fixed places use bounded
denominators in both directions for the fixed cosets and coordinate
lattices, including any exceptional integral Lie basis. These comparisons
must be uniform in the chosen pair and lines.

Consequently on $m>u\sqrt A$ we have $D\le2\log(1/u)+O(1)$.
Set $u=B^{-\varepsilon/4}$. The upper bound is
$(\varepsilon/2)\log B+O(1)\le\varepsilon\log B$ eventually.
The remaining probability is $O(B^{-\varepsilon/2+o(1)})$ even before
equal averaging. This proves the required paper-level uniformity.
Theorem 21.3 gives frame convergence against bounded continuous functions
on the specified fiber to $m_c$ and the conclusions of Theorems 1 and 2.
Proposition 36.2 states counting and joint equidistribution for every
continuous adelic metrization. The use of (V₀) in the general §§22–27
route is bypassed only for this direct argument.

## Primary comparison and constant

I checked Takloo-Bighash and Tanimoto [76], [Research in Number Theory
2:6 (2016)](https://doi.org/10.1007/s40993-016-0037-7), pp. 3–4,
Theorem 1.2 and §7.1 pp. 30–31, and [arXiv:1505.02317v2](https://arxiv.org/pdf/1505.02317v2),
pp. 2–3 and 26–27. Their center is $c=d=0$. Swap rows. Multiplying
the local factors for $(s,w)=(2,1)$ cancels the global determinant by
the product formula. Euclidean norms at infinity and finite maximum
norms give for a primitive matrix the v1 height
$\|(a,b,c,d)\|_2^3\|(a,b)\|_2/\gcd(a,b)$.

The boundary lattice has index two, so the slice on p. 136 gives
$\alpha=(1/2)(1/2-1/3)=1/12$. The local mass in [76] before convergence
factors has denominator $(1-p^{-1})^2$. After cancellation it is
$(1-p^{-2})(1-p^{-3})$. The real mass is $2\pi^2$ and the total is
$12/\zeta(3)$. Thus the coefficient of $B\log B$ is $1/\zeta(3)$,
matching Theorem 1.2 for that metric. Neither this coefficient for
arbitrary metrics nor the box-level cusp estimate follows from [76].

## Missing Lean applications

The historical [geometry audit](GeometryApplicabilityAudit.md) identifies
the example separately. At the current pin I checked the declarations as
well as the register. UnitaryActualCuspFiber.lean 92ff averages conditional
§27 bounds. UnitaryActualMixFrames.lean 60ff assumes the centered cell
estimates. Counting.lean 15ff uses Formula5 and positivity. Dependencies.tsv
234 and 3607–3610 still mark the general cusp and frame applications open.
I found no direct statement implementing this example. Needed lemmas are

1. Identify the blowup's boundary and cone, admissible scales, rational
   norm pairs and pushforward of the normalized contact product.
2. Prove the two conditional line laws, uniform shrinkage domination and
   the index and short-vector estimate above.
3. Identify the state-dependent adjoint lattice with the traceless model
   up to fixed denominators and derive the minimum bound.
4. Transfer the uniform tail through box averaging for each fixed tolerance,
   then instantiate the frame criterion and its actual counting and joint
   measure conclusions. Supply the metric comparison for the stated constant.

Independent reviewers checked the lattice estimate and pinned Lean scope
separately. No Lean build or proof verification was performed.
