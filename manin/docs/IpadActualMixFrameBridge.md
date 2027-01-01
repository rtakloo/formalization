# Fixed-level mixing and the centered frame cell

[Issue 36](https://github.com/rtakloo/formalization/issues/36) · [v1 pp. 118–131](https://arxiv.org/pdf/2612.37749v1#page=118) · [A97, UnitaryActualMixLimit.lean lines 20–42](https://github.com/rtakloo/formalization/blob/50d191b0749fc37f8ee63b26922d8902ec66762f/manin/Manin/UnitaryActualMixLimit.lean#L20-L42). All arithmetic modules below use that pin. This extends [the mixing audit](IpadSourceAuditIII.md) and [contact disintegration](IpadContactDisintegrationBridge.md).

**Conclusion.** Given v1 Proposition 34.1 with its box hypotheses and the identifications below, the eventual centered inequality follows for every fixed mesh. The quantitative $q^{-1/16}$ applies to one Hecke operator. It does not give a power rate for the final cell average. Keep the archimedean height shift in the filter target to respect A97's fixed finite data.

## 1. The fixed-level estimate actually available

Use Gorodnik–Maucourant–Oh [33], [Ann. Sci. Éc. Norm. Supér. 41 (2008), 385–437](https://www.numdam.org/item/ASENS_2008_4_41_3_385_0.pdf), published pp. 391–396, 399, 401–404. The first clause of Theorem 3.22 p. 402 is over the number field of the connected absolutely almost simple group. It bounds coefficients of two compact-finite unit vectors in $L^2_{00}$ at fixed compact open $W_f$ by
$$
 c_{W_f}(\dim\langle U_\infty x\rangle\dim\langle U_\infty y\rangle)^{(r+1)/2}\widetilde\xi(h).
$$
Use this for $H_i/k_i$ itself. Theorem 3.27 pp. 403–404 gives the smooth version with powers of (3.26). The exponent below follows by summing types directly.

* V1 pp. 94–97 and 118–120. Fix the right level $K$ and a class $c$ with representative $g_c$. Pull back the class probability to product quotient probability via $z\mapsto G(F)\pi(z)g_c K$ as in Lemma 31.1. Fix a product level inside $\pi^{-1}(g_{c,f}K g_{c,f}^{-1})$, hyperspecial away from fixed exceptions. There are finitely many classes. The depth quotient at $q$ indexes a local action and does not change this level.
* For each large distinguished split $q$, specified $v$ and individual Cartan representative $a$ of a label moving factor $i$, choose **one** active $w\mid v$ in that factor, fixed throughout this compact integration. The prime varies and the choice can depend on $a$. The pole test on p. 90 detects movement. Trivial distinguished ray class and (20.5) preserve $c$. Transitivity gives (31.1) with probability Haar. The adjoint compression by $K$ and the torus commutation on p. 120 give
$$
 \|T_{q,a}\phi\|_2^2=\int_{U_v}\langle R(h)f,f\rangle\,du,\qquad h=\operatorname{Int}(a_v^{-1})u,
$$
where $f$ is the pullback. A root pairing positively with the cocharacter gives intersection index at least $q$ in $U_w$, hence exceptional integral mass at most $q^{-1}$.
* Write $h=(h_i,h')$. The two slices in the integrand are $f_{yh'}$ and $f_y$ on $[H_i]$ with the full $h_i$ translating the first. Both have the fixed finite level and mean zero almost everywhere for fixed $h$ when $P_i\phi=0$. Translation preserves the other-variable measure. Automorphic characters vanish as an obstruction by split root commutators and strong approximation away from the noncompact split place (v1 p. 121, [64] Theorem 2.3, [MSRI 61 p. 281](https://library.slmath.org/books/Book61/files/70rapi.pdf#page=13)). Moving other places into a vector could alter its level.
* Off the exceptional set the fixed maximal root sum dominates a singleton highest root. The nonzero dominant integral parameter gives $\eta_w\ge q$. By [33] Lemma 3.3 (3.4)–(3.5) with loss $1/4$, $\xi_w\ll q^{-1/4}$. Definition 3.20 p. 401 takes a square root at local rank one, giving worst case $\widetilde\xi\ll q^{-1/8}$. Other factors are at most one. At split rank at least two one can use Theorem 3.13 p. 399 and Lemma 3.24 p. 402 directly on hyperspecial-fixed vectors. This avoids using the broad nonsplit classification remark on p. 403. Absolute rank one, including anisotropic inner forms, still uses the published global automorphic bound. A general local unitary coefficient estimate is insufficient.

For compact type $\nu$ of dimension $d_\nu$ an isotypic vector uses at most $d_\nu$ multiplicity directions, hence orbit dimension at most $d_\nu^2$. With $m_i=\dim U_{i,\infty}$, $r_0\ge(r+1)/2$, $a'=1+\lceil r_0(m_i+1)\rceil$ and $c_\nu$ the eigenvalue of one plus the compact Laplacian, Cauchy–Schwarz costs $\sum_\nu d_\nu^{4r_0}c_\nu^{-2a'}$ under the square root per vector. Weyl's count $\sum_{c_\nu\le L}d_\nu^2\ll L^{m_i/2}$ bounds a dyadic block by $O(L^{m_i r_0-2a'})$. This uses the safe multiplicity power on v1 p. 121, without relying on the sharper display in [33] p. 404. Integrate the product of slice norms by Cauchy–Schwarz and invariance in $y$. Fixed twists cost fixed derivative coefficients. With $d_*=\max_i 2a'_i$, unitarity on the exceptional set yields
$$
 \|T_{q,a}\phi\|_2^2\ll(q^{-1}+q^{-1/8})\|\phi\|_{d_*,2}^2.
$$
Take the square root, then the triangle inequality for mixtures. Local chart multiplicity $O(R^{c_2})$ for frame size at most $R$ and evaluation order $\ell_0>[F:\mathbb Q]\dim G/2$ give (31.3) with cost $R^c q^{-1/16}$ and $\ell=d_*+\ell_0$. Smoothing the short-vector event also needs the cusp tail of Lemma 31.1 for (31.4).

## 2. From that operator to a box

V1 pp. 122–125 require the pre-restriction product law (LC), (32.1), regularity, record comparison and residue convolution. In (32.5) the coset mixture is already normalized. With $R=\exp(O(d_{\max}))$ and $d_{\max}=o(\log Q)$ the evaluation error is $o(1)$. Taking the comparison parameter $(\log(2Q)/T)^{1/3}$ when $\log(2Q)/T=o(1)$ gives (32.3) for smooth nonnegative tests with $P_i$ constant. Theorem 33.1 pp. 125–129 needs (21.2) for every fixed box and margin to obtain (33.1). Marking and restoring contacts in Proposition 34.1 pp. 129–130 then give the frame limit. The internal marking subdivision is separate from the fixed §35 mesh.

A general centered test need not be killed by a particular $P_i$. On smooth compactly supported real tests telescope the commuting projections as $\sum_i P_1\cdots P_{i-1}(1-P_i)$. Each term has zero $P_i$ projection. Add constants and apply the one-sided comparison also to complements. Tightness and uniform approximation on compacta give bounded continuous tests, and real and imaginary parts give the complex result. These are the intervening manuscript inputs. The smallest limit lemma needed below is the fixed-test, uniform-in-admissible-scales assertion of Proposition 34.1 for the finitely many box shapes at hand.

## 3. Identify the observable before taking limits

Fix smooth metrics, the right-level test $\Phi\in C_c([G])$, a finite-product approximation of $\varphi$, cutoff, exceptional compact truncations, the narrow modulus and finite cosets above $S_{\mathbb Q}$. Use (20.2)–(20.5), Definition 21.1 pp. 96–97 and §35 pp. 130–131. Subdivide the exceptional finite data so their shifts and test factors are constant, or approximate the finite test by locally constant functions before this step. For $a$ indexing a finite coset tuple and a tuple of narrow ray classes, (20.5) fixes the class $c_a$ before archimedean translation. At $h$ in the compact archimedean truncation put
$$
 F_h(z,s)=\Phi(G(F)(z^{-1}h,c_s)),\qquad
 m_{c_a}(F_h)=\operatorname{Av}_K(\Phi)(c_a[h]).
$$
Indeed (20.3) gives chart point $(Y_{0,\infty},s)$ for finite input with archimedean identity, and right translation pushes normalized class measure to normalized measure on $c_a[h]$. The inverse on $z$ matters.

For each eligible squarefree ideal tuple $J$ use the product probability $P_J$ of the actual contact coset images of (20.1), integral elsewhere away from the fixed exceptions. Let $x(a,J,\gamma)$ be this frame point for contact choices $\gamma$. Define
$$
 g(a,b,J)=\sum_\gamma P_J(\gamma)
 [F_h(x(a,J,\gamma))-m_{c_a}(F_h)].
$$
Here $b=(B,t,h)$, and irrelevant arguments can be extended by zero. This gives $G=2\|\Phi\|_\infty$. At a tuple the number of contact choices is the product of local support sizes, possibly growing. Their probabilities sum to one, with no equal-coset assumption. The Hecke orbit on p. 119 separately has size $[K_v:K_v\cap a_vK_va_v^{-1}]$ and (31.1) divides by this size. Neither size multiplies the final error.

For a nonempty frame cell $E$ matching Definition 21.1, equal tuple weighting gives the exact identity
$$
 |E|^{-1}\sum_{J\in E}g(a,b,J)=\operatorname{Av}_{E}(F_h)-m_{c_a}(F_h).
$$
There is no reciprocal ideal norm in this average. In the outer sum of A97 put $C=\prod_{p\notin S_{\mathbb Q}} k_p$ and keep $C/N(J)$ and $\psi$ outside $g$. The finite weights $w_a$ include exceptional finite masses and finite test values. Keep the archimedean test factor and finite truncated archimedean measure outside this sum.

## 4. Fixed shifts, finite counts and margin

A97 requires fixed $u_a,w_a$ and an exact finite sum for every filter input. Take $u_a$ to be the exceptional finite shift only. Use target $t'=t-u_\infty(h)$ in **both** the parent scales and the height test. Apply the cutoff theorem to the inner finite sum on the domain of admissible triples with filter pulled back from $B\to\infty$. Its uniform convergence can then be integrated against the bounded archimedean factor on a finite measure set. The continuous $h$ variable cannot silently be made a finite index. Identifying a fully integrated expression with a single A97 finite sum would require an additional argument.

If $\psi$ has support radius $R_\psi$ in sup norm and $\|u_a\|_\infty\le U$, take integer $N>1+(R_\psi+U)/\log 2$. By UnitaryActualMixCover.lean the half-open dyadic scales are
$$
 D_i=2^{\lfloor t'_i/\log 2\rfloor+d_i},\qquad |d_i|\le N.
$$
Every contributing tuple lies in a unique such parent by the floor difference. The log scales differ from $t_i$ by at most $(N+1)\log 2+\sup_h\|u_\infty(h)\|_\infty$. For $t/\log B$ in the fixed compact interior region, choose $\zeta>0$ with strict slack in the lower and reciprocal upper coordinate bounds and all nonzero (18.4) forms. There are only finitely many coefficient vectors since $0\le\sigma_j(W)\le m_j$ are integers (p. 86). The bounded perturbation is eventually absorbed uniformly. Thus the scales satisfy Definition 21.1.

For $r$ labels, $L$ exceptional finite coset tuples and $H=\prod_j|\mathrm{Cl}_j(\mathfrak n)|$ there are at most $LH$ outer indices, $(2N+1)^r$ parents per index and $k^r$ cells per parent. UnitaryMarkMesh.lean supplies nondegenerate half-open intervals covering $[1,2)$ uniquely. UnitaryActualMixFrames.lean filters each parent by their coordinate ratios. The identification requires the modulus to encode the excluded primes, the labels to match narrow classes, and unitaryFree to select squarefree total norm. Repeated classes require no extra weighting.

## 5. Uniformity and a regression test

Fix all preceding data. **For each** $n,k$, each specific mesh of width at most $1/(n+1)$ and each $\epsilon>0$, choose $B_0$ so that **for all** $B\ge B_0$, admissible $t$, compact translates $h$, indices $a$, offsets $d$ and mesh labels $j$ with nonzero frozen $\psi$, one has
$$
 \left|\sum_{J\in E}g(a,b,J)\right|\le\epsilon |E|.
$$
Empty cells satisfy this directly. Right translation of a compactly supported continuous function is sup-norm continuous by uniform continuity on a common compact neighborhood of its translated supports. Restriction to frame classes is contractive. Take a finite $\epsilon/4$ net in the translated family. Apply Proposition 34.1 with error $\epsilon/2$ for each net test and fixed shape, taking the maximum threshold over the finite choices above. The difference of two probability averages has operator norm at most two. Approximation therefore costs at most $\epsilon/2$. Use the same cell when changing tests, even if $t'$ depends on $h$, since the net estimates cover **all** admissible scales. This proves the eventual premise. The threshold may depend on cutoff, support, level, margin, mesh, tests and tolerance. There is no simultaneous shrinking-mesh estimate. A97 first chooses a mesh for the requested error, then goes far out in the filter.

Pointwise convergence alone fails on $[0,1]$ for $f_n(h)=\max(0,1-n^2|h-1/n|)$. Every fixed translate tends to zero while $f_n(1/n)=1$. An exact rational check at $n=2,4,8,16,32$ gave maxima $1,1,0,0,0$ on the quarter grid and one at every moving peak. The common sup-norm modulus above excludes this behavior.

Two independent readers checked the mixing step and the filter quantifiers respectively. The published [33], v1, previous audit and pinned arithmetic text were available. The rank-one automorphic theorem and strong approximation are external inputs, with [64] used through the MSRI text. No new proof of those sources or Lean build was attempted. Formal obligations include the quotient isometry, local and marking inputs, (21.2), the uniform box theorem, NarrowGRS where required, exact tuple and conditional measure transport, integration of the uniform cutoff limit and the original/replacement approximation. This does not establish Proposition 35.1 in Lean.
