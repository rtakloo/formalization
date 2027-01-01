# Source audit of §§31 and 42

This report concerns [MC-08, MC-09 and MC-11](ManuscriptCorrections.md) at bootstrap commit `58aa9b34` and [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1). Numbers in brackets follow v1. It proposes wording for review. No register status changes, Lean checks or independent proofs of the cited theorems are claimed.

| Item | Finding | Remaining check |
|---|---|---|
| MC-08 | Separate the proved positive asymptotic from the announced Peyre identification. | Match the arithmetic residue and metrics. No numerical error in v1 established. |
| MC-09 | §1.7 exists in the author copy linked to the Selecta article. The 1997 arXiv text differs. | Check the typeset edition and the thesis for precise flag hypotheses. |
| MC-11 | The required product bound holds for the chosen system. A direct source and an argument are below. | Clarify the sentence in v1. No exponent change indicated. |

## MC-08 · Theorem 42.1, [pp. 156–157](https://arxiv.org/pdf/2612.37749v1#page=156)

**Sources inspected.** [73] is the [journal text, Math. Res. Lett. 4 (1997), 273–282](https://archive.intlpress.com/site/pub/files/_fulltext/journals/mrl/1997/0004/0002/MRL-1997-0004-0002-a008.pdf), especially pp. 273–275 and the closing proof discussion. Also compared the [author copy](https://math.nyu.edu/~tschinke/papers/yuri/96dec/dec96.pdf). For [74] I read the [author PDF](https://math.nyu.edu/~tschinke/papers/yuri/99selecta/selecta.pdf) linked as item 9 in [Tschinkel's publication list](https://courant.nyu.edu/~tschinke/publications.html) and [alg-geom/9709010v1](https://arxiv.org/pdf/alg-geom/9709010v1). The [Springer record](https://doi.org/10.1007/s000290050051) identifies Selecta Math. (N.S.) 5 (1999), 325–396. I could access the record only at Springer. Section references below use the author PDF with internal pagination unless specified.

**Scope.** Over a number field take split semisimple simply connected G, a rational parabolic P, a split torus T and a smooth projective toric compactification X of T. Keep v1's positive dimension assumption. [73] p. 274 states the split setup without requiring simple connectivity. [74] §§1.5, 4.1 and Prop. 4.2 give the setup used in v1, including the action $(x,g)p=(x\eta(p),p^{-1}g)$, arbitrary homomorphism $\eta:P\to T$, open $Y^\circ=T\times^P G$, and anticanonical lift $(\varphi_\Sigma,2\rho_P)$. These conditions concern toric fibers only.

For **each** line bundle in the effective cone interior there **exists** an adelic metric as constructed in [74], Prop. 4.4 and Thm. 5.6 (internal p. 35, also Thm. 5.6 in arXiv v1). The series is holomorphic for $\Re s>a$, extends to $\Re s>a-\delta$ for some $\delta>0$, and has there just the pole at $a$ of order $b$. The counting coefficient is positive. The threshold $a$ agrees verbatim. For the polyhedral cone of Prop. 4.2 the codimension of the minimal face containing $K_Y+aL$ equals the dimension of its dual normal face in v1. This gives the same $b$. Neither an arbitrary metric nor uniform $\delta$ over all L is asserted.

**Constant.** In [73] Thms. 1.4–1.5 the prescribed metric gives a leading Laurent coefficient $\Theta_{73}(L)$ and counting coefficient
$$
c(L)=\frac{\Theta_{73}(L)}{a(b-1)!}.
$$
Theorem 1.5 writes $\Theta_{73}(-K_Y)=\alpha_{73}(Y)\tau(K_Y)$ and calls the latter factor Peyre's Tamagawa number. Preserve the printed sign when quoting. The height is anticanonical. The article expressly gives an outline (p. 275). [74] §1.7, internal p. 10 (also arXiv §1.4, p. 7), explicitly leaves the invariant interpretation aside. Theorems 5.3, 5.5 and the proof of 5.6 give the leading term $g(0)\mathcal X_\Lambda(\psi_0(\widehat L))$. Section 6, especially Lemma 6.2 and Corollary 6.4 ($g(0)>0$), addresses the arithmetic factor and nonvanishing. Thm. 5.6(b) itself gives only $c(L)>0$.

**Normalization check.** Put $r=\mathrm{rk}\,\mathrm{Pic}(Y)$. At $L=-K_Y$ the minimal face is zero, $a=1$, $b=r$. In [74] §§5.3–5.5 all ray and simple coroot coordinates (17)–(18) enter. They are integral basis coordinates by smoothness of the fan and simple connectivity of G. The quotient by $M=X^*(T)$ in Prop. 4.2 therefore gives the Picard lattice. Equivalently, the ray coordinates alone embed M primitively since a maximal smooth cone supplies a lattice basis. Thus the quotient measure $dy''$ from $dy=dy' dy''$ uses the dual Picard lattice of covolume one. With $C=\Lambda_{\rm eff}(Y)$ and $\kappa(t)=\langle -K_Y,t\rangle$, scaling the slice of [v1 (2)](https://arxiv.org/pdf/2612.37749v1#page=2) gives
$$
\mathcal X_C(-K_Y)=\int_{C^\vee}e^{-\kappa(t)}dt
=\int_0^\infty e^{-u}u^{r-1}du\int_{\kappa=1,\ t\in C^\vee}\frac{dt}{d\kappa}
=(r-1)!\,\alpha_{v1}(Y).
$$
The split Picard presentation over the algebraic closure has trivial Galois action, so $\beta=1$. Hence **the required conversion** is $\alpha_{73}=(r-1)!\alpha_{v1}$ if the Tamagawa factors agree. [73] describes its rational cone factor without defining it by that integral. The factorial cancels in the count. V1's $\Theta$ after (3) denotes the counting constant.

**Open.** Verify $g(0)=\tau_{v1}(-K_Y)$ for the same metric, including the torus Haar factors, Eisenstein residue, local convergence factors and volume on the adelic closure of rational points. The cone calculation alone cannot establish this. Suggested wording for the last sentence is “For the specified anticanonical metrization, [73, Thm. 1.5] announces the identification with Peyre's constant.” Cite [74, Thm. 5.6] separately for the pole and positive asymptotic.

## MC-09 · Flag fibers, [p. 157](https://arxiv.org/pdf/2612.37749v1#page=157)

The sentence precedes (42.1) on p. 157. The register links one page too late. [74] arXiv v1 ends the introduction at §1.4. The [Selecta-linked author copy, §1.7, internal p. 9](https://math.nyu.edu/~tschinke/papers/yuri/99selecta/selecta.pdf#page=10) explicitly mentions flag fibers and points to its [44], Strauch's Bonn thesis. [73] p. 275 explicitly warns of restrictions on the twist. Keep that pinpoint and identify the longer edition by link. There is no basis here for replacing §1.7 by §1.4.

Neither remark specifies the permissible twists, height, open set or positive coefficient in the flag case. [71] is the 1997 dissertation issued as Bonner Mathematische Schriften 309 (1998) according to v1. I found the title and number in the [Bonn catalogue](https://www.math.uni-bonn.de/people/biblio/pages/katalog_bms.html#bibBMS-309) without a downloadable thesis. The exact thesis theorem and its $c(H)B(\log B)^{\mathrm{rk}\,\mathrm{Pic}(Y)-1}$ application remain unchecked. Keep v1's disclaimer that chamber condition (42.1) is its own comparison criterion. Neither necessity nor sufficiency follows from these sources.

## MC-11 · Lemma 31.2, [pp. 120–121](https://arxiv.org/pdf/2612.37749v1#page=120)

**Direct evidence.** [33], [Gorodnik–Maucourant–Oh, Ann. Sci. ENS 41 (2008), 385–437](https://www.numdam.org/item/ASENS_2008_4_41_3_385_0.pdf), §3.1, pp. 394–396, defines $\eta_w$ by the product over $S_w$. The proof of Lemma 3.3 on p. 396 explicitly uses $\eta_w(g_w)\ge q_w$ outside the compact with trivial $\Omega_w$ in the varying-place case. Its reference [40] is Oh, Duke Math. J. 113 (2002), 133–192. I checked [Oh's author text, §3.3, definition (3), pp. 16–17 and Appendix](https://bpb-us-w2.wpmucdn.com/campuspress.yale.edu/dist/5/5177/files/2025/11/mat.pdf), without access to the typeset Duke pages.

**Suggested replacement.** For each active split absolutely almost simple factor at w and every nonzero dominant integral Cartan parameter $\mu$, let $n_\alpha=\log_{q_w}|\alpha(a)|_w$ in [33]'s positive chamber. These simple root values are nonnegative integers, at least one positive since the group is semisimple. By Oh's definition of maximality, the simple root coefficients of $\sum_{\gamma\in S_w}\gamma$ dominate those of the singleton system consisting of the highest root $\theta$. Since $\theta$ has full support,
$$
\log_{q_w}\eta_w(a)=\sum_{\gamma\in S_w}\log_{q_w}|\gamma(a)|_w
\ge \log_{q_w}|\theta(a)|_w\ge 1.
$$
This works for every fixed system of the required kind, including rank one. Mere maximality under inclusion would be insufficient. No membership assertion or change of system with $\mu$ is needed.

**Application and constants.** Use $H_i/k_i$ individually as in v1 p. 118, with probability quotient measure. On almost every slice $P_i\phi=0$ removes constants. To remove all characters, split simply connected local points are generated by root groups and conjugation by the torus kills their characters. [64], [Rapinchuk, Thm. 2.3, p. 281](https://library.slmath.org/books/Book61/files/70rapi.pdf#page=13), gives density away from this singleton since the group is connected absolutely almost simple simply connected and the split local group is noncompact. The volume PDF says 2013, v1 cites Cambridge 2014. Triviality on rational points and continuity finish the character argument.

[33] Thms. 3.22 and 3.27 (pp. 402–404) apply in $L^2_{00}$ at **fixed** compact open finite level for all adelic translates. Use the absolutely almost simple clause over $k_i$ with $\widetilde\xi$, avoiding the extra $1-\epsilon$ loss of the general clause. The proof includes globally anisotropic forms. Thm. 3.27 requires smooth vectors with finite norms of $D^l$, where (3.26) uses one plus the compact Laplacian. In Thm. 3.22 the orbit dimension exponent is $(r+1)/2$. Taking $r_{0,i}$ at least this large, the squared type sum in v1 is bounded on a dyadic block $c_\nu\asymp D$ by $O(D^{m_i r_{0,i}-2a'_i})$ using the stated Weyl bound and orbit dimension at most $(\dim\nu)^2$. Thus $a'_i=1+\lceil r_{0,i}(m_i+1)\rceil$ suffices and the derivative order is $2a'_i$. Take the maximum over the fixed factors.

At the distinguished split prime $q_w=q$. Lemma 3.3 with $\epsilon=1/4$ gives $\xi_w\ll q^{-1/4}$ uniformly (local constants one almost everywhere). Definition 3.20 takes a square root in local rank one, giving at worst $q^{-1/8}$ with all other factors at most one. Using v1's normalized adjoint-product integral and exceptional mass at most $1/q$ gives
$$
\|T_{q,a}\phi\|_2^2\ll(q^{-1}+q^{-1/8})\|\phi\|_{d_*,2}^2.
$$
Taking the square root and then convex combinations yields (31.2) uniformly in the allowed representatives and weights. Fixed levels, groups and archimedean norms may enter the constant. Transitivity, the integral identity, exceptional mass, and the evaluation and cusp arguments for (31.3)–(31.4) are manuscript inputs or further steps outside this root-system check.
