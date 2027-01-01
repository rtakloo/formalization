# Lemma 14.3 · One-place nondivergence and restoration of constants

[Issue 7](https://github.com/rtakloo/formalization/issues/7) · [Manuscript v1][v1], arXiv:2612.37749v1, 22 December 2026, pp. 9, 69–74.

**Verdict.** Keep (14.3), the inverse in the displayed operator norm and the replacement of $\gamma$ on p. 72. Right action by $c$ is exactly the exterior power of $\operatorname{Ad}(c^{-1})$ in v1's column convention. The citation needing qualification is the earlier audit's reference to Demarche for approximation at infinity. There is a full-group argument, and even a finite-index shortcut suffices for the lemma.

## Primary statements and their scope

I compared [LiteratureApplicabilityAudit, lines 35–39][lit] and [HomogeneousAudit, H-6][hom] at bootstrap commit `d47af59c98dc83dceb22b028c8dbea36f1bebbce` with the following passages. The two leads agree on the need to separate the one-place theorem from its application.

| Source and location | What is available and how it applies |
|---|---|
| [Gorodnik–Oh (GO)][go], arXiv:0803.1996v3, 18 December 2010, §§6.1, 7.1, pp. 35, 45 | Connected semisimple group over a number field, finite $S$ including all noncompact infinite places, $S$-arithmetic lattice. Case (H) of v1 p. 1 gives connected simply connected semisimple $G$. Taking **all** infinite places and the split finite $v_*$ works. Section 7 assumes positive global split rank for the nonuniform case. If $G$ is $F$-anisotropic use the entire compact quotient. Splitting at $v_*$ alone does not imply positive global rank. |
| GO §7.1, p. 45 and §7.3, pp. 46–47, Theorem 7.2 | With minimal rational parabolic $P_0$ fix finite $D\subset G(F)$ with $G(F)=\Gamma D P_0(F)$. For standard maximal rational $P_i$ take a rational top wedge of $\operatorname{Lie}R_u(P_i)$. The obstruction uses the product $\Delta_i$ of local norms, one $i$ and one $\lambda\in\Gamma D$ on the **whole** ball. There is no free extra $P_0(F)$ factor in the conclusion. |
| GO §7.3, pp. 46–48 and proof of Theorem 7.3, p. 55 | Fix degree, place and positive threshold and error before choosing the compact. The map has values in one $G(F_{v_*})$, embedded with identity elsewhere. Page 55 factors out the other norms. Use additive Haar measure and the open ball of radius $T>1$, within both the definition and theorem. Theorem 7.3 gives an intersection alternative, upgraded via 7.4 to the proportion in 7.2. Use 7.2 directly. A polynomial map need not be a homomorphism or start at one. |
| GO §2, p. 10, Definitions 4.1–4.2 and Theorem 4.3, p. 24, Proposition 4.9, p. 26 and proof of Lemma 6.5, pp. 36–37 | The restricted product uses full local groups. Isotropy for a set requires noncompact product for every nontrivial connected normal rational subgroup. Strong approximation is for the simply connected cover, here $G$ itself. The second bullet gives density of $G(\mathcal O_S)$ in $G_{S\setminus\{v_*\}}$ for an isotropic $v_*$. The proof on pp. 36–37 explicitly uses singleton approximation and projects an arithmetic subgroup. Proposition 4.9 gives the adelic decomposition for any compact open outside $S$ when the cover is the identity. |
| [Demarche][dem], arXiv:0906.3456v1, 18 June 2009, p. 1 and §3.2, Definition 3.8 and Kneser–Platonov, p. 12 | Number field, semisimple simply connected group, finite omitted set with noncompact product for every almost simple rational factor. The singleton meets those conditions. But the density target $P^0(k,G)$ uses **connected components** at infinity by p. 1. This formulation alone cannot approximate a prescribed archimedean neighborhood inside a component. |
| [Rapinchuk][rap], MSRI Publications 61, §2D, Theorem 2.3, p. 281 | For a connected absolutely almost simple group over a global field and **any finite set** of places, density in the full away adeles holds iff simply connected and noncompact over that set. The preceding discussion distinguishes this from a general semisimple statement. Use the factor reduction below. |

**Edition limits.** I inspected the numbered GO arXiv text. The [GAFA 21 (2011), 319–392][journal] PDF endpoint returned an HTML access page. Page numbers above are not journal pagination. The MSRI PDF says 2013, while v1 [64] lists Cambridge 2014. I checked the two specified formulations of Kneser–Platonov, without inspecting the original Kneser and Platonov papers or the cited Platonov–Rapinchuk book. This is a source and application audit, not a reproof of GO or a Lean check.

## The level and the two uses of approximation

Write $S=S_\infty\cup\{v_*\}$, $K^S\subset G(\mathbb A^S)$ compact open and $\Gamma=G(F)\cap(G_S K^S)$, projecting to $G_S$. Compare $K^S$ with an integral level outside $S$. Their intersection has finite index in each by compactness and openness. Pulling back to rational points gives the same finite-index property, so $\Gamma$ is commensurable with $G(\mathcal O_S)$ as required in §7. This does not require a product decomposition of the level.

If $\Gamma'\subset\Gamma$ has finite index, write $\Gamma=\bigcup_j\Gamma' r_j$. Use $D'=\bigcup_j r_jD$ since $\gamma\xi=\gamma' r_j\xi$. Pull back the compact through the proper finite covering $\Gamma'\backslash G_S\to\Gamma\backslash G_S$. For a different commensurable level descend from the intersection by projecting the compact and retaining the obstruction witnesses in the larger lattice. No normality or conjugation of $\xi$ is needed. In particular $\Xi$ depends on the reduction and level choices, independently of the path and threshold.

1. **Approximate at infinity (v1 p. 71).** Omit only $v_*$. Each nontrivial almost $F$-simple factor is noncompact there since $G$ is split there. For the precise scope of Rapinchuk 2.3, use the standard structure decomposition of a simply connected semisimple group into a direct product of restrictions of scalars of absolutely almost simple simply connected groups over finite extensions $E/F$. Omit all places of $E$ over $v_*$. Their product is the local group of that factor and is noncompact. Apply 2.3 to each and identify the restricted products under restriction of scalars. Thus $G(F)$ is dense in $G_\infty\times G(\mathbb A^S)$. For any open archimedean target $U$, intersect with $U\times K^S$ to obtain the desired element of $\Gamma$. No assertion about arbitrary finite-index subgroups of a dense subgroup is needed.
2. **Represent an adelic class (v1 pp. 72–73).** Omitting all of $S$ gives $G(\mathbb A)=G(F)G_S K^S$. This also follows from GO Proposition 4.9. Two representatives in $G_S$ give the same class exactly up to left $\Gamma$. The identification is topological since $G_S K^S$ is open and quotient maps are open. Quotient by the compact right group $K^S$ is proper. Thus a compact set at fixed level lifts to a compact set of adelic classes.

For the first step alone there is a shorter argument under GO's original §4 standing assumption on $S$. Put $\Gamma_0=G(\mathcal O_S)\cap\Gamma$ and $G(\mathcal O_S)=\bigcup_j\Gamma_0 r_j$. By the second bullet of 4.3 and any compact identity neighborhood $B$ in $G_\infty$, one has $G_\infty=G(\mathcal O_S)B$ in projection. Enlarge $B$ to contain all $r_j B$ from the original neighborhood. Then every archimedean tuple can be moved into that fixed compact by left $\Gamma$. This suffices without invoking density for the smaller level.

## Inverses and the threshold

Use $R_P(g)w=w\cdot g$ on columns in $V_P=\bigwedge^{\dim R_u(P)}\mathfrak g$. By v1 pp. 9 and 69,

$$
\rho_P=\bigwedge^{\dim R_u(P)}\operatorname{Ad},\qquad
R_P(g)=\rho_P(g^{-1}),\qquad R_P(gh)=R_P(h)R_P(g).
$$

This is the exterior action on the **same Lie algebra vectors**, induced by $X\mapsto g^{-1}Xg$. If written as rows by transposing these coordinates, the right multiplier is $\rho_P(g^{-1})^{\mathsf T}$ with the transported norm. No identification with an untransformed dual norm is implicit. GO §6.4 p. 39 and §7.3 write the orbit on the right. In particular $\lambda=\gamma\xi$ gives $\lambda^{-1}=\xi^{-1}\gamma^{-1}$, also confirmed by GO §7.4 p. 50, $\Lambda(\varnothing)=D^{-1}\Gamma$.

Fix a compact identity neighborhood $C_\infty$. For the constant archimedean tuple $a$, choose $\gamma_0\in\Gamma$ with $\gamma_{0,\infty}a=c\in C_\infty$. Extend $c$ by $1$ at $v_*$. Then $p_0=\gamma_0 p c^{-1}$ has identity infinite components. Its finite component is a constant matrix times the original polynomial. This preserves the degree bound in the fixed faithful representation. Use that representation for GO. A change to other fixed regular coordinates costs at most a fixed degree change since the determinant character of a semisimple group is trivial.

Choose local norms normalized at the chosen rational $w_P$ for GO, and let $A\ge1$ bound the ratio of the manuscript product to that product for every $P$. Such a bound follows from finite-dimensional equivalence at the finitely many places with **matching absolute-value conventions**. In particular use squared complex norms where the absolute value is squared. A change of homogeneity is not a bounded norm equivalence. Set

$$
B=\max\left(1,\max_P\sup_{c\in C_\infty}
\prod_{v\mid\infty}\|\rho_P(c_v^{-1})\|_{\rm op}\right).
$$

This is finite by compactness. Apply GO with $\alpha=\delta/(AB)$. The good alternative transfers by $\Gamma p=\Gamma p_0 c$ to the compact $C_0 C_\infty$ with the same parameter set. Otherwise

$$
w_P\cdot(\xi^{-1}\gamma^{-1}p_0(t))\cdot c
=w_P\cdot(\xi^{-1}\gamma^{-1}\gamma_0p(t))
=w_P\cdot(\xi^{-1}(\gamma_0^{-1}\gamma)^{-1}p(t)).
$$

The restored product is at most $BA\alpha=\delta$. Right action by $c$ and the printed operator are identical. Replacing the operator by $\rho_P(c)$ in the existing convention would require a different justification, even if a symmetric compact happened to give the same supremum.

## Finite-place check in Theorem 14.4, Step 2

Do not reuse the lemma's $\gamma_0$ here. Denote the rational factor on v1 p. 73 by $q$. If $hg_i=q(b_S,k)$, $k\in K^S$, and $n_i(t)$ is supported at $v_*$, then

$$
h n_i(t)g_i
=q\big(q^{-1}h n_i(t)h^{-1}q\big)(b_S,k).
$$

The middle conjugate is identity off $v_*$. The level coordinate stays $k$, and the path in $G_S$ is $q^{-1}h n_i(t)h^{-1}q b_S$, with value $b_S$ at zero. For a rational exterior vector $w$ whose translated polynomial is constant, cancel $b_S$ and then $q$ on the right. This fixes $w\cdot q^{-1}$ under the conjugated unipotent. Thus the rational obstruction is $w'=w_P\cdot(\xi^{-1}\gamma^{-1}q^{-1})$, in that order. Multiplying by $hg_i$ cancels $q^{-1}q$, leaving $b_S$ on $S$ and $k$ outside. The outside product is uniformly bounded by compactness of the level, finiteness of $\Xi$ and integral norms almost everywhere. The equality with the product for $g_i$ also uses the separate $L_i$-fixedness argument in v1.

The compact for $\delta=1$ is uniform in $i,h$ for a fixed level, degree and error. The radius in Step 2 can depend on $i,h$. The argument on p. 73 uses Northcott for **lines** at fixed $i,h$, then the product formula to bound the inside scalar below. It needs no finiteness of individual vectors under unit rescaling. In particular the literal primitive-vector finiteness wording in GO's auxiliary proof on pp. 55–56 needs care when there are infinitely many global units. Unit multiples of a primitive vector stay primitive with identical product norm. They also give the same product-norm function. This observation concerns the proof wording, not a counterexample to GO 7.2 or the manuscript.

## Recommendation for bootstrap

No new mathematical MC entry for the inverse, compact set or level change. As a citation clarification on p. 71, add “For approximation away from $v_*$ use [34, §4 and the proof of Lemma 6.5], or [64, Theorem 2.3] factor by factor after restriction of scalars.” In the literature audit qualify Demarche's archimedean convention and point to the full-group sources. Retain H-6's separation of the one-place result and the level-dependent reduction. The strong isotropy of the varying $L_i$ belongs to the subsequent choice of unipotents, not to the ambient polynomial theorem. Anisotropic centralizers from GO 1.7(1) are not a hypothesis of 7.2.

A separate reviewer read v1 and GO, independently checked the level, rational inverse and norm calculations and, on rechecking Demarche's definition, agreed on the citation limitation. I have not checked every auxiliary proof in GO or the remainder of Theorem 14.4.

[v1]: https://arxiv.org/pdf/2612.37749v1#page=70
[go]: https://arxiv.org/pdf/0803.1996v3#page=47
[dem]: https://arxiv.org/pdf/0906.3456v1#page=12
[rap]: https://library.slmath.org/books/Book61/files/70rapi.pdf#page=13
[journal]: https://doi.org/10.1007/s00039-011-0113-z
[lit]: https://github.com/rtakloo/formalization/blob/d47af59c98dc83dceb22b028c8dbea36f1bebbce/manin/docs/LiteratureApplicabilityAudit.md#L35
[hom]: https://github.com/rtakloo/formalization/blob/d47af59c98dc83dceb22b028c8dbea36f1bebbce/manin/docs/HomogeneousAudit.md#L66
