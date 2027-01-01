# Connected stabilizer mass in Lemma 13.3

[Issue #18](https://github.com/rtakloo/formalization/issues/18) · [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1), pp. 19, 64–68 · [Bootstrap f60f4497a30e4a8fbb1958ad7e92c9ddba03d1f2](https://github.com/rtakloo/formalization/tree/f60f4497a30e4a8fbb1958ad7e92c9ddba03d1f2/manin). Static source audit only.

**Verdict.** The number-field extension to connected linear groups is explicitly stated in the literature. Its application to (13.7) also needs the inner twist of the reductive quotient and a compatible kernel measure. The checks below support the numerical equality as printed. I recommend adding a reference and making the measure comparison explicit. No change to the exponent of the discriminant or to the orbit coefficient is warranted. The numerical equality is still an assumption of **HomMass**.

## Scope and source trail

Let F be a number field. V1 p. 64 permits connected nonreductive stabilizers in this part of §13. Write $J=G_z$ at a rational representative, $N=R_u(J)$ and $R=J/N$. Apply the same notation with J replaced by the base stabilizer H. All groups here are smooth connected linear groups in characteristic zero. Write $\ker^1(F,J)$ for the pointed kernel of localization at **all** places. The target on p. 68 is

$$
\tau(G_z)\,\#\ker^1(F,G_z)
=\#\big((\pi_1(G_{z,\mathrm{red}})_{\Gamma_F})_{\mathrm{tors}}\big)
=\#\operatorname{Pic}(H).
$$

The middle group uses the reductive quotient, coinvariants first and torsion second. The Picard group on the right is over F.

**Reductive input directly checked.** [Kaletha, A brief introduction to the trace formula and its stabilization](https://www.math.uni-bonn.de/people/kaletha/stfclg.pdf#page=132), IHÉS Summer School 2022 author PDF, Appendix B, pp. 132–133. Definition B.0.2 fixes the dual character lattice measure and counting measure. The paragraph following Theorem B.0.3 gives the Sansuc formula for connected reductive R, using the simply connected mass theorem. Theorem B.0.4 gives the torsion-coinvariant expression and specifies the finite localization kernel. Corollary B.0.5 gives equality of Tamagawa numbers of inner forms. In particular

$$
\tau(R)\,\#\ker^1(F,R)=\#\operatorname{Pic}(R)
=\#((\pi_1(R)_{\Gamma_F})_{\mathrm{tors}}).
$$

Neither B.0.4 nor B.0.5 states the result for arbitrary J. Theorem B.0.3 does not make every stabilizer mass one.

**Explicit extension directly checked.** [Rosengarten, Oberwolfach Report 21/2017](https://ems.press/content/serial-article-files/46685#page=34), DOI 10.4171/OWR/2017/21, pp. 1313–1314, Theorem 1 (1) and the paragraph containing (2). The theorem is reductive. The paragraph explicitly extends the formula to all connected linear groups over number fields by the split unipotent radical. See also [Rosengarten, arXiv:1806.10723v3](https://arxiv.org/pdf/1806.10723v3#page=4), 31 January 2020, §§1.1–1.2, pp. 2–5, (1.2)–(1.4). Despite the paper's function-field title, these paragraphs specifically discuss number fields. Both sources summarize the reduction. I did not find the full product-domain calculation below in these passages. No claim is made here for imperfect fields.

## Algebraic comparisons

1. **Radical and Levi.** [Milne, Algebraic Groups](https://www.jmilne.org/math/Books/iAG2022.pdf), corrected author copy dated 5 October 2021, marked as published by CUP 2022, p. 562, Definition 25.46 and Notes 25.48–49. Over the perfect ground field the geometric radical descends. In characteristic zero a Levi subgroup exists, giving $J=N\rtimes R$ after choosing the section. This is Milne's statement of Mostow's theorem. Definition 14.61 and §§14.63, 14.66, p. 299, give the split filtration and affine-space description. Proposition 14.32, p. 289, also gives the exponential isomorphism of schemes. A twisted radical is again a connected unipotent group in characteristic zero, hence split. There is no need to assert that every twist of a noncommutative group is isomorphic to it.
2. **Localization.** [Borovoi, Daw and Ren, accepted manuscript](https://centaur.reading.ac.uk/81103/1/MCJ-for-arXiv-181211.pdf#page=8), author p. 6, PDF p. 8, Proposition 3.1, Lemma 3.2 and proof §3.3, associated with Proc. AMS 149 (2021), 4973–4984. Proposition 3.1 reproves Sansuc Lemma 1.13 for a normal unipotent subgroup in characteristic zero. The map $H^1(k,J)\to H^1(k,R)$ is bijective. The proof inducts on the center, using vanishing in degrees one and two for the twisted commutative unipotent layers, which are vector groups. Triviality of just the untwisted fiber would not suffice for injectivity. Apply over F and every completion, including real ones. Naturality of restriction then identifies the two localization kernels as pointed sets. This last restriction to kernels is a deduction.
3. **Characters and Picard groups.** Milne Corollary 14.18(a), p. 284, excludes nontrivial homomorphisms from N to the multiplicative group even after base change. Characters therefore factor uniquely through R, compatibly with Galois action. For the Picard comparison use [Colliot-Thélène and Xu, Compositio Math. 145 (2009)](https://doi.org/10.1112/S0010437X0800376X), published p. 313, Proposition 2.2, (2.1). For the right N-torsor $J\to R$ the smooth connected base and connected linear structure group give the exact segment
   $$
   X^*(N)^{\Gamma_F}\longrightarrow\operatorname{Pic}(R)
   \longrightarrow\operatorname{Pic}(J)\longrightarrow\operatorname{Pic}(N).
   $$
   The outer terms vanish. For the last, use the affine-space description and [Stacks Project, Lemma 31.29.4(2), Tag 0BDA](https://stacks.math.columbia.edu/tag/0BDA). Thus pullback is an isomorphism over F. This also verifies precisely the homotopy invariance needed here by taking the trivial vector-group torsor over R. No assertion about arbitrary singular bases is needed.
4. **Inner form.** V1 p. 65 writes $z=o\cdot a$. Conjugation by a identifies $G_z$ with H over the closure. The descent difference is inner since $a\sigma(a)^{-1}\in H$. The characteristic radical is preserved, so the induced twist on the quotient is inner as well. Kaletha p. 133 immediately before B.0.5 records inner invariance of the fundamental group and localization kernel. Apply the reductive equality to both quotients and use the Picard comparison for H. This identifies the *order* on the right without assuming that local stabilizers are isomorphic over each completion.

## Additive normalization

[John Tate, Fourier Analysis in Number Fields and Hecke's Zeta-Functions](https://sites.math.rutgers.edu/~alexk/2023S572/Tate1950.pdf), Princeton dissertation scan (1950), §2.2, printed (2.03), (2.05), PDF pp. 10, 12, measure choice and Theorem 2.2.2. For the trace character the annihilator of the integer ring is the inverse different. Self-duality gives

$$
1=\operatorname{vol}(\mathcal O_v)\operatorname{vol}(\mathfrak d_v^{-1})
=\operatorname{vol}(\mathcal O_v)^2\,{\rm N}\mathfrak d_v .
$$

Use ordinary Lebesgue measure at real places and twice planar Lebesgue at complex places. Tate §4.1, printed (4.04)–(4.05), PDF pp. 38–39, Lemma 4.1.4, Definition 4.1.2 and Theorem 4.1.3, gives the additive fundamental domain and its volume. The archimedean covolume $\sqrt{|\Delta_F|}$ times the finite product $|\Delta_F|^{-1/2}$ is one. This matches v1 p. 19.

[Lai, Compositio Math. 41 (1980), 153–188](https://www.numdam.org/item/CM_1980__41_2_153_0.pdf#page=7), §1.7 pp. 157–158, (5)–(7), uses self-dual additive measures, rational invariant form, finite L-factors and reciprocal global leading coefficient, with no second discriminant factor. The unit-volume convention there concerns multiplicative units. The rational character coordinates use the product of $dt_i/t_i$, hence Lebesgue in logarithms. This verifies the cited normalization precedent [46], not a general nonreductive theorem.

**Convention warning.** Rosengarten v3 p. 2 uses finite additive unit volumes. Converting those measures to the trace-self-dual ones contributes $|\Delta_F|^{-\dim J/2}$ globally. Kaletha's author PDF pp. 133–134 describes self-dual measures, while Definition B.0.7 p. 136 displays an external discriminant factor and Example B.0.8 p. 137 uses finite unit volumes. For a nontrivial different the latter unit-volume assertion is incompatible with literal trace self-duality. Use unit volumes with the external factor or self-dual volumes without it. This observation is specific to the inspected copy, not an erratum claim about the printed AMS edition. In particular a duplicated factor would also spoil the additive check for N.

## Kernel and quotient volume

**Source statements.** Kaletha p. 132 uses the logarithms of absolute values of F-rational characters, Lebesgue measure giving the dual integral lattice covolume one, and counting measure on rational points. Rosengarten v3 pp. 2–3 explains why the left and right form ratio disappears on the norm-one kernel. [Serre, Algèbre et géométrie, Collège de France 1981–82 course summary](https://www.college-de-france.fr/sites/default/files/media/document/2023-03/1981-1982_serre.pdf), PDF pp. 7–8, §2, property (a) and “Groupes unipotents”, records additive mass one and mass one for split connected unipotent groups by successive additive extensions. Use that assertion for N only.

**Disintegration deduction.** The steps below spell out the comparison used on v1 p. 68. They are my application of the cited conventions, not a quotation of a general multiplicativity theorem.

- The character isomorphism preserves the integral lattice, including its F-rational part. Thus the character L-factors and leading coefficient for J are those for R (Kaletha p. 136, before B.0.7). N has none to insert. In Levi coordinates $nr$ the log map factors through r and $J(\mathbb A)^1=N(\mathbb A)\rtimes R(\mathbb A)^1$. The log-coordinate quotient measures agree exactly. Replacing the character basis by an isogenous lattice without accounting for its index would change the measure.
- Choose compatible rational right-invariant top forms. In product coordinates right translation by $n_0r_0$ sends $(n,r)$ to $(n(rn_0r^{-1}),rr_0)$. Its triangular change preserves the product of the two right measures. Matching the wedge at the identity fixes the local constant. An alternative rational scalar cancels globally by the product formula. With the preceding character and additive normalizations the right measure is $dn\,dr$, and division by the common log measure gives $dn\,dr^1$ on the kernel.
- Left translation by r on the unipotent coordinate acts with absolute Jacobian $|\det(\operatorname{Ad}(r)|_{\operatorname{Lie}N})|_{\mathbb A}$. This determinant is an F-character of R, so the Jacobian is one on the kernel. This is a global assertion, not a claim of local unit determinants or unimodularity of all of $J(\mathbb A)$. Inversion therefore passes between the left rational quotient in v1 and the opposite convention of B.0.2 without changing mass.
- For the left quotient take measurable fundamental domains for $R(F)$ in its adelic kernel and $N(F)$ in its adeles. Such domains can be obtained using a countable cover by local injectivity neighborhoods for the discrete actions and retaining the first representative in each quotient chart. Reduce r first by a rational Levi element, which preserves $N(F)$ and the fiber volume, then reduce n by a rational unipotent element. The resulting product domain has volume $\tau(N)\tau(R)$. Equivalently each additive layer contributes the covolume computed by Tate. Hence $\tau(J)=\tau(R)$. The product-domain argument does not assert a group product decomposition of the quotient.

Combining this identity with the bijection of kernels gives the first equality of (13.7). The inner-form and Picard comparisons give the second. The probability in (13.3) divides by the kernel mass, so (13.4) carries exactly one exterior $\tau(G_z)$. In (13.6), a represented orbit of multiplicity $\#\ker^1(F,G_z)$ consequently has total weight $\#\operatorname{Pic}(H)$.

## Comparison with bootstrap and proposed clarification

[HomOrbitFourier.lean](https://github.com/rtakloo/formalization/blob/f60f4497a30e4a8fbb1958ad7e92c9ddba03d1f2/manin/Manin/HomOrbitFourier.lean#L445), lines 233–235 and 445–449, defines the kernel by local triviality everywhere and requires, for every fixed point z, the real equality

$$
\tau([z])\,\operatorname{Nat.card}(\mathrm{homKernel}(h,z))
=\operatorname{Fintype.card}(B).
$$

This is exactly the numerical endpoint once the fixed points, all localizations, weights and finite group are identified. Use $B=\operatorname{Pic}(H)$ or the normalized Brauer quotient via CTX Proposition 2.10(ii), p. 318, for semisimple simply connected ambient G and connected H. The model neither defines τ as a Tamagawa volume nor mentions the middle fundamental group. Infinite kernels give Nat.card zero, impossible against the positive cardinality of a finite additive group. Lines 453–485 use the premise for multiplicity and positivity. Dependency row **hom-orbit-mass** (4005) remains open even though rows 4020–4021 record conditional deductions.

**Suggested addition after (13.7).** Cite Rosengarten §1.2, (1.3), for the number-field extension, Borovoi–Daw–Ren Proposition 3.1 for localization, and CTX Proposition 2.2 for Picard pullback. State that the integral character lattices agree, the log-kernel quotient has split-unipotent fibers of mass one, and the self-dual choice on p. 19 already incorporates the discriminant. This is a citation and proof clarification. Keep the Lean application open.

**Limits and review.** The original Sansuc [67], Kottwitz [44,45], printed Kaletha [41], Mostow and Oesterlé proofs were not independently inspected. The route above uses the identified replacement statements and explicit deductions. Three separate reviewers checked the cohomology and Picard steps, the number-field extension and quotient argument, and the additive/discriminant comparison. Bootstrap integration is requested for this report only.
