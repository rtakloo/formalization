# Lemma 13.3 and the arithmetic inputs to the orbit sum

[Issue #13](https://github.com/rtakloo/formalization/issues/13) · Independent source audit, no Lean execution.

**Finding.** Cite CTX Theorem **3.1** for HomPairing.exact and Proposition **2.9**, diagram (2.4), for local evaluation. Theorems 3.2(ii) and 3.3 cited in v1 suffice for the support argument but do not themselves state the full exactness required by the model. I find no sign, coefficient or weight correction to (13.6). The arithmetic content of (13.7) remains an input. The connected nonreductive case needs the reduction below.

## Checked texts

- [Manuscript v1](https://arxiv.org/pdf/2612.37749v1), pp. 19–21, 64–68, especially Lemma 13.3, pp. 67–68. At p. 64 the stabilizer hypothesis is relaxed for the remainder of §13. Keep F a number field and G connected semisimple simply connected. H is a connected linear F-subgroup. Sphericity is unnecessary here. Disconnected stabilizers are outside this argument.
- [Colliot-Thélène and Xu, Compositio Math. 145 (2009), 309–363](https://doi.org/10.1112/S0010437X0800376X), published Cambridge PDF [27], printed pp. 313–314, 317–320. [Kaletha, IHÉS Summer School 2022 author notes](https://www.math.uni-bonn.de/people/kaletha/stfclg.pdf), §6.1 p. 24 and Appendix B pp. 132–133, 136–137. This is author pagination, not that of the AMS 2025 edition [41].
- [HomOrbitFourier.lean](https://github.com/rtakloo/formalization/blob/8e830a995e7da82ba9b1e2c7e90fa261a62cdb76/manin/Manin/HomOrbitFourier.lean) and [Claude’s report](https://github.com/rtakloo/formalization/blob/8e830a995e7da82ba9b1e2c7e90fa261a62cdb76/manin/docs/ClaudeHomOrbitFourier.md) at 8e830a995e7da82ba9b1e2c7e90fa261a62cdb76. [Bootstrap register](https://github.com/rtakloo/formalization/blob/a4f6d00c17c217c73fd65a406d8decd18df68545/manin/Dependencies.tsv#L3938) at a4f6d00c17c217c73fd65a406d8decd18df68545 has **hom-brauer-orbits** open. The application file is new relative to that pin. All line references below use the Claude pin.

## From a local point to a character

**Conventions.** CTX uses the left action on G/H and the right H-torsor G → G/H. Inversion carries v1's H\G to G/H and carries the fiber action $k*h=h^{-1}k$ to ordinary right multiplication. For $y=o\cdot k$ over an algebraic closure, take $g=k^{-1}$ in the Lean left action. Lines 83–103 give $g^{-1}\sigma(g)=k\sigma(k)^{-1}$, exactly the element h with $k*h=\sigma(k)$. Use compatible embeddings of algebraic closures for restriction at every place. The locally constant cocycles of lines 28–55 model continuous cocycles with discrete geometric points. HomPlaces (175–185) still needs these actions, transitivity over the closures, equivariance, continuity and fixed-point identifications in the arithmetic setting.

**Which group?** CTX Proposition 2.9, p. 317, identifies the finite Pic(H) with central extension classes by the multiplicative group. Proposition 2.10(ii), p. 318, uses semisimple simply connected G and connected H to identify Pic(H) via the torsor boundary with the subgroup of Br(U) vanishing at o. Projection identifies this with the full Br(U)/Br(F) since o splits constants. Restricting to the algebraic Brauer group could lose classes (Remark 2.11). Use B = Pic(H) and this isomorphism for v1 p. 21. Fintype B assumes finiteness in Lean.

**Which map?** For b in Pic(H) restrict its extension to the local field and write $\partial_{b_v}$ for its connecting map. CTX pp. 313–314 and the top square of (2.4), p. 317, give

$$
(\delta_{\rm tors}(G)b)(y_v)=\partial_{b_v}([G_{y_v}^{\rm fiber}])\in {\rm Br}(F_v).
$$

Here the argument is the torsor fiber over the point, not its stabilizer group. Choose the torsor map consistently on both sides. The local factor is $\exp(2\pi i\,{\rm inv}_v\partial_{b_v}(a_v))$ with the positive sign of p. 21. Linearity in b and the trivial fiber class give zero, add and trivial in HomPairing (382–390). This gives a termwise identification for homEval (394–400) once the arithmetic data are supplied. Equality of orthogonality loci alone would not detect inversion of every phase.

## Exactness, support and integral lifts

1. **Theorem 3.1, p. 319.** For connected linear H over a number field the following sequence of pointed sets is exact in the middle.

   $$
   H^1(F,H)\longrightarrow\bigoplus_v H^1(F_v,H)
   \xrightarrow{\ a\mapsto[b\mapsto\sum_v{\rm inv}_v\partial_{b_v}(a_v)]\ }
   {\rm Hom}({\rm Pic}(H),\mathbf Q/\mathbf Z).
   $$

   The middle term means families trivial almost everywhere, including all infinite places. It need not be an abelian group. No right surjectivity is required. Exponentiation embeds Q/Z in the circle, so vanishing for every b is equivalent to the finite product being one for every b. This is precisely the quantifier over **all** such families in HomPairing.exact, including families not given in advance by points. Global reciprocity gives the reverse direction. CTX diagram (3.1) and Theorem 3.2(i),(ii), pp. 319–320, give inclusion and then equality of kernels on adelic points under the additional assumptions on G.
2. **Hasse input.** A global H-class supplied by exactness for a family of transporter classes maps to a G-class trivial in every completion. HomHasse (228–231) requires only trivial kernel for G. The Kneser–Harder–Chernousov theorem applies to this simply connected semisimple G. No vanishing of every real local class is required. CTX p. 320 explicitly states applicability before Theorem 3.3, and Kaletha §6.1 records the simply connected case. Theorem 3.3 needs connected linear G and connected H with trivial localization kernel for G. It supplies a rational M and one adelic translating element. No weak approximation hypothesis enters. Conversely a translated rational point has the local classes of a global torsor. Lines 116–159, 212–258 and 429–445 reconstruct this argument conditionally.
3. **Restricted product.** Use the good models of CTX p. 319 after removing finitely many places, including infinity. Spread out the smooth torsor with connected stabilizer fibers and separated quotient. By the proof of Theorem 3.2(iii), p. 320, an integral fiber is trivial over the integer ring by Lang over the finite residue field and smooth Hensel lifting. Lifts of two points give an integral translating element by taking their quotient. This is uniform in the pair at each good place. Each rational point is integral off its own finite set. Take C at good places to be the integral group inside local fixed points, with fixed subgroups also at the exceptional places. Lines 295–336 assume precisely the needed rational integrality, fixedness and cofinite transitivity to assemble one restricted family from local witnesses. Lines 402–428 then justify finite support and the character law. Arbitrary local witnesses alone do not ensure adelic membership.

## Stabilizer mass and the nonreductive step

**Checked reductive statement.** Kaletha Definition B.0.2, p. 132, uses counting measure on rational points, the kernel of the adelic log characters and Lebesgue measure of covolume one for the lattice dual to the F-character lattice. The opposite quotient convention agrees by inversion on the unimodular kernel. On p. 133 the Sansuc formula preceding Theorem B.0.4 and that theorem give, for connected reductive R,

$$
\tau(R)\,\#\ker^1(F,R)=\# {\rm Pic}(R)=\#((\pi_1(R)_{\Gamma_F})_{\rm tors}).
$$

Take torsion **after** coinvariants. The kernel is finite and uses all places. Corollary B.0.5 gives inner invariance of τ. B.0.3 gives mass one for G only under its semisimple simply connected hypotheses. It cannot replace the stabilizer formula.

**Application argument, not a further assertion of B.0.4.** For J equal to H or a rational stabilizer, write $J=N\rtimes R$ using a Levi subgroup in characteristic zero, N the unipotent radical and R identified with the reductive quotient.

- N and its twists by R-cocycles are split unipotent. Successive additive quotients have trivial first cohomology. The section gives surjectivity on H¹ and the twisted fiber argument gives injectivity, compatibly over F and all completions. Thus the localization kernels have equal cardinality. As a variety J is a product of R with affine space. Picard homotopy invariance for smooth R identifies Pic(J) with Pic(R).
- Characters and the convergence factors descend to R. On the log kernel the adelic absolute determinant of the R-action on Lie N is one because it is the norm of an F-character. Disintegrate the rational quotient there over the R-kernel quotient with unipotent fibers. A rational product frame and compatible local measures give the product volume, with no modulus left on that kernel. Successive additive fibers have covolume one, so $\tau(J)=\tau(R)$. This does not assume unimodularity of the full adelic group. Use v1 p. 19 self-dual volumes, incorporating the discriminant once. Do not add the external discriminant of Kaletha B.0.7 on top of these volumes (compare the unit finite volumes in Example B.0.8, pp. 136–137). In v1 pp. 65–67 the probability period divides by the stabilizer mass, which reappears once outside in (13.4).
- For $z=o\cdot k$ rational, conjugation by k identifies its stabilizer with H over the closure (v1 p. 65). Descent differs by inner conjugation from the transporter cocycle above. The induced twist on the reductive quotient preserves the Galois module of the algebraic fundamental group since inner automorphisms act trivially there. Apply the reductive formula to both quotients. This yields the common right side #Pic(H) in (13.7) without identifying individual local stabilizers over F.

These steps explain why the extension in v1 p. 68 fits the normalization. The Levi, twisted cohomology, Picard and measure arguments still require arithmetic implementation. I did not independently verify original editions of Sansuc [67] (1981), Kottwitz [44,45] (1984, 1988), Chernousov [24] (1989, E8 case) or the printed [41]. The Hasse and mass checks rely on the explicit statements in the editions above.

## Coefficients and scope of the reduction

For any represented adelic orbit Ω, rebase at each rational representative z in it. The transporter bijection and Hasse input in hom_near_equiv (267 onward) identify its rational orbit set with the localization kernel for that z. HomMass (447–449) already requires the full numerical equality (13.7) with an arbitrary weight function. An infinite kernel would have Nat.card zero, impossible for a nonempty finite group B. Consequently lines 453–487 obtain the same positive weight #B divided by the multiplicity for every representative. Their sum is #B. Off the represented set it is zero. On the other side a character summed over B gives #B exactly on the orthogonal locus and zero elsewhere. Thus hom_orbit_fourier (489–530) has coefficient one per b and no division by #B. The finite example has trivial kernel and does not test higher multiplicities.

The pointwise identity is derived in the abstract model. The integrated version (534–546) additionally assumes countability, measurable orbits, an integrable test and HomBrauerBridge. Neither constructs actual Brauer evaluations or Tamagawa measures. Keep the bootstrap arithmetic row open. Suggested citation clarification only: add CTX (2.4) for individual phases and Theorem 3.1 for full local-global exactness when documenting the reduction.

A separate reviewer independently checked v1, both pins, published CTX and Kaletha Appendix B, including the transporter sign, exactness quantifier, restricted product, inner twist and coefficient calculation. No Lean proof or build was attempted.
