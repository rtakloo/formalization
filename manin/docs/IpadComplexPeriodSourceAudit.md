# Complex periods and the scope of the replacement in (15.1)

[Issue #15](https://github.com/rtakloo/formalization/issues/15) · Source comparison only, without Lean execution.

**Finding.** The complex period reduction handles both components of a fixed complex Ψ from real sequential equidistribution. The general tested estimate even allows complex multipliers. The specialized sum at this pin still takes a real height test ψ. The missing complex-height specialization and the arithmetic realization of (15.1) are application gaps. I find no required correction to the statement of Corollary 14.6 or Proposition 15.1.

## Sources and scope

- [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1), v1 stamp 22 December 2026, paper dated 18 December. Printed pp. 1, 3, 21, 26–29, 65–76. I use the manuscript's statements of the geometric, measure and dynamical inputs. I did not independently verify their external proofs or use another edition of the paper.
- [HomPeriodComplex.lean](https://github.com/rtakloo/formalization/blob/824b56de89524b366a00b42638e0d0c2e801b98d/manin/Manin/HomPeriodComplex.lean) and [ClaudeHomPeriodComplex.md](https://github.com/rtakloo/formalization/blob/824b56de89524b366a00b42638e0d0c2e801b98d/manin/docs/ClaudeHomPeriodComplex.md) at 824b56de89524b366a00b42638e0d0c2e801b98d. Unqualified lines below refer to that Lean file.
- [Bootstrap](https://github.com/rtakloo/formalization/tree/804581779aecf9d1e3937139a010a02005d8e130/manin) at 804581779aecf9d1e3937139a010a02005d8e130, the initial tip, lacked the complex module and note. At the [publication check](https://github.com/rtakloo/formalization/tree/f60f4497a30e4a8fbb1958ad7e92c9ddba03d1f2/manin) bootstrap had advanced to f60f4497a30e4a8fbb1958ad7e92c9ddba03d1f2. Its HomPeriod*.lean files and ClaudeHomPeriodComplex.md match the Claude pin exactly. Lines 4074–4075 keep real equidistribution and measurable lifts open. Register lines 4076–4097 record the new lemmas and conditional reductions as checked. Dependencies.tsv lines 3586–3588, 3604, 3939 and 3977 still distinguish the open model, unfolding, equidistribution, actual replacement and geometric inputs from conditional reductions. No inference about subsequent changes.

## 1. The precise real input

Keep case (H) of p. 1, including semisimple simply connected G, connected reductive H and spherical derived group. V1 p. 3 defines C and C_c with complex values. Theorem 14.4, p. 72, first treats pushforwards from simply connected covers. **HomRealEquidistribution** (507–511) needs the theorem's final assertion for the full (13.3) periods, restricted to real continuous compactly supported tests. The averaging over the kernel quotient at the end of the proof on p. 75 matters.

For each such real test, fix one finite place where G splits and each derived stabilizer in the sequence is strongly isotropic. For any sequence of representatives and translates satisfying these conditions and (14.4), meaning every selected height tends to positive infinity, the period at the translated point and its character coordinate tends to the integral of the test against dx. This is the quantifier order of **HomPeriodLimit** (HomPeriodApplication.lean 27–31). The model must interpret the admissible places, predicate and heights accordingly. The limit assumes neither an orbit sum nor an integrated estimate. It is a genuine input, not the conclusion of Corollary 14.6.

V1 pp. 75–76 choose a sufficiently large good place splitting G and H for each tolerance, then keep it fixed in the contrary-sequence argument. Integrality there and smooth lifting give a split derived stabilizer, sufficient for strong isotropy. Corollary 3.4 (3.6), Lemma 14.2 (14.2) and its uniform tail control the discarded mass. On the retained region the finitely many heights differ from their pairings with t by bounded errors. Lemma 14.1 supplies nonzero effective classes, so the required divergence follows. Proposition 3.1 (3.1) and Lemma 13.3 (13.6) control projected volumes and multiplicity. These enter through **HomPeriodInputs**, the volume and multiplicity bounds and the divergence hypotheses. Only fixed tests and a fixed box are at issue.

## 2. The quotient period and its measurable realization

Let $P_z(y,a)$ denote the (13.3) period of Ψ and $m=\int_{[G]}\Psi\,dg$. There are two distinct choices of representatives.

1. **HomPeriodModel** (376–395) supplies the kernel quotient, a section whose composite into the ambient group is measurable, descent of the projection, and measure-preserving right translations on a probability space. The fiber and shift rules implement (13.2). Lines 410–437 choose a lift if one exists, give zero otherwise, and identify the integral at every lift by right invariance. Probability gives the sup bound. The actual section and invariant probability are data to construct.
2. **HomMeasurableLift** (470–473) requires a measurable map on the entire product realizing both coordinates over the orbit. Mere existence of a lift at every point is insufficient. With this map, measurable orbits, projection, multiplication and test, **hom_model_measurable** (477–503) integrates a jointly measurable function over the fixed probability quotient and extends by zero off the orbit.

For the intended second choice, patch the local sections of Proposition 13.1, p. 66, on countable Borel pieces with integral lifts at almost all places. For a resulting section $s_z(y)$ and a right inverse $b_z$ of the logarithm from archimedean split directions (p. 65), use

$$
\sigma_z(y,a)=b_z(a_z(s_z(y))-a)\,s_z(y).
$$

The minus sign follows from (13.2). Extend by identity off the measurable orbit. Borel patching, the restricted-product map and the logarithm section still require verification in the actual model. The ambient projection and dx also require identification with the actual quotient and Tamagawa measure. Finiteness on compact sets does not specify probability normalization.

## 3. What converges and which integral it represents

Lines 445–464 and 519–534 use integrability of the bounded tests on the probability fibers and compactly supported tests against dx. The real and imaginary projections commute with these integrals. Both component tests are continuous and supported inside the same compact set. Thus the real input gives sequential limits for the components of P with means the components of m.

**Main route.** Lines 28–38, 58–61, 147–160 and 542–557 apply the real mean estimate once to the real function $\|P-m\|$ with limit zero and bound $C+\|m\|$. They do not identify this norm with the period of an absolute value. The resulting deviation (42–46) is

$$
\sum_z \max(\tau_z,0)\int_{\Omega_z}^{-}\int^{-}
  1_B((u(y),a)-t)\,\|P_z(y,a)-m\|\,da\,d\nu(y).
$$

Here the superscript denotes Lean's nonnegative lower integral. **hom_model_mean** takes a bounded set B, with no measurable-lift assumption, no measurable-box assumption and no sign hypothesis on τ. Negative values are clipped by ENNReal.ofReal. For the manuscript interpretation take actual nonnegative Tamagawa weights, a bounded Borel box, measurable u and jointly measurable periods, and the specified Haar measures. Use the finite-dimensional Borel coordinates and countable orbit set. Closed bounded boxes are compact here. Half-open measurable boxes work too. Changing an arbitrary box to its closure need not preserve its integral.

**Component route.** Lines 74–141 and 164–179 bound each component deviation by the complex deviation and bound the latter by the sum of the component deviations. The upper bound uses measurable summands, Borel second-countable coordinates and s-finite da. Lower-integral subadditivity cannot simply be assumed. With these hypotheses the two vanishing statements together are equivalent to complex vanishing. The norm route avoids this extra step but does not supply missing measurability.

## 4. What the tested replacement leaves open

**Abstract estimate.** Lines 186–255 split the period under the integrals and sum using absolute convergence. **hom_complex_replace** permits a measurable complex multiplier θ, uniformly bounded and zero outside one fixed-radius translated ball at each center. For bounded continuous φ on the compact ambient space and complex compactly supported continuous ψ, take

$$
\theta_t(y,a)=\phi(y)\psi((u(y),a)-t)
$$

in manuscript coordinates. Use the coordinate chart in Lean. The product of sup norms bounds θ, and the image of the compact height support lies in one ball. The same support bound works for both components. The error is controlled by this bound times the weighted deviation on the ball. No uniformity in shrinking bumps is implied.

**Specialization.** Lines 287–300, 304–321, 341–368 and 561–583 have complex Ψ and φ but real height test g. The last theorem requires a measurable lift, nonnegative weights, (13.6) as **horb**, the Brauer and adelic interfaces, and nonzero effective classes. It gives convergence to zero of the difference between the sum with periods and m times the marginal orbit sum along the deep filter. Both terms are already unfolded. The boundedness theorem gives inner integrability, outer integrability of the inner integral, summability of the weighted integrals and a uniform bound on the norm of the total.

**Suggested qualification of the note, Limits 3–4.** The real nonnegative bump of §4 makes the *period* real in Proposition 15.1. It places no reality restriction on ψ in (4.1) or (15.1). To cover v1, either specialize the abstract complex θ estimate and extend the marginal identity, or apply the real-height result to $\Re\psi$ and $\Im\psi$ and add the latter times i. Justify linearity in the smoothed sum, both integrals and convergent orbit sum, the marginal $\psi_D(w)=\int\psi(w,a)\,da$ and the comparison (4.7). Translation invariance removes the last coordinates of t without a new factor. This specialization is absent at the pin.

## 5. Exact identity still required

For a fixed nonnegative finite-level compactly supported continuous f of unit Tamagawa integral, p. 28 periodizes over rational points. Unfolding against the counting-measure quotient gives $\int_{[G]}\Psi_f=1$. It is the **mean** that is one. For $x=z\cdot\gamma$, use $\lambda_z(\gamma k)=h_k(x)$ and the full anticanonical pairing on p. 76. Apply (13.8), pp. 68–69, and (13.4), pp. 66–67, first to the nonnegative absolute tests. In (13.5) the exponential cancels the inverse height. The character coordinate change has absolute Jacobian one for the dual lattice measure da. The kernel probability in (13.3) leaves exactly one exterior factor $\tau(G_z)$.

If the support lies in a product ball of radius R, (13.6) bounds multiplicity by N and (3.1) bounds projected mass by $M_R$. The total integral of absolute values is bounded by

$$
N M_R\,da(\overline B_Z(0,R))\,\|\phi\|_\infty\|\psi\|_\infty\|\Psi_f\|_\infty.
$$

This stronger control justifies passage to complex tests. Use the positive majorant or the norm-integral estimate inside HomPeriodApplication.lean 329, since a bound on the norm of a total alone allows cancellation. The actual disintegration, unfolding and mean identification remain separate. HomPeriodApplication.lean 625–646 takes the identity with periods present as **hu**. The new **hom_model_sum_replace** neither assumes nor proves that equality. The later Brauer reduction and vanishing of nonextending phases on p. 76 are also needed for (4.7).

**Disposition.** Retain the conditional reduction. Keep the actual quotient, real equidistribution, integral identification, complex-height specialization and unfolding obligations explicit. Two independent reviewers separately checked the component and measurability argument and the height-test and unfolding comparison. Bootstrap integration is requested for this document only.
