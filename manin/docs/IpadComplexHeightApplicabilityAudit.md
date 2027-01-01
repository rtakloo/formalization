# Complex height tests on the unfolded side of (15.1)

Issue 22 · [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1#page=75),
Corollary 14.6 pp. 75–76 and Proposition 15.1 p. 76 ·
[HomPeriodComplexHeight.lean at ffd5a8c5cf28cdf7e6777acb3e1176da51e0bd44](https://github.com/rtakloo/formalization/blob/ffd5a8c5cf28cdf7e6777acb3e1176da51e0bd44/manin/Manin/HomPeriodComplexHeight.lean).

**Disposition.** The complex-height specialization left open in the
[issue 15 audit](IpadComplexPeriodSourceAudit.md) is present at this pin.
The only change under manin/Manin from 824b56de89524b366a00b42638e0d0c2e801b98d
is the added file. The result is conditional period replacement. It does
not establish the identity of the smoothed counting sum with (15.1).
No manuscript correction identified.

## The exact target

Write $W=\mathbb R^r$, $Z$ for the character space and $J$ for the
continuous linear equivalence from the real continuous dual of $E$ to
$W\times Z$. Put $(t_D,t_Z)=Jt$. Lines 36–46 define the period sum
$A_P(t)$ and the orbit sum $B(t)$ with outer operation
$\sum_z\tau_z\int_{\Omega_z}\phi(\xi y)(\cdots)\,d\nu(y)$.
The respective inner expressions are
$$
 \int_Z\psi(J^{-1}(u(y)-t_D,a-t_Z))P_z(y,a)\,da,\qquad
 \int_Z\psi(J^{-1}(u(y)-t_D,a))\,da.
$$
Here $\Omega_z$ is the range of the action at $z$ in the application.
For $P=1$, Haar translation removes $t_Z$ (68–83). This identity of
Lean's totalized integrals by itself certifies no convergence. Translating
with a varying period would also shift its argument.

For $P=D.\mathrm{period}(\Psi)$ the conclusion of hom_model_height_replace
(245–283) is
$$
 A_P(t)-\left(\int_X\Psi\,dx\right)B(t)\longrightarrow0
 \quad\text{along deepFilter}(C).
$$
Identify $C$ with the effective cone and require $t(L)\to+\infty$ for
each nonzero $L\in C$. The model's $X$ here denotes the ambient quotient
$[G]$, distinct from the compact adelic target $A=X(\mathbb A)$ of $\phi$.
The conclusion bounds a difference. It asserts no separate limit for $B(t)$.

## New steps and their hypotheses

* Lines 91–154 apply the previous real-height bound to the continuous
  compactly supported components $g=\Re\psi$ and $h=\Im\psi$. The
  decomposition is $A_P[\psi]=A_P[g]+A_P[h]i$ with the same complex
  $\phi,P$, chart, center and weights. The component sums may themselves
  be complex. Inner integrability for every orbit point, outer integrability
  of the inner integral on each orbit and summability of weighted orbit
  terms justify linearity at all three levels. The norm of the sum is
  bounded uniformly in $t$ for fixed data.
* Lines 159–188 separately give integrability at both levels with the
  norm **inside**, summability and a uniform bound for
  $\sum_z\tau_z\int_{\Omega_z}\int_Z|\phi\,\psi\,P_z|\,da\,d\nu$.
  The argument also applies the split result to complex embeddings of
  the three norms. This stronger statement controls absolute tests.
  Lines 192–206 split $B$ by using the constant period.
* These statements use countable orbit indices, finite-dimensional real
  Borel $Z$, measurable $Y$, compact $A$ with measurable opens, continuous
  $\phi$ and continuous compactly supported $\psi$. The supplied
  AdelicData includes the chart, Haar measures, lattice scaling, measurable
  $\xi,u$, projected volume bound and untwisted limit (AdelicData.lean
  21–46). The splitting does not use all these fields.
  Of HomPeriodInputs the splitting needs measurable orbits and pointwise
  lifts of $(y,a)$ only.
* Require finite additive Brauer groups and HomBrauerBridge (measurable
  multiplicative open evaluations, compactification evaluations and
  compatible injective restriction), $\tau_z\ge0$, and pointwise HasSum
  $\sum_z\tau_z1_{\Omega_z}(y)=\sum_{b\in B_U}ev_U(b,y)$ in complex
  scalars. This is the input (13.6), Lemma 13.3 pp. 67–68. Overlapping
  orbits count with multiplicity. For abstract periods require joint
  measurability on $Y\times Z$ for each $z$ and one bound at all
  $(\mathrm{act}_z(g),\mathrm{chr}_z(g))$. Lifts extend that bound over
  the integration fibers. No global off-orbit bound is needed.
* Lines 213–236 additionally take finite height index set $S$, nonzero
  classes $L_V\in C$, the full geometric inputs and two HomPeriodLimit
  assumptions for the components of $P$ with means $\Re m,\Im m$.
  The model theorem instead invokes hom_model_sum_replace twice, once per
  component of **the height test**. Real equidistribution for quotient
  tests supplies the period component limits via the earlier module.
  Measurable projection, jointly measurable lifts, measurable multiplication
  and the probability model give measurable periods bounded by the supremum
  of continuous compactly supported $\Psi$. The mean exists since $dx$
  is finite on compact sets. Its normalization remains to be identified.

## Obligations to instantiate the result

1. **Quotients and measures (pp. 65–67).** Realize $O=U(F)/G(F)$,
   $Y=U(\mathbb A)$, the group $G(\mathbb A)$ and its measurable projection to
   $[G]$ with Tamagawa $dg$. Supply HomPeriodModel (HomPeriodComplex.lean
   376–395) for $Q_z=G_z(F)\backslash\ker\mathrm{Log}_z$, with section
   measurable into the ambient group, descent, invariant right translations
   and probability $d\bar h$. Verify the stabilizer fibers and the minus
   sign in (13.2). Separately supply a measurable simultaneous lift on
   $Y\times Z$ over the orbit. Pointwise surjectivity alone gives no
   such map. Match $d\nu$, $da$ dual to the integral character lattice
   and the exterior mass $\tau_z=\tau(G_z)$ exactly once.
2. **Real dynamical input (pp. 69–76).** Supply Theorem 14.4's final
   period assertion for every real compactly supported continuous test,
   including the passage from simply connected covers on p. 75. Fix one
   admissible place before the sequence, with split group and strongly
   isotropic derived stabilizers throughout, and all $m_V\to+\infty$.
   HomPeriodApplication.lean 27–56 also requires the integral-point
   isotropy implication, comparison (14.2), uniform small tails of the
   corrections and a place with uniformly small deletion loss for each
   tolerance. Match Lemmas 14.1–14.2, (3.1) p. 21 and (3.6) pp. 26–27.
   With these inputs the Corollary 14.6 box error controls the tested
   error by $\|\phi\|_\infty\|\psi\|_\infty$ times the absolute deviation
   on a fixed box containing the charted support.
3. **Unfolding (pp. 18–19, 27–28, 65–69, 76).** Periodize a nonnegative
   finite-level compactly supported continuous bump of integral one and
   prove $\int_{[G]}\Psi_f\,dg=1$. This concerns the mean. Identify
   $\lambda_z(\gamma k)=h_k(z\cdot\gamma)$ and the inverse height
   $e^{-\kappa(\lambda_z)}$ with the prescribed metrics in case (H).
   Use (13.8) and (13.4) first on absolute tests, then extend by
   integrability. The density $e^{h_z(g)}$ in (13.5) cancels that inverse
   height and the affine character change has absolute Jacobian one.
   The abstract norm estimate alone does not transport the measures or
   yield $S_{t,f}=A_P(t)$.
4. **After replacement (pp. 29, 76).** To obtain (4.7), still pass to
   Brauer phases using (13.6), control nonextending phases by Proposition
   3.1, identify (2.5) and $i_U=1$, and carry the complex marginal through
   the comparison mean. This last extension falls outside the pinned file.

Two independent readings covered the new analytic premises and the
manuscript identifications respectively. This is source inspection only.
The arithmetic and dynamical inputs are cited as v1 requirements. No
external proof of those inputs was used or verified, and no Lean build was run.
