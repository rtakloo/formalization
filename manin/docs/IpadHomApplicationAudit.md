# From actual homogeneous orbits to Proposition 15.1

Issue 29 · [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1#page=65)
· [Claude 88c013d06300411347c3a345ddc8b7e868fe6b57](https://github.com/rtakloo/formalization/tree/88c013d06300411347c3a345ddc8b7e868fe6b57/manin/Manin)
· [bootstrap 8247eca663041761570d7f9622bed5786162594b](https://github.com/rtakloo/formalization/tree/8247eca663041761570d7f9622bed5786162594b/manin).

**Verdict.** Both pins cover the conditional replacement of periods for
complex height tests. Claude additionally carries those tests through the
comparison with (4.4), including the smoothed error (4.7). Neither pin
constructs the arithmetic instance. In particular, a statement comparing
two already unfolded expressions cannot provide the unfolding premise.

The Hom modules differ only by the addition of HomComparisonComplexHeight.lean
(abbreviated CH below) and example-instance changes in HomBrauerBridge
and HomOrbitFourier. Bootstrap imports HomPeriodComplexHeight. I found
no import of CH in Claude's Manin.lean or Manin submodules. The comparison
below credits its source declarations only. Bootstrap still marks
h-openperiod-application and theorem2-H open.

## 1. Realize the quotient before using an orbit sum

Use case (H), p. 1, over a number field with simply connected semisimple
$G$, connected reductive $H$ and spherical $[H,H]$. The relaxation to
connected stabilizers on p. 64 concerns §13. It does not relax §14.
Index the countable sum by $U(F)/G(F)$ and let $\Omega_z=zG(\mathbb A)$.
Several rational orbits can give the same adelic orbit.

**Coordinates and density.** On pp. 65–67, (13.1)–(13.5), write
$\lambda_z(g)=(u(zg),a_z(g))$ and
$a_z(hg)=a_z(g)-\mathrm{Log}_z(h)$. Identify the denominator of the
unfolded quotient with $G_z(F)$ acting on the left. HomApply.lean 11–40
assumes a measurable parametrization $s$ with
$b(s(y,l,q))=(y,a_0(y)-l)$ and measure identity
$$
 dg=e^{h_z}\,\tau_z\,s_*\big((\nu|_{\Omega_z}\otimes da)\otimes\pi_z\big).
$$
Here $l$ is the stabilizer logarithm, $\pi_z$ is probability on
$[G_z]^1=G_z(F)\backslash\ker\mathrm{Log}_z$, and $\tau_z=\tau(G_z)$.
Supply the right Haar disintegration on the actual restricted product,
s-finite factors, measurable maps and the quotient by counting measure.
The horizontal Jacobian and rational scalar in (13.5) must produce
$h_z=\kappa(\lambda_z)$, with the full anticanonical pairing. Use (2.3)
on p. 20 with the stabilizer character factors. The trace self-dual
convention on p. 19 already includes the discriminant factor. The
translation and reflection of lattice-dual $da$ preserve measure.
The conditional integral identities cancel the inverse exponential.
The complex version needs integrability and finite strictly positive
mass, converted to a real weight. Exactly one exterior $\tau_z$ survives.

**Two selections.** HomPeriodComplex.lean 376–437, 470–503 requires
a kernel quotient section measurable into the group, descent, invariant
probability translations and the fiber and shift rules. Separately,
HomMeasurableLift needs a measurable representative on the full product
realizing both coordinates over the orbit. Given an orbit section $s_z(y)$
and logarithm right inverse $d_z$, the candidate is
$d_z(a_z(s_z(y))-a)s_z(y)$. Prove Borel patching, integral lifts
at all but finitely many places, and measurable
extension off the orbit. Pointwise surjectivity in HomPeriodInputs alone
does not do this. Verify measurable projection to $[G]$, multiplication,
and that its locally finite measure is the intended Tamagawa probability.
These are the actual hom-period-model, hom-measurable-lift,
hom-right-haar-data and hom-unfold-application obligations.

## 2. Lemma 13.3, pp. 67–68

* HomOrbitFourier.lean 175–185, 228–231, 295ff needs geometric points,
  compatible localization, fixed points, the Hasse kernel for $G$ at
  all places and good-place integral transitivity. Match its left action
  by inversion from $H\backslash G$ to $G/H$. The transporter cocycle
  for $y=o k$ is $k\sigma(k)^{-1}$ in this convention. Match evaluation
  at the base point and the positive exponential in v1 p. 21.
* HomPairing.exact (382–390) concerns **all** almost everywhere trivial
  local families. For connected linear $H$, [Colliot-Thélène–Xu,
  Compositio 145 (2009)](https://doi.org/10.1112/S0010437X0800376X)
  [27], Prop. 2.9 and diagram (2.4) p. 317, Prop. 2.10(ii) p. 318 and
  Thm. 3.1 p. 319 supply the pairing, full $\mathrm{Pic}(H)\simeq
  \mathrm{Br}(U)/\mathrm{Br}(F)$ and middle exactness. Thms. 3.2(ii)
  and 3.3 p. 320 give the adelic support criterion with trivial localization
  kernel for $G$. Weak approximation is unnecessary. Supply the actual
  pairings, continuous cocycles, Hasse principle and product evaluations.
* HomMass (447–449) takes (13.7) as input at every representative.
  [Kaletha, IHÉS 2022 author notes](https://www.math.uni-bonn.de/people/kaletha/stfclg.pdf#page=132),
  Def. B.0.2, Thms. B.0.3 and B.0.4 and Cor. B.0.5 pp. 132–133 distinguish
  $\tau(G)=1$ from the reductive stabilizer formula
  $\tau_z\#\ker^1(F,G_z)=\#(\pi_1(G_z)_{\Gamma_F})_{\rm tors}
  =\#\mathrm{Pic}(H)$. Take coinvariants before torsion. Identify the
  inner twist, all-place kernel and the same kernel measure as above.
  For the broader connected linear scope use the split radical reduction
  in [Rosengarten, Oberwolfach Report 21/2017](https://doi.org/10.4171/OWR/2017/21),
  pp. 1313–1314, Thm. 1 (1) and discussion of (2), and verify measure
  compatibility as detailed in [the mass audit](IpadStabilizerMassSourceAudit.md).
* Lines 453–495 then derive finite multiplicities and the pointwise
  HasSum identity (13.6). Transport the abstract orbits and homEval to
  the actual measurable sets and phases. The nonnegative weights bound
  multiplicity by $\#\mathrm{Br}_U$. No disjointness of the $\Omega_z$
  or unit stabilizer weights may be assumed.

## 3. Theorem 14.4 and Corollary 14.6

HomPeriodApplication.lean 27–56 and HomPeriodComplex.lean 507–557
require the **final** assertion of Theorem 14.4 (pp. 72–75) for each
real compactly supported continuous quotient test. Fix a common finite
place before the sequence, with $G$ split and each derived stabilizer
strongly isotropic there. All selected heights must tend to infinity.
The limit is the integral against $dg$. Real and imaginary parts then
handle complex quotient tests.

[Gorodnik–Oh, arXiv:0803.1996v3](https://arxiv.org/pdf/0803.1996v3)
[34], Def. 1.6 and Thm. 1.7(2) pp. 7–8 classify a probability limit
of translates of the simply connected cover measures, level by level.
The ambient cover condition is automatic here. The common strongly
isotropic place matters. Centralizer anisotropy would enter part (1)
or the additional semisimplicity assertion, neither used for this step.
Still realize the one-place polynomial alternative (Thm. 7.2 p. 47,
§7.3 pp. 46–48) with level and constant coordinates as in v1 Lemma 14.3,
prove tightness, exclude a proper limiting subgroup and pass from levels
to all tests. Page 75 also needs invariance of (14.1) under kernel
translations via the norm character. Apply the sequence assertion to
arbitrary such translates and average over the kernel probability to
obtain (13.3). Classification alone does not yield this period assertion.

For pp. 75–76 supply the finite family of nonzero effective $L_V$
from sphericity (Lemma 14.1), scalar-sensitive heights (14.1), the
uniform comparison and translated-box tightness of corrections in
Lemma 14.2 (pp. 69–71). For each radius and tolerance choose one good
split place with small loss uniformly in the center, using the splitting
prime input, (3.6) pp. 26–27, Lang and smooth lifting. Keep it fixed
in the contrary sequence. With (3.1), measurable heights and bounded
multiplicity the abstract hom_model_mean gives integrated absolute
deviation for a fixed bounded box and fixed test as the selected pairings
diverge. Check positivity when converting real weights to extended
nonnegative masses. Uniformity on retained lifts does not quantify
over varying tests.

## 4. Two different conclusions at the Claude pin

**Already unfolded.** HomPeriodComplexHeight.lean 68–83, 91–206,
245–283 proves the conditional constant-period shift, component split,
absolute norm bound and replacement. CH 142–150, 168–238, 241–326
carries the complex marginal $\psi_D(w)=\int\psi(w,a)\,da$ through the
phase sum. Supply AdelicData (including volume bound, untwisted limit,
chart and lattice), HomBrauerBridge, measurable orbits, nonnegative
weights and (13.6). For every nonextending class, HomRamifiedLimit
(HomBrauerBridge.lean 46–49) assumes the zero branch of Proposition 3.1
p. 21 for fixed complex continuous $\phi$ and real continuous compactly
supported boundary test, as every boundary coordinate tends to infinity.
This follows in the required range from the paper's limit once actual
classes and measures are identified, since each boundary class is nonzero
effective. Apply it to the two marginal components. The finite extending
sum uses (2.5), giving $\beta(X)$ times the restricted integral.

Thus CH 429–459 compares the unfolded sum with
$$
 \left(\int_{[G]}\Psi\,dg\right)i_U S_t^{\rm ad}(\phi,\psi).
$$
The index multiplies because (4.4) p. 28 already includes $\beta/i_U$.
By (1.2) pp. 13–15, $X^*(G)=0$ and $X^*(H)^{\Gamma_F}$ is torsion-free,
so $i_U=1$. Implement this lattice identification and the measures
$dt=i_U^{-1}dw\,da$. A positive abstract index is insufficient.

**Smoothed count.** For the p. 28 normalized nonnegative compactly
supported continuous finite-level bump $f$, periodize over $G(F)$.
Unfold to prove $\int\Psi_f\,dg=1$. This is a mean, not a pointwise
identity. For $x=z\gamma$ match $h_k(x)=\lambda_z(\gamma k)$ and
$H(xk)=e^{\kappa(h_k(x))}$. Use (13.8) pp. 68–69 and (13.4) first
on absolute tests, then pass to complex integrals and sum the orbits.
The absolute majorant uses the sup norms, bounded projected volume,
character support and (13.6). Identify the resulting integral with the
actual transported sum. This equality for every center, complex $\phi$
and **real** height test is precisely the missing hu in CH 371–389.
The real bump has real periods even when the height test is complex.

CH 63–102 splits finite windows and integrals under log pairing, local
metric ratios, continuous action, compatible heights and compactly
carried probability. CH 394–421 bounds the smoothed integral uniformly
in the center for one such bump and fixed tests using hu. Package also
the real integrable sum and almost-everywhere HasSum required by
Smoothing.lean 16–19. Do this before building SmoothingFamily
(BumpFamily.lean 18–32), which already assumes boundedness and needs
arbitrarily small bumps. CH 371–389 separately assumes that family,
compact carriage, mean and index one, measurable real periods bounded
per bump, their sequential limits and the arithmetic inputs above.
It extends the real comparison to ComplexBumpError by linearity.
CH 46–50 places each bump and pair of tests **outside** the limit.
Only the center ranges uniformly deep for these fixed data. Proposition
4.3 pp. 29–30 uses the same range by finite generation. No common rate
over bumps or tests, limit of the mean (4.5), or metric transfer follows
from this error statement alone.

## Corrections and checks

No confirmed numerical, sign or quantifier correction to v1. Suggested
citation additions on p. 68 are CTX Thm. 3.1 for the stronger exactness
interface and the split radical reference for general connected stabilizers.
Clarify on p. 76 that the normalized quantity is the bump mean. The
remaining items are application obligations.

Three independent readings covered orbit arithmetic and measures, the
dynamical limit and box comparison, and the complex comparison respectively.
We read v1, the pinned module sources, published CTX, the GO arXiv edition,
Kaletha's author notes and the Rosengarten report. GO journal and Kaletha
AMS pagination were not verified. We did not independently verify the
original Hasse, Tamagawa, Chebotarev or Lang proofs. Static comparison
only, without a Lean build or axiom check.
