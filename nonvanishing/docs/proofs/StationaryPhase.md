# Lemma 6.1 and equation (2.3)

Source. Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §6, TeX lines 1126–1320 and the applications in §§2 and 9. The Lean endpoints are in [StationaryPhase.lean](../../QuadraticTwists/StationaryPhase.lean). The [claim register](../Claims.md#item-6-1) includes the original statement.

## Quantifiers and normalization

Let J and L have the same weight K. Take any common period Q for the two primitive characters, write $Z=Q^2v$, $\nu=K-1$ and $\mathcal A=Q/\sqrt{q_i q_j}$. For every $\eta,\varepsilon>0$, `StationaryPhase.lemma_6_1` gives constants $C,K_0$ before the instances, period and indices. For $K\ge K_0$, $u,v\ge1$ and $Z\le K^{1-\eta}$ it gives

$$
\left|\mathcal S-\frac{1}{\sqrt{2\pi\nu}}
 \sum_{0<ab<Z}\sum_{c\mid Z-ab}
 \frac{cQ P_c(a,b)}{(ab(Z-ab))^{1/4}}
 e^{-i\sigma(\nu F+\pi/4)}
 \mathcal V_{q_i}(uM_*)\mathcal V_{q_j}(N_*)\right|
 \le C\mathcal A K^{-3/2+\varepsilon}Z .
$$

Here $\sigma$ is the sign of a and $F=\arctan\sqrt{ab/(Z-ab)}$. `Window.full` is $\mathcal S$, in the order specified by the [double Poisson argument](DoublePoisson.md). The leading expression is [SaddleSum.main](../../QuadraticTwists/SaddleSum.lean), with the common normalization distributed into `leading`. The sum includes both signs. When $Z=1$ the candidate set is empty. Neither side includes the exterior Petersson factor. The article assumes $Q^2uv\le K^{1-\eta}$. Lean uses the weaker condition on v alone for this step. The theorem `insertion` checks the implication in applications.

## What is taken as given

`StationaryPhase.Inputs` contains the general Gaussian Mellin contour shift, the translated planar Poisson formula and [two classical Fourier identities](Fresnel.md). These are inversion and the oscillatory Gaussian pairing against an arbitrary smooth compactly supported test. The divisor bound is a separate argument to `lemma_6_1`. All are explicit hypotheses. The trace application also uses the [square trace inputs](SquareTrace.md). See the [exact Lean types](../../verification/inspection.log). In particular the uniform bounds on the transformed amplitudes and the stationary-phase error are proved in the project.

## Proof in Lean

1. [FiniteTrace](FiniteTrace.md) and [Directions](Directions.md) reduce the spectrum to a finite set. [Transition](Transition.md) proves rapid decay when $ab\ge Z$, including equality. [ExteriorSum](ExteriorSum.md) counts all the retained terms. [InteriorTrace](InteriorTrace.md) and [CandidateSum](CandidateSum.md) group the others by $(c,a,b)$.
2. [SaddleCut](SaddleCut.md) and [StationWeight](StationWeight.md) recover the original stationary weight. On each triple, [SaddleGeometry](SaddleGeometry.md) gives the exact parameters and normalization. [RetainedScales](RetainedScales.md), [SmallDelta](SmallDelta.md) and [PlaneDecay](PlaneDecay.md) handle the two inactive ranges $\Delta<K/32$ and $\Delta>32K$. The stationary weight vanishes there and a fifth-power saving covers the omitted integrals. Both boundary values belong to the active range.
3. On active boxes, [WindowJets](WindowJets.md) and [Profile](Profile.md) control all mixed derivatives on a common compact set after $h=2\sinh((z-z_0)/2)$. [ActiveIntegral](ActiveIntegral.md) justifies the order of integration and the [positive-cosine cutoff](PositiveAngle.md). [PartialTransform](PartialTransform.md), [Fresnel](Fresnel.md) and [Chirp](Chirp.md) give the Fourier pair with a decay constant uniform in the growing parameters. [ShortArc](ShortArc.md) checks the inverse branch, moments and tails.
4. [ActiveScale](ActiveScale.md) uses $R=K^{1/4}$ for the short Fourier interval. The earlier dyadic window uses $\xi=\min(\eta/20,1/40)$. [ActiveCore](../../QuadraticTwists/ActiveCore.lean) and [ActiveLocal](../../QuadraticTwists/ActiveLocal.lean) construct `SaddleSum.FourierData`. The latter uses the exact equality of the profile at $w=\nu/\Delta,h=0$ with the stationary weight on the box.
5. [CandidateBoxes](CandidateBoxes.md) and [CandidateTrace](../../QuadraticTwists/CandidateTrace.lean) build the expansion with the retained dyadic integrals as witnesses. [SaddleSum](SaddleSum.md) performs the signed multiplicity count and the sum over the gcd classes. The [witness argument](ExpansionAt.md) passes to the trace without needing the earlier whole-quadrant extension estimate.

## Consequences and limits

`StationaryPhase.equation_2_3` proves $|E_q(r)|\le C K^{-1/2+\varepsilon}q\sqrt r$ for positive sign and $q^2r\le K^{1-\eta}$. This uses the actual harmonic moment and the main term of §2. A direct summation gives a cost proportional to R. The stronger square-root dependence in (2.1) still needs cancellation in the signed leading sum. `StationaryPhase.equation_2_1` and `equation_2_4` make the remaining square and mixed separation hypotheses explicit. The different-period calculation with $Z=q_1q_2v$ in §20 is a separate problem.
