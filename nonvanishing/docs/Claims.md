# Claim register for 22 December 2026

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*.

The page numbers and inclusive TeX line ranges below refer to the 94-page
December 22 attribution revision identified in [Status.md](Status.md). Each of the 38
statements is reproduced verbatim. Read it with the definitions and standing
assumptions in the article. The [source table](Submission.tsv) gives the label
and SHA-256 of each block. The [verification table](../verification/final.tsv)
records source locations, statement hashes and dependencies for 61 Lean
declarations corresponding to the 28 numbered results through Section 21.

**Relative** means that Lean checks the deduction under the stated hypotheses
and external inputs. See the [Hilbert applications](../../hilbert/coord/Applications.md)
for the ten results in Sections 22–30. All 38 statement blocks below agree with the
[corresponding v1 blocks](../../Manuscript.tsv). The page numbers and line ranges
on this page retain their December 22 meaning.

The [full types](../verification/statements.txt) determine the quantifiers.
See the [premise register](Premises.md) for the 75 predicate names in the
broader set of 658 checks. The [earlier register](https://github.com/rtakloo/formalization/blob/64f7b49167c2e230a89b7a0c44d179080fa2a5ca/nonvanishing/docs/Claims.md)
preserves the December 13 pagination of the same mathematical statements.

| Claim | Page | Status | Evidence and limitations |
|---|---|---|---|
| [Theorem 1.1](#item-1-1) | 2 | Relative | [Joint.theorem_1_1](proofs/PairReduction.md) gives simultaneous nonvanishing and the strict size bound with lower limit at least $10^{-16}$ in both normalized measures. The detector estimates are derived at the required length. |
| [Theorem 1.2](#item-1-2) | 2 | Relative | [Intervals.theorem_1_2](proofs/CountingWindows.md) proves the counting bound for all open rectangles and arbitrary fixed finite prime sets. Both twists are fixed. [windows_from_formulas](../QuadraticTwists/ZWindowLaws.lean) supplies the transfer estimates and gives both local laws via window_laws. The raw harmonic total tends to one, so division gives the normalized lower bound. The central-value sign consequence of Kohnen–Zagier and the standard method of moments are explicit inputs. |
| [Corollary 1.3](#item-1-3) | 3 | Relative | [PlusSpace](proofs/PlusSpace.md) proves the two eigenline bounds from Theorem 1.1, Kohnen–Zagier and Su. |
| [Theorem 1.4](#item-1-4) | 3 | Relative | [Sieve.density_from_formulas](proofs/SingleDensity.md) gives the stated threshold for every positive ε₀ in both measures, with the original conductor range and constant. Sieve.quarter gives 1/4 for subpower conductors. Both smoothing estimates are proved. |
| [Corollary 1.5](#item-1-5) | 3 | Relative | [Sieve.local_from_formulas](proofs/LocalConditions.md) includes the two explicit product laws, all fixed nonnegative continuous tests, arbitrary interval boxes and the two within-box bounds. Sato–Tate orthogonality, atomlessness and positive mass on open sets are proved. |
| [Theorem 2.1](#item-2-1) | 8 | Relative | [TraceBounds](proofs/TraceBounds.md) proves both (2.1) and (2.2) with the original ranges and the following pointwise estimate (2.3). No leading-sum decomposition is assumed. |
| [Lemma 2.2](#item-2-2) | 9 | Relative | TraceBounds.equation_2_4 and equation_2_4_square cover the unequal and equal twists respectively, with the original common-period range for fixed characters. |
| [Lemma 3.1](#item-3-1) | 9 | Relative | Lattice.lemma_3_1 in FiniteBounds proves both signs and both bounds. Differencing and the first derivative estimate are proved directly. |
| [Lemma 4.1](#item-4-1) | 11 | Relative | ClassicalFour.lemma_4_1 derives the oscillatory estimate from the BF formulas, kernel equation and midpoint data. The separate amplitude_bound supplies the amplitude estimate for positive even half-weight. |
| [Lemma 6.1](#item-6-1) | 17 | Relative | The final declaration [lemma_6_1_from_formulas](../QuadraticTwists/ZStationaryPhase.lean) supplies the proved Mellin shift and divisor bound to the stationary phase estimate. The external arguments are planar Poisson summation and Fourier analysis. |
| [Lemma 7.1](#item-7-1) | 20 | Relative | Scaled.support and Scaled.covered prove the lattice constraints for contributing frequencies. Scaled.lemma_7_1 proves the signed expansion on the entire domain, including zeros, using the actual primary decomposition. |
| [Lemma 10.1](#item-10-1) | 28 | Relative | [Sieve.lemma_10_1](proofs/SingleDensity.md) proves the unnormalized harmonic assertion for every fixed smooth compactly supported profile vanishing on [1,∞) and every positive ε. The choice of parameters differs from the article. The finer scale in the subsequent prose is separate. |
| [Lemma 11.1](#item-11-1) | 31 | Relative | The finite-prime identity is Transfer.lemma_11_1. See [Premises.tex](Premises.tex) for the conversion of the Popa–Zagier formula at index (m+1)², the Lau–Wu moment at m = z = 2 and the evaluation ζ(2)³. The Lean trace and norm statements are supplied as parameters. |
| [Proposition 12.1](#item-12-1) | 33 | Relative | [Sieve.proposition_12_1](proofs/MixedLimit.md) proves all five limits for fixed distinct admissible twists, every fixed common excluded prime set as in §12, every 0 < θ < 1/3 and continuous real local tests. [Finite prime replacements](proofs/MixedReplace.md) evaluate the mixed main term from the rational-frequency Davenport estimate. |
| [Lemma 13.1](#item-13-1) | 35 | Relative | General.intersection_limit on varying probability spaces, with a separate finite version in Overlap. The moment inequalities in the lemma are hypotheses. |
| [Lemma 14.1](#item-14-1) | 36 | Relative | [Variable length](proofs/VariableLength.md) covers every fixed exponent strictly between zero and one third. |
| [Lemma 16.1](#item-16-1) | 40 | Relative | [Intervals.lemma_16_1](proofs/AllIntervals.md) proves the polynomial and arbitrary interval rectangle limits for $1,V_1,V_2,V_1^2,V_2^2,V_1V_2$ with nonnegative continuous local tests. The standard moment criterion is assumed only for probabilities on bounded open rectangles. |
| [Lemma 16.2](#item-16-2) | 43 | Relative | [Variable length](proofs/VariableLength.md) covers every fixed exponent strictly between zero and one third. |
| [Theorem 18.1](#item-18-1) | 46 | Relative | [LogTilt.theorem_18_1](proofs/Theorem18.md) proves the interval lower bound, Gaussian upper tail and sharper size bound for varying admissible twists under both normalized laws. The method of moments and central-value sign input remain explicit. |
| [Theorem 19.1](#item-19-1) | 48 | Relative | [FixedList](proofs/FixedList.md) proves both bounds for both laws from the fixed-twist arithmetic inputs. |
| [Theorem 19.2](#item-19-2) | 48 | Relative | [PrimeSpan](proofs/PrimeSpan.md) gives the eventual dimension proportion for 0 < α < 1/2. In the same file bounded_loss gives the bounded codimension on (X, 2X], span_count gives the sub-square-root counts, and linear_count uses the joint log windows for the linear count. The dimension proof here uses harmonic mass on rays and restricted trace energy. It implies the printed range α < 1/3 but does not check the independent mixed-trace argument in the text. |
| [Theorem 20.1](#item-20-1) | 49 | Relative | Exceptions.ListCharacters.Batch.theorem_20_1 covers the two probability laws, with the explicit density and other standard inputs. |
| [Corollary 20.2](#item-20-2) | 53 | Relative | Exceptions.ListCharacters.Batch.corollary_20_2 uses a fixed power margin for each polylogarithmic family. |
| [Theorem 20.3](#item-20-3) | 53 | Relative | VariableList.small_products covers lists. VaryProjection.simultaneous_and_plus covers moving pairs and the plus space. Trimmed.moving_joint and Trimmed.polylog_joint give the windows. Both individual_polylog specializations are checked. SmallProduct.SW is the reciprocal-prime estimate for primitive nonprincipal characters. SmallProduct.EulerAtOne is a pointwise identity for real nonprincipal characters. |
| [Theorem 20.4](#item-20-4) | 55 | Relative | Arithmetic.Large.theorem20_4, half_product and fixed_pair use the cubic moment, weight bound and ineffective Siegel lower bound. |
| [Theorem 20.5](#item-20-5) | 57 | Relative | Arithmetic.Large.theorem20_5 constructs the resonator using MertensAP and the inputs of 20.4. |
| [Theorem 21.1](#item-21-1) | 59 | Relative | [Rank applications](../QuadraticTwists/ZPolynomialMoments.lean) supply Transfer.from_formulas to the arithmetic proof. The declarations rank_from_formulas, derivative_from_formulas, simple_from_formulas and exponential_from_formulas give the optimized result, derivative thresholds, simple zeros at bounded conductor and the exponential estimate. The event uses a maximum over indices of the specified parity. Uniformity is encoded by arbitrary admissible sequences. The Legendre family, Bonnet recurrence for the specializations and analytic input bundles are explicit parameters. The variational proof uses cutoff profiles. |
| [Proposition 21.2](#item-21-2) | 60 | Relative | [Closed interval moments](../QuadraticTwists/ZZPolynomialProfiles.lean). The declaration `polynomial_moments_smooth` gives both limits for two arbitrary smooth functions on [0,a], arbitrary fixed real coefficient vectors of the specified parity and finite sums of local Hecke modes. It follows from `polynomial_moments_continuous`. Neither profile has an endpoint condition. The intermediate estimates for `Rank.Test` are applied at fixed cutoff, and the mass bound for translated strips allows removal of the cutoff. The identities `polyY_formula` and `polyE_formula` identify the statistic and kernel. See [Status.md](Status.md) for the representation of local tests, order of limits and interpretation of uniformity. Neither result assumes `Residue.CoefficientLimits`. |
| [Theorem 22.1](#item-22-1) | 65 | Relative | [The quarter lower bound along individual eligible weights](../../hilbert/coord/Applications.md#item-22-1). |
| [Corollary 22.2](#item-22-2) | 66 | Relative | [The quarter bound when N divides D](../../hilbert/coord/Applications.md#item-22-2). |
| [Corollary 22.3](#item-22-3) | 66 | Relative | [Local Hecke statistics and conditioning on boxes](../../hilbert/coord/Applications.md#item-22-3). |
| [Lemma 23.1](#item-23-1) | 67 | Relative | [Local tests for conductor and sign conditions](../../hilbert/coord/Applications.md#item-23-1). |
| [Lemma 23.2](#item-23-2) | 69 | Relative | [Local scalars and transforms](../../hilbert/coord/Applications.md#item-23-2). |
| [Proposition 24.1](#item-24-1) | 70 | Relative | [Three trace estimates for a common choice of tests](../../hilbert/coord/Applications.md#item-24-1). |
| [Proposition 27.1](#item-27-1) | 78 | Relative | [Average bound for the regular orbits](../../hilbert/coord/Applications.md#item-27-1). |
| [Lemma 29.1](#item-29-1) | 87 | Relative | [Normalization of the harmonic weights](../../hilbert/coord/Applications.md#item-29-1). |
| [Lemma 29.2](#item-29-2) | 88 | Relative | [Uniform removal of harmonic weights](../../hilbert/coord/Applications.md#item-29-2). |
| [Corollary 30.1](#item-30-1) | 91 | Relative | [Atkin–Lehner patterns at squarefree level](../../hilbert/coord/Applications.md#item-30-1). |

<a name="item-1-1"></a>

## Item 1.1

Theorem 1.1, page 2, TeX lines 122–129. **Relative.** [Joint.theorem_1_1](proofs/PairReduction.md) gives simultaneous nonvanishing and the strict size bound with lower limit at least $10^{-16}$ in both normalized measures. The detector estimates are derived at the required length.

**Registered Lean declarations**

[`theorem_1_1`](../QuadraticTwists/SemiPowers.lean#L364)

```tex
\begin{theorem}\label{thm:pair}
For each such pair of fixed discriminants, in either measure,
\[
 \liminf_{K\to\infty}\mathbb P_K(L_1L_2\ne0)\ \ge\ 10^{-16}.
\]
The same lower bound holds with both $|L_i|$ required to exceed
$(\log K)^{-1/2-\varepsilon_0}$ for any fixed $\varepsilon_0>0$.
\end{theorem}
```

<a name="item-1-2"></a>

## Item 1.2

Theorem 1.2, page 2, TeX lines 158–170. **Relative.** [Intervals.theorem_1_2](proofs/CountingWindows.md) proves the counting bound for all open rectangles and arbitrary fixed finite prime sets. Both twists are fixed. [windows_from_formulas](../QuadraticTwists/ZWindowLaws.lean) supplies the transfer estimates and gives both local laws via window_laws. The raw harmonic total tends to one, so division gives the normalized lower bound. The central-value sign consequence of Kohnen–Zagier and the standard method of moments are explicit inputs.

**Registered Lean declarations**

[`theorem_1_2`](../QuadraticTwists/CountingWindows.lean#L75) · [`window_laws`](../QuadraticTwists/CountingWindows.lean#L56) · [`windows_from_formulas`](../QuadraticTwists/ZWindowLaws.lean#L22)

```tex
\begin{theorem}\label{thm:joint}
Let $\mathcal I=I_1\times I_2$ be a fixed open rectangle in
$\mathbb R^2$. For any fixed finite $P_0$ and any nonnegative
continuous $B$ on $[-2,2]^{P_0}$,
\begin{equation}\label{eq:window}
 \liminf_{K\to\infty}
 \mathbb E_{\mathbb P_K}\!\left[
 B(\mathbf t_f)\mathbf1_{\{(G_1,G_2)\in\mathcal I\}}\right]
 \ \ge\ 10^{-16}\,\nu_{P_0}(B)\,\gamma_2(\mathcal I).
\end{equation}
Here intervals with infinite endpoints are subsets of the real
line, so zeros are always excluded.
\end{theorem}
```

<a name="item-1-3"></a>

## Item 1.3

Corollary 1.3, page 3, TeX lines 184–190. **Relative.** [PlusSpace](proofs/PlusSpace.md) proves the two eigenline bounds from Theorem 1.1, Kohnen–Zagier and Su.

**Registered Lean declarations**

[`corollary_1_3`](../QuadraticTwists/CorollaryPlus.lean#L18)

```tex
\begin{corollary}\label{cor:plus}
In the cuspidal Kohnen plus space $S^+_{\ell+1/2}(4)$ on
$\Gamma_0(4)$, the lower limit of the fraction of simultaneous
Hecke eigenlines on which both Fourier coefficients at $|D_1|$
and $|D_2|$ are nonzero is at least $10^{-16}$. The same bound
holds in the full holomorphic plus space $M^+_{\ell+1/2}(4)$.
\end{corollary}
```

<a name="item-1-4"></a>

## Item 1.4

Theorem 1.4, page 3, TeX lines 218–236. **Relative.** [Sieve.density_from_formulas](proofs/SingleDensity.md) gives the stated threshold for every positive ε₀ in both measures, with the original conductor range and constant. Sieve.quarter gives 1/4 for subpower conductors. Both smoothing estimates are proved.

**Registered Lean declarations**

[`density_from_formulas`](../QuadraticTwists/SingleDensity.lean#L69) · [`quarter`](../QuadraticTwists/SingleDensity.lean#L87)

```tex
\begin{theorem}\label{thm:density}
Fix $0\le\delta<1/2$, $C_0'>0$ and $\epsilon_0>0$.
For an admissible pair let
\[
 \mathcal A=\{f\in\mathcal B_K:
         |L_f|\ge(\log K)^{-1/2-\epsilon_0}\}.
\]
As $K\to\infty$ through even weights, uniformly for all admissible
$D$ with $q\le C_0' K^\delta$, we have
\begin{equation}\label{eq:density}
 \min\left\{\frac{\#\mathcal A}{d},\
                \mathbb E_K[\mathbf1_{\mathcal A}]\right\}
 \ \ge\ \frac{1-2\delta}{4+\delta}-o(1).
\end{equation}
For each fixed $D$, taking $\delta=0$ and $C_0'\ge |D|$ gives
a lower limit of at least $1/4$ through the compatible weights.
The same conclusion holds for $q=K^{o(1)}$ by taking the lower
limit at each fixed $\delta>0$ and then letting $\delta\downarrow0$.
\end{theorem}
```

<a name="item-1-5"></a>

## Item 1.5

Corollary 1.5, page 3, TeX lines 245–258. **Relative.** [Sieve.local_from_formulas](proofs/LocalConditions.md) includes the two explicit product laws, all fixed nonnegative continuous tests, arbitrary interval boxes and the two within-box bounds. Sato–Tate orthogonality, atomlessness and positive mass on open sets are proved.

**Registered Lean declarations**

[`local_from_formulas`](../QuadraticTwists/LocalConditions.lean#L47)

```tex
\begin{corollary}\label{cor:local}
Under the assumptions of Theorem~\ref{thm:density}, for every
fixed $P$ and every fixed nonnegative continuous $G$ on $[-2,2]^P$,
\begin{align*}
 \liminf_{K\to\infty}\mathbb E_K[\mathbf1_{\mathcal A}G(\mathbf t_f)]
 &\ge \rho_\delta\langle G\rangle_P,\\
 \liminf_{K\to\infty}\frac1d\sum_{f\in\mathcal A} G(\mathbf t_f)
 &\ge \rho_\delta\langle G W_P\rangle_P.
\end{align*}
Both bounds also hold for the indicator of a fixed box
$\prod_{p\in P}I_p$ of intervals in $[-2,2]$. If every interval
has nonempty interior, the lower proportion within the box is at
least $\rho_\delta$ in each measure.
\end{corollary}
```

<a name="item-2-1"></a>

## Item 2.1

Theorem 2.1, page 8, TeX lines 507–522. **Relative.** [TraceBounds](proofs/TraceBounds.md) proves both (2.1) and (2.2) with the original ranges and the following pointwise estimate (2.3). No leading-sum decomposition is assumed.

**Registered Lean declarations**

[`equation_2_1`](../QuadraticTwists/TraceBounds.lean#L18) · [`equation_2_2`](../QuadraticTwists/TraceBounds.lean#L25) · [`equation_2_3`](../QuadraticTwists/TraceBounds.lean#L32)

```tex
\begin{theorem}\label{thm:aggregate}
Fix $\eta>0$ and let $(K,D)$ be admissible. For every real
$R\ge1$ with $q^2R\le K^{1-\eta}$ and $q^{4/3}R\le K^{2/3}$,
and every $\varepsilon>0$, one has
\begin{equation}\label{eq:agg}
 \boxed{\displaystyle
 \sum_{r\le R}\frac{|E_q(r)|}{\sqrt r}
 \ll_{\eta,\varepsilon} K^{-1/3+\varepsilon}q^{2/3}\sqrt R .}
\end{equation}
Independently of $R$, for every positive integer $r$ with
$qr\le K^{1-\eta}$ and every $A>0$, one also has
\begin{equation}\label{eq:first}
 \mathbb E_K[\lambda_f(r)L_f]
 =\frac{2\chi(r)}{\sqrt r}+O_{\eta,A}(K^{-A}).
\end{equation}
\end{theorem}
```

<a name="item-2-2"></a>

## Item 2.2

Lemma 2.2, page 9, TeX lines 574–602. **Relative.** TraceBounds.equation_2_4 and equation_2_4_square cover the unequal and equal twists respectively, with the original common-period range for fixed characters.

**Registered Lean declarations**

[`equation_2_4`](../QuadraticTwists/TraceBounds.lean#L40) · [`equation_2_4_square`](../QuadraticTwists/TraceBounds.lean#L48)

```tex
\begin{lemma}\label{lem:mixedA}
For $i,j\in\{1,2\}$ let
\[
 E_{ij}(r)=\mathbb E_K[\lambda_f(r)L_iL_j]-\mathcal D_{ij}(r),
\]
where, with $\gamma_{\rm E}$ denoting Euler's constant, we set
\[
 c_a=\frac{\varphi(a)}a,\qquad
 C_a=\frac{\Gamma'(K/2)}{\Gamma(K/2)}+\log\frac a{2\pi}+\gamma_{\rm E}
 +\sum_{p\mid a}\frac{\log p}{p-1}
\]
and
\[
 \mathcal D_{ij}(r)=
 \begin{cases}
 \displaystyle \frac{4c_{q_i}\chi_i(r)\tau(r)}{\sqrt r}
       \left(C_{q_i}-\tfrac12\log r\right),& i=j,\\[5pt]
 \displaystyle \frac{4L(1,\psi)}{\sqrt r}
       \sum_{uv=r}\chi_i(u)\chi_j(v),& i\ne j .
 \end{cases}
\]
Then for $1\le R\le q_{\ast}^{-4/3}K^{2/3}$,
\begin{equation}\label{eq:mixedA}
 \sum_{r\le R}\frac{|E_{ij}(r)|}{\sqrt r}
 \ll_{D_1,D_2,\varepsilon} K^{-1/3+\varepsilon}\sqrt R .
\end{equation}
In particular this holds for $R\le K^{2/3-\eta}$ for each fixed
$\eta>0$ and all sufficiently large $K$.
\end{lemma}
```

<a name="item-3-1"></a>

## Item 3.1

Lemma 3.1, page 9, TeX lines 625–647. **Relative.** Lattice.lemma_3_1 in FiniteBounds proves both signs and both bounds. Differencing and the first derivative estimate are proved directly.

**Registered Lean declarations**

[`lemma_3_1`](../QuadraticTwists/FiniteBounds.lean#L10)

```tex
\begin{lemma}\label{lem:trilinear}
Let $K\ge2$, let $Q$ be a positive integer, and suppose
$1\le U\le V\le K^{2/3}Q^{1/3}$. Let $A,B,C$ be complex
sequences on the integers of modulus at most one. They may
be extended by zero from any prescribed supports. Put
\[
 \mathcal D=\{(x,y)\in\mathbb Z^2: U\le x<2U,\ V\le y<2V,\
                      Q\mid x+y\},\qquad
 \Phi(x,y)=\pm(K-1)F(x,y).
\]
For either sign,
\begin{align*}
 \left|\sum_{(x,y)\in\mathcal D}
 A(x)B(y)C(x+y)e^{i\Phi(x,y)}\right|
 &\ll K^{1/6}Q^{-2/3}(UV)^{3/4}\log^{1/2}(2U),\\
 \left|\sum_{(x,y)\in\mathcal D}
 \frac{A(x)B(y)C(x+y)}{(xy)^{1/4}}e^{i\Phi(x,y)}\right|
 &\ll K^{1/6}Q^{-2/3}(UV)^{1/2}\log^{1/2}(2U).
\end{align*}
Both estimates have absolute implied constants and include $Q=1$.
The roles of the two variables may be interchanged, since
$F(y,x)=\pi/2-F(x,y)$.
\end{lemma}
```

<a name="item-4-1"></a>

## Item 4.1

Lemma 4.1, page 11, TeX lines 767–787. **Relative.** ClassicalFour.lemma_4_1 derives the oscillatory estimate from the BF formulas, kernel equation and midpoint data. The separate amplitude_bound supplies the amplitude estimate for positive even half-weight.

**Registered Lean declarations**

[`lemma_4_1`](../QuadraticTwists/ClassicalFour.lean#L65) · [`amplitude_bound`](../QuadraticTwists/ClassicalFourAmplitude.lean#L32)

```tex
\begin{lemma}\label{lem:bkernel}
Let $K=2k$ with $k$ even, and let $\Lambda=K-1$. Put
\[
 C_1=\frac{\Gamma'}{\Gamma}(k)-\log(2\pi)+\gamma_{\rm E},\qquad
 A_K=2\sqrt{\pi}\,(-1)^{k/2}
       \frac{\Gamma(k/2)}{\Gamma((k+1)/2)}.
\]
With $F(x,y)=\arctan\sqrt{x/y}$, uniformly for $1\le r\le K$,
\begin{equation}\label{eq:bkernel}
\begin{aligned}
 \mathbb E_K[\lambda_f(r)L_f^2]
 &=\frac{4\tau(r)}{\sqrt r}
       \left(C_1-\tfrac12\log r\right)\\
 &\quad+\frac{A_K}{\sqrt2}\sum_{\substack{x+y=r\\x,y\ge1}}
       \frac{\tau(x)\tau(y)}{(xy)^{1/4}}
       \cos\!\left(\Lambda\left(F(x,y)-\tfrac\pi4\right)\right)
       +O_\varepsilon(K^{-3/2}r^{1/2+\varepsilon}).
\end{aligned}
\end{equation}
In particular $|A_K|\ll K^{-1/2}$.
\end{lemma}
```

<a name="item-6-1"></a>

## Item 6.1

Lemma 6.1, page 17, TeX lines 1205–1234. **Relative.** The final declaration [lemma_6_1_from_formulas](../QuadraticTwists/ZStationaryPhase.lean) supplies the proved Mellin shift and divisor bound to the stationary phase estimate. The external arguments are planar Poisson summation and Fourier analysis.

**Registered Lean declarations**

[`lemma_6_1`](../QuadraticTwists/StationaryPhase.lean#L36) · [`lemma_6_1_from_formulas`](../QuadraticTwists/ZStationaryPhase.lean#L11)

```tex
\begin{lemma}\label{lem:saddle}
Fix $\eta>0$. With either choice of $q_{\ast}$ and the
weights, coefficient, integral and $\mathcal A$ of
Section~\ref{sec:nonzero}, let $uv=r$,
$q_{\ast}^2r\le K^{1-\eta}$, $Z=q_{\ast}^2v$ and $\nu=K-1$.
For $a,b\in\mathbb Z$ with $0<ab<Z$ and $c\mid Z-ab$, $c>0$, put
\[
 x=ab,\qquad y=Z-ab=cd,\qquad
 F(x,y)=\arctan\sqrt{x/y},\qquad \sigma=\operatorname{sgn}(a),
\]
\[
 M_*=\frac{\nu cq_{\ast}}{4\pi\sqrt y}\sqrt{\frac ba},
 \qquad N_*=\frac{\nu cq_{\ast}}{4\pi\sqrt y}\sqrt{\frac ab}.
\]
With the dyadic interpretation of Section~\ref{sec:nonzero}, one has
\begin{align*}
 &\sum_{c\ge1}\sum_{(a,b)\ne(0,0)}P_c(a,b)I_c(a,b)\\
 &\quad=\frac1{\sqrt{2\pi\nu}}
 \sum_{\substack{a,b\in\mathbb Z\\0<ab<Z}}
 \sum_{c\mid Z-ab}
 \frac{cq_{\ast} P_c(a,b)}{(xy)^{1/4}}\,
 e^{-i\sigma(\nu F(x,y)+\pi/4)}
 \mathcal V_{q_i}(uM_*)\mathcal V_{q_j}(N_*)\\
 &\qquad{}+O_{\eta,\varepsilon}
 \left(\mathcal A K^{-3/2+\varepsilon} Z\right).
\end{align*}
In particular the error for a square with its own period is
$O_{\eta,\varepsilon}(K^{-3/2+\varepsilon} Z)$. The identity
excludes all exterior factors, including $2\pi i^{-K}$.
\end{lemma}
```

<a name="item-7-1"></a>

## Item 7.1

Lemma 7.1, page 20, TeX lines 1422–1440. **Relative.** Scaled.support and Scaled.covered prove the lattice constraints for contributing frequencies. Scaled.lemma_7_1 proves the signed expansion on the entire domain, including zeros, using the actual primary decomposition.

**Registered Lean declarations**

[`lemma_7_1`](../QuadraticTwists/FiniteBounds.lean#L32) · [`covered`](../QuadraticTwists/ScaledIndex.lean#L135) · [`support`](../QuadraticTwists/ScaledSupport.lean#L10)

```tex
\begin{lemma}\label{lem:separation}
Consider a square with its own period $cq$ in
Lemma~\ref{lem:saddle}, so $q_i=q_j=q_\ast=q$ and $P_c$ is
given by \eqref{eq:P}. For a nonzero term let
\[
 g=(c,q),\qquad q_0=q/g,\qquad c=gC,\quad a=gA,\quad b=gB.
\]
Then $d=gD'$ for an integer $D'>0$, and
\begin{equation}\label{eq:scaled}
 AB+CD'=q_0^2v,\qquad (C,q_0)=1,\qquad (B,C)=1 .
\end{equation}
With $q,g$ fixed, on the domain \eqref{eq:scaled} we can write
\begin{equation}\label{eq:separate}
 cqP_c(a,b)=\sum_j \rho_j\,U_j(A,B)\,V_j(C,D')\,W_j(v),
 \qquad \sum_j|\rho_j|\ll_\varepsilon g q^\varepsilon,
\end{equation}
where each of the three functions in a term has modulus at most one.
The formula also holds when the left side vanishes on this domain.
\end{lemma}
```

<a name="item-10-1"></a>

## Item 10.1

Lemma 10.1, page 28, TeX lines 2037–2044. **Relative.** [Sieve.lemma_10_1](proofs/SingleDensity.md) proves the unnormalized harmonic assertion for every fixed smooth compactly supported profile vanishing on [1,∞) and every positive ε. The choice of parameters differs from the article. The finer scale in the subsequent prose is separate.

**Registered Lean declarations**

[`lemma_10_1`](../QuadraticTwists/SingleDensity.lean#L20)

```tex
\begin{lemma}\label{lem:btypical}
For every fixed $\epsilon>0$ and every such fixed $w$, uniformly
in the permitted twists,
\[
 \mathbb E_K\!\left[\mathbf 1_{\{|\mathcal M_w|>
             (\log K)^{3/2+\epsilon}\}}\right]=o(1).
\]
\end{lemma}
```

<a name="item-11-1"></a>

## Item 11.1

Lemma 11.1, page 31, TeX lines 2265–2271. **Relative.** The finite-prime identity is Transfer.lemma_11_1. See [Premises.tex](Premises.tex) for the conversion of the Popa–Zagier formula at index (m+1)², the Lau–Wu moment at m = z = 2 and the evaluation ζ(2)³. The Lean trace and norm statements are supplied as parameters.

**Registered Lean declarations**

[`lemma_11_1`](../QuadraticTwists/EulerTruncation.lean#L114)

```tex
\begin{lemma}\label{lem:Mlocalize}
For each fixed \(P\),
\[
 \lim_{K\to\infty}\mathbb E_K[(W(f)-W_P(\mathbf t_f))^2]
 =\zeta(2)-\prod_{p\in P}(1-p^{-2})^{-1}.
\]
\end{lemma}
```

<a name="item-12-1"></a>

## Item 12.1

Proposition 12.1, page 33, TeX lines 2442–2449. **Relative.** [Sieve.proposition_12_1](proofs/MixedLimit.md) proves all five limits for fixed distinct admissible twists, every fixed common excluded prime set as in §12, every 0 < θ < 1/3 and continuous real local tests. [Finite prime replacements](proofs/MixedReplace.md) evaluate the mixed main term from the rational-frequency Davenport estimate.

**Registered Lean declarations**

[`proposition_12_1`](../QuadraticTwists/MixedLimit.lean#L75)

```tex
\begin{proposition}\label{prop:V}
For any fixed real polynomial $B$ in the coordinates at $P$,
\begin{align}
 \mathbb E_K[B V_i]&=\langle B\rangle_P+o(1),\nonumber\\
 \mathbb E_K[B V_i V_j]&=\langle B\rangle_P
           (1+\mathbf1_{i=j}/\theta)+o(1).\label{eq:Vmom}
\end{align}
\end{proposition}
```

<a name="item-13-1"></a>

## Item 13.1

Lemma 13.1, page 35, TeX lines 2615–2629. **Relative.** General.intersection_limit on varying probability spaces, with a separate finite version in Overlap. The moment inequalities in the lemma are hypotheses.

**Registered Lean declarations**

[`intersection_limit`](../QuadraticTwists/General.lean#L183)

```tex
\begin{lemma}\label{lem:overlap}
Let $\mathbb E$ denote probability expectations that may depend on
$K$. Suppose real random variables $V_1,V_2,T$ satisfy
\[
 \mathbb E V_i^2=O(1),\quad \mathbb E V_1V_2=1+o(1),\quad
 \|V_1+V_2-T\|_2^2=2/\theta-2c+o(1),\quad
 \|T\|_3\le 10+o(1).
\]
If $0<\theta^{-1}-c<2$, then
\begin{equation}\label{eq:overlap}
 \lim_{a\downarrow0}\liminf_{K\to\infty}
 \mathbb P(\min(|V_1|,|V_2|)\ge a)
 \ \ge\ \left(\frac{2-\sqrt{2/\theta-2c}}{10}\right)^6.
\end{equation}
\end{lemma}
```

<a name="item-14-1"></a>

## Item 14.1

Lemma 14.1, page 36, TeX lines 2665–2683. **Relative.** [Variable length](proofs/VariableLength.md) covers every fixed exponent strictly between zero and one third.

**Registered Lean declarations**

[`lemma_14_1`](../QuadraticTwists/AllProjections.lean#L10)

```tex
\begin{lemma}\label{lem:projection}
Fix $0<\theta<1/3$ and $X=K^\theta$. There are real Hecke
polynomials $U_i$, $i=1,2$, and an absolute constant $c>1.025$
such that for each fixed real polynomial $B$ in the coordinates at $P$,
\begin{align}
 \mathbb E_K[B U_i]&=o(1),\label{eq:projzero}\\
 \mathbb E_K[B U_i U_j]
   &=\mathbf1_{i=j}\,c\langle B\rangle_P+o(1),\label{eq:projsecond}\\
 \mathbb E_K[B V_i U_j]
   &=\mathbf1_{i=j}\,c\langle B\rangle_P+o(1).\label{eq:projcross}
\end{align}
For $B\ge0$ on the local cube with $\langle B\rangle_P=1$,
the polynomial $T=2+U_1+U_2$ satisfies
\begin{equation}\label{eq:projhigh}
 \big(\mathbb E_K[B |T|^3]\big)^{1/3}\le 10+o(1).
\end{equation}
The bounds are independent of $P,B$ and of the
two fixed discriminants. The error terms may depend on the fixed data.
\end{lemma}
```

<a name="item-16-1"></a>

## Item 16.1

Lemma 16.1, page 40, TeX lines 3003–3020. **Relative.** [Intervals.lemma_16_1](proofs/AllIntervals.md) proves the polynomial and arbitrary interval rectangle limits for $1,V_1,V_2,V_1^2,V_2^2,V_1V_2$ with nonnegative continuous local tests. The standard moment criterion is assumed only for probabilities on bounded open rectangles.

**Registered Lean declarations**

[`lemma_16_1`](../QuadraticTwists/AllIntervals.lean#L75)

```tex
\begin{lemma}\label{lem:AGauss}
Fix $0<\theta<1/3$, both discriminants, the finite prime set $P$
containing the prime divisors of $q_1q_2$, and a polynomial $B$
nonnegative on $[-2,2]^P$. Let $F$ be one of $1,V_i,V_iV_j$
for $i,j\in\{1,2\}$. Put $v(F)=1$ except that
$v(V_i^2)=1+1/\theta$. For each fixed real polynomial $R$
in two variables we have
\begin{equation}\label{eq:AGlimit}
 \mathbb E_K[B F R(Z)]
   =\langle B\rangle_P v(F)\int R\,d\gamma_2+o(1).
\end{equation}
For each fixed rectangle $\mathcal I=I_1\times I_2$ of intervals,
allowing infinite endpoints, we also have
\begin{equation}\label{eq:AGevent}
 \mathbb E_K[B F\mathbf 1_{\{Z\in\mathcal I\}}]
   =\langle B\rangle_P v(F)\gamma_2(\mathcal I)+o(1).
\end{equation}
\end{lemma}
```

<a name="item-16-2"></a>

## Item 16.2

Lemma 16.2, page 43, TeX lines 3225–3230. **Relative.** [Variable length](proofs/VariableLength.md) covers every fixed exponent strictly between zero and one third.

**Registered Lean declarations**

[`lemma_16_2`](../QuadraticTwists/ConditionalProjection.lean#L51) · [`lemma_16_2_fixed`](../QuadraticTwists/ConditionalProjection.lean#L82)

```tex
\begin{lemma}\label{lem:cond}
For this fixed polynomial $B$ and rectangle $\mathcal I$, the
conclusions of Lemma~\ref{lem:projection} with $\langle B\rangle_P=1$
hold under $\mathbb E_{\mathcal I,B}$ in place of
$\mathbb E_K[B\,\cdot\,]$.
\end{lemma}
```

<a name="item-18-1"></a>

## Item 18.1

Theorem 18.1, page 46, TeX lines 3494–3518. **Relative.** [LogTilt.theorem_18_1](proofs/Theorem18.md) proves the interval lower bound, Gaussian upper tail and sharper size bound for varying admissible twists under both normalized laws. The method of moments and central-value sign input remain explicit.

**Registered Lean declarations**

[`theorem_18_1`](../QuadraticTwists/Theorem18.lean#L20)

```tex
\begin{theorem}\label{thm:gaussian}
Let $0\le\delta<1/2$, $q\le C'_0 K^\delta$ and $(-1)^\ell D>0$.
Write $\mathbb E$ for either normalized counting measure.
For fixed real $a<b$ and any fixed nonnegative continuous $G$ on
$[-2,2]^P$, one has, uniformly in the indicated twists,
\begin{align}
 \liminf_{K\to\infty}
 \mathbb E[G(\mathbf t_f)\mathbf 1_{\{a<Z_f<b\}}]
 &\ge \rho_\delta\,\nu_P(G)\big(\Phi(b)-\Phi(a)\big),
 \label{eq:gausslow}\\
 \limsup_{K\to\infty}
 \mathbb E[G(\mathbf t_f)\mathbf 1_{\{Z_f\ge a\}}]
 &\le \nu_P(G)\big(1-\Phi(a)\big).
 \label{eq:gaussup}
\end{align}
In particular, if $h(K)\to\infty$ arbitrarily slowly, then
\begin{equation}\label{eq:sharpersize}
 \liminf_{K\to\infty}
 \mathbb E\!\left[G(\mathbf t_f)
 \mathbf 1_{\{|L_f|\ge(\log K)^{-1/2}\exp(-h(K)\sqrt B)\}}\right]
 \ge \rho_\delta\,\nu_P(G).
\end{equation}
This includes the threshold $(\log K)^{-1/2-\epsilon_0}$ for
every fixed $\epsilon_0>0$.
\end{theorem}
```

<a name="item-19-1"></a>

## Item 19.1

Theorem 19.1, page 48, TeX lines 3601–3611. **Relative.** [FixedList](proofs/FixedList.md) proves both bounds for both laws from the fixed-twist arithmetic inputs.

**Registered Lean declarations**

[`theorem_19_1_fixed`](../QuadraticTwists/Theorem19List.lean#L18) · [`theorem_19_1_growing`](../QuadraticTwists/Theorem19List.lean#L32)

```tex
\begin{theorem}\label{fixedunion}
For any $t$ distinct fixed fundamental discriminants of the same sign,
through admissible weights, let $N_t$ count the twists with
$|L_i|\ge b_h(K)$. In both measures
\[
 \liminf_{K\to\infty}\mathbb P_K(N_t\ge1)\ge\frac{t}{t+3}.
\]
For an arbitrary fixed infinite list of distinct discriminants of one
sign and any $t(K)\to\infty$, the probability of at least $s$ successes
among the first $t(K)$ tends to one for each fixed $s$.
\end{theorem}
```

<a name="item-19-2"></a>

## Item 19.2

Theorem 19.2, page 48, TeX lines 3628–3638. **Relative.** [PrimeSpan](proofs/PrimeSpan.md) gives the eventual dimension proportion for 0 < α < 1/2. In the same file bounded_loss gives the bounded codimension on (X, 2X], span_count gives the sub-square-root counts, and linear_count uses the joint log windows for the linear count. The dimension proof here uses harmonic mass on rays and restricted trace energy. It implies the printed range α < 1/3 but does not check the independent mixed-trace argument in the text.

**Registered Lean declarations**

[`theorem_19_2`](../QuadraticTwists/Theorem19Span.lean#L63) · [`bounded_loss`](../QuadraticTwists/Theorem19Span.lean#L49) · [`span_count`](../QuadraticTwists/Theorem19Span.lean#L76) · [`linear_count`](../QuadraticTwists/Theorem19Span.lean#L96)

```tex
\begin{theorem}\label{thm:Bsimul}
For two fixed twists as in Theorem~\ref{thm:pair}, restrict to
the forms with $\min(L_i,L_j)\ge b_h(K)$. For every fixed
$0<\alpha<1/3$ and $X=K^\alpha$, the vectors
$(\lambda_f(p))_{X<p\le2X}$ on these forms span a space of
dimension at least $(1-o(1))(\pi(2X)-\pi(X))$.
In particular this argument alone gives
$\gg_{i,j,\varepsilon}K^{1/3-\varepsilon}$ such forms for
each fixed $\varepsilon>0$. Theorem~\ref{thm:joint}
gives the stronger count of order $K$ by exhausting the plane.
\end{theorem}
```

<a name="item-20-1"></a>

## Item 20.1

Theorem 20.1, page 49, TeX lines 3677–3689. **Relative.** Exceptions.ListCharacters.Batch.theorem_20_1 covers the two probability laws, with the explicit density and other standard inputs.

**Registered Lean declarations**

[`theorem_20_1`](../QuadraticTwists/GrowingTheorem.lean#L26)

```tex
\begin{theorem}\label{thm:lists}
Fix $0<\delta<1/2$ and $C_0'>0$. For each $K$ choose any $t=t(K)\to\infty$
distinct fundamental discriminants of the admissible sign with
$q_i\le C_0' K^\delta$. Put $N_t(f)=\#\{i:L_i(f)\ge b_K\}$. For
either counting measure, and $0<\alpha<1$,
\[
 \limsup_{K\to\infty}\Pr(N_t\le\alpha t)
 \le \min\left(1,\frac{4(1+\delta)}{1-2\delta}
                     \frac{\alpha}{1-\alpha}\right).
\]
In particular, for every choice $s(K)=o(t)$ of positive integers,
$\Pr(N_t\ge s(K))\to1$.
\end{theorem}
```

<a name="item-20-2"></a>

## Item 20.2

Corollary 20.2, page 53, TeX lines 3995–4000. **Relative.** Exceptions.ListCharacters.Batch.corollary_20_2 uses a fixed power margin for each polylogarithmic family.

**Registered Lean declarations**

[`corollary_20_2`](../QuadraticTwists/GrowingTheorem.lean#L32)

```tex
\begin{corollary}\label{cor:Xuniform}
Fix $A>0$. For any $t=t(K)\to\infty$ distinct admissible twists of
conductors at most $(\log K)^A$ and any positive integers $s(K)=o(t)$,
the probability of at least $s(K)$ successes at threshold $b_h(K)$
tends to one in both measures.
\end{corollary}
```

<a name="item-20-3"></a>

## Item 20.3

Theorem 20.3, page 53, TeX lines 4010–4023. **Relative.** VariableList.small_products covers lists. VaryProjection.simultaneous_and_plus covers moving pairs and the plus space. Trimmed.moving_joint and Trimmed.polylog_joint give the windows. Both individual_polylog specializations are checked. SmallProduct.SW is the reciprocal-prime estimate for primitive nonprincipal characters. SmallProduct.EulerAtOne is a pointwise identity for real nonprincipal characters.

**Registered Lean declarations**

[`small_products`](../QuadraticTwists/VariableListResult.lean#L19) · [`simultaneous_and_plus`](../QuadraticTwists/VaryProjectionResult.lean#L25) · [`moving_joint`](../QuadraticTwists/VaryProjectionJoint.lean#L24) · [`polylog_joint`](../QuadraticTwists/VaryProjectionJoint.lean#L48) · [`individual_polylog`](../QuadraticTwists/VaryProjectionResult.lean#L61) · [`individual_polylog`](../QuadraticTwists/VaryProjectionUnion.lean#L23)

```tex
\begin{theorem}\label{movingpair}
Let $D_1,D_2$ be distinct admissible discriminants varying with $K$.
Suppose $q_i=K^{o(1)}$ and the primitive character $\psi^*$ inducing
$\chi_1\chi_2$ has conductor at most $(\log K)^A$ for a fixed $A>0$.
Then Theorems~\ref{thm:pair} and~\ref{thm:joint}, including the
threshold $b_h(K)$, and Corollary~\ref{cor:plus} still hold.
For a list of $t$ distinct admissible twists with $t$ fixed,
under the same assumptions on every pair and
each individual conductor, the lower bound $t/(t+3)$ of
Theorem~\ref{fixedunion} holds as well. In particular all these
conclusions hold uniformly if the individual conductors are at
most $(\log K)^A$, since the primitive product then has conductor
at most $(\log K)^{2A}$.
\end{theorem}
```

<a name="item-20-4"></a>

## Item 20.4

Theorem 20.4, page 55, TeX lines 4217–4229. **Relative.** Arithmetic.Large.theorem20_4, half_product and fixed_pair use the cubic moment, weight bound and ineffective Siegel lower bound.

**Registered Lean declarations**

[`theorem20_4`](../QuadraticTwists/ResonatorCount.lean#L11) · [`half_product`](../QuadraticTwists/ResonatorCount.lean#L64) · [`fixed_pair`](../QuadraticTwists/ResonatorCount.lean#L82)

```tex
\begin{theorem}\label{thm:pairconstant}
Fix $\eta>0$ and $0<\kappa<2$. If $q_1q_2\le K^{1-\eta}$, then
uniformly for $u,v>0$ with $u+v\le(2-\kappa)L_\psi$ and for
every $\varepsilon>0$,
\[
 \#\mathcal A_K(u,v)\gg_{\eta,\kappa,\varepsilon}
                 \frac{K^{1-\varepsilon}}{q_1q_2}.
\]
The implied constant may be ineffective. Taking $\kappa=1$ allows
$u=v=L_\psi/2$. For fixed $D_1,D_2$ and fixed $u,v>0$ with
$u+v<2L_\psi$ the lower bound is
$\gg_{D_1,D_2,u,v,\varepsilon} K^{1-\varepsilon}$.
\end{theorem}
```

<a name="item-20-5"></a>

## Item 20.5

Theorem 20.5, page 57, TeX lines 4341–4351. **Relative.** Arithmetic.Large.theorem20_5 proves the full open range by geometric subdivision of the agreement primes.

**Registered Lean declarations**

[`theorem20_5`](../QuadraticTwists/ResonatorFinal.lean#L49)

```tex
\begin{theorem}\label{thm:pairlarge}
For fixed $D_1,D_2$ let $0<c<1/\sqrt{2}$ and put
\[
 H_K=\exp\!\left(c\sqrt{\frac{\log K}{\log\log K}}\right).
\]
For each $\varepsilon>0$,
\[
 \#\mathcal A_K(H_K,H_K)
 \gg_{D_1,D_2,c,\varepsilon} K^{1-\varepsilon}.
\]
\end{theorem}
```

<a name="item-21-1"></a>

## Item 21.1

Theorem 21.1, page 59, TeX lines 4564–4583. **Relative.** [Rank applications](../QuadraticTwists/ZPolynomialMoments.lean) supply Transfer.from_formulas to the arithmetic proof. The declarations rank_from_formulas, derivative_from_formulas, simple_from_formulas and exponential_from_formulas give the optimized result, derivative thresholds, simple zeros at bounded conductor and the exponential estimate. The event uses a maximum over indices of the specified parity. Uniformity is encoded by arbitrary admissible sequences. The Legendre family, Bonnet recurrence for the specializations and analytic input bundles are explicit parameters. The variational proof uses cutoff profiles.

**Registered Lean declarations**

[`rank_theorem_free`](../QuadraticTwists/RankTheoremFree.lean#L27) · [`derivative_theorem_free`](../QuadraticTwists/RankTheoremFree.lean#L38) · [`rank_from_formulas`](../QuadraticTwists/ZPolynomialMoments.lean#L203) · [`derivative_from_formulas`](../QuadraticTwists/ZPolynomialMoments.lean#L213) · [`simple_from_formulas`](../QuadraticTwists/ZPolynomialMoments.lean#L235) · [`exponential_from_formulas`](../QuadraticTwists/ZPolynomialMoments.lean#L222)

```tex
\begin{theorem}\label{thm:ranktails}
Fix $0\le\delta<1/2$, $C_0'>0$ and an integer $n\ge0$.
Let $b(K)\to\infty$ and put $B=\log\log K$. Uniformly for
$q\le C_0' K^\delta$ and $\sigma=(-1)^n$, in both ordinary
and harmonic counting,
\begin{equation}\label{eq:rankprob}
 \Pr\left(\max_{j\in I_n}|A_j(f)|\ge
             (\log K)^{-1/2}e^{-b(K)\sqrt B}\right)
 \ \ge\ \frac{S_n(a_\delta)}{1+S_n(a_\delta)}-o(1).
\end{equation}
For $n=1$ this gives a lower proportion
\begin{equation}\label{eq:explicitderiv}
 1-\left(\frac{3+3\delta}{4+\delta}\right)^3-o(1)
 \quad\text{for}\quad
 |L'(f\otimes\chi_D,K/2)|\ge (\log K)^{1/2}e^{-b(K)\sqrt B}.
\end{equation}
This includes the threshold $(\log K)^{1/2-\epsilon}$ for every
fixed $\epsilon>0$. For every fixed twist of negative root number,
at least $37/64-o(1)$ of the forms have a simple central zero.
\end{theorem}
```

<a name="item-21-2"></a>

## Item 21.2

Proposition 21.2, page 60, TeX lines 4642–4653. **Relative.** [Closed interval moments](../QuadraticTwists/ZZPolynomialProfiles.lean). The declaration `polynomial_moments_smooth` gives both limits for two arbitrary smooth functions on [0,a], arbitrary fixed real coefficient vectors of the specified parity and finite sums of local Hecke modes. It follows from `polynomial_moments_continuous`. Neither profile has an endpoint condition. The intermediate estimates for `Rank.Test` are applied at fixed cutoff, and the mass bound for translated strips allows removal of the cutoff. The identities `polyY_formula` and `polyE_formula` identify the statistic and kernel. See [Status.md](Status.md) for the representation of local tests, order of limits and interpretation of uniformity. Neither result assumes `Residue.CoefficientLimits`.

**Registered Lean declarations**

[`moments_free`](../QuadraticTwists/RankTheoremFree.lean#L51) · [`identify`](../QuadraticTwists/DerivativeResidue.lean#L361) · [`polyE_formula`](../QuadraticTwists/ZPolynomialMoments.lean#L60) · [`polynomial_moments`](../QuadraticTwists/ZPolynomialMoments.lean#L170) · [`polyY_formula`](../QuadraticTwists/ZPolynomialMoments.lean#L54) · [`polynomial_moments_continuous`](../QuadraticTwists/ZZPolynomialProfiles.lean#L68) · [`polynomial_moments_smooth`](../QuadraticTwists/ZZPolynomialProfiles.lean#L95)

```tex
\begin{proposition}\label{prop:rankmom}
Let $\mathcal C$ be a polynomial test at a fixed set $P$ of primes. Write
$Y(g,R)=\mathcal M[g]A_R/(2c_Q T)$, with $Q$ and $c_Q$ as in the
mollifier construction. For $R,S$ of parity $\sigma$,
\begin{align*}
 \mathbb E_K[\mathcal C Y(g,R)]&=\langle \mathcal C\rangle_P m(g,R)+o(1),\\
 \mathbb E_K[\mathcal C Y(g,R)Y(G,S)]
 &=\langle \mathcal C\rangle_P\left(m(g,R)m(G,S)
  +\int_0^a\!\int_0^1 E(g,R)E(G,S)\,dy\,dx\right)+o(1).
\end{align*}
The errors are uniform in the indicated discriminants.
\end{proposition}
```

<a name="item-22-1"></a>

## Item 22.1

Theorem 22.1, page 65, TeX lines 5006–5021. **Relative.** [The quarter lower bound along individual eligible weights](../../hilbert/coord/Applications.md#item-22-1). The family has order K. For each q < 1/4 the proportion eventually exceeds q on the weights with the required sign. This is a lower limit, with no balance condition. The finite-union observation after the theorem is a further mathematical deduction.

```tex
\begin{theorem}\label{main}
Under these hypotheses, $\#\calF_{\bk}\asymp K$ for large $K$.
For any real function $h(K)\to+\infty$ put
\[
 b_h(K)=(\log K)^{-1/2}\exp\{-h(K)\sqrt{\log\log K}\}.
\]
Then, through the individual weights satisfying \eqref{sign},
\[
 \liminf_{K\to\infty}
 \frac{\#\{\rho\in\calF_{\bk}:
  |L(1/2,\rho\otimes\chi)|>b_h(K)\}}{\#\calF_{\bk}}
 \ \ge\ \frac14 .
\]
In particular one can take the threshold $(\log K)^{-1/2-\eps}$
for each fixed $\eps>0$, or require simply nonvanishing.
\end{theorem}
```

<a name="item-22-2"></a>

## Item 22.2

Corollary 22.2, page 66, TeX lines 5039–5047. **Relative.** [The quarter bound when N divides D](../../hilbert/coord/Applications.md#item-22-2). Use the divisibility branch with (−1)^(K/2) D > 0, both in the whole newspace and for each fixed pattern of Atkin–Lehner signs.

```tex
\begin{corollary}\label{rational}
Let $N$ be fixed and squarefree and let $D$ be a fixed fundamental
discriminant with $N\mid D$. If $(-1)^{K/2}D>0$, the lower limit of
the proportion of normalized newforms in
$S_K^{\rm new}(\Gamma_0(N))$ for which
$|L(f\otimes\chi_D,K/2)|>b_h(K)$ is at least $1/4$.
The same holds in each fixed choice of Atkin--Lehner signs at $p\mid N$.
Here the argument $K/2$ uses classical Fourier coefficients.
\end{corollary}
```

<a name="item-22-3"></a>

## Item 22.3

Corollary 22.3, page 66, TeX lines 5063–5072. **Relative.** [Local Hecke statistics and conditioning on boxes](../../hilbert/coord/Applications.md#item-22-3). Use the original representation for the Hecke coordinates. The means range over all admissible weights. The bounds with the central-value event inserted are restricted to eligible weights.

```tex
\begin{corollary}\label{hilbertlocal}
In Theorem~\ref{main} one may in addition condition on a fixed
box of normalized Hecke eigenvalues of $\rho$ at finitely many
places outside $S_0$, each interval in $[-2,2]$ having nonempty
interior. More generally for a nonnegative continuous test $G$
at such a set $P$, the limiting mean of $G$ is $\nu_P(G)$ and
the lower limit with the event inserted is at least $\nu_P(G)/4$.
Here $\nu_P$ is the product of $w_q\,d\mu_{\rm ST}$ with $q$
the respective residue cardinalities, as in Section~\ref{intro}.
\end{corollary}
```

<a name="item-23-1"></a>

## Item 23.1

Lemma 23.1, page 67, TeX lines 5148–5156. **Relative.** [Local tests for conductor and sign conditions](../../hilbert/coord/Applications.md#item-23-1). The approximation is uniform on the tempered dual with a common conductor bound for the supports. The indicated conductor cutoffs are exact.

```tex
\begin{lemma}\label{localtest}
On all irreducible tempered representations $\sigma$ of $G$ there
are compactly supported smooth tests acting as $A(\sigma)P_0$,
$0\le A\le1$, approximating uniformly the indicator of any specified
conductors and signs for $\sigma$ and $\sigma\otimes\chi_v$,
provided one of the conductors is fixed. The supports of the
spectral functions lie in a common bounded conductor range.
For $r\ge2$ the multiplier $\1_{a(\sigma)\le r}$ is available exactly.
\end{lemma}
```

<a name="item-23-2"></a>

## Item 23.2

Lemma 23.2, page 69, TeX lines 5285–5298. **Relative.** [Local scalars and transforms](../../hilbert/coord/Applications.md#item-23-2). Use the same normalized Kirillov model, shell vector, Haar measures and additive character in both scalar identities.

```tex
\begin{lemma}\label{localscalar}
Suppose $\sigma(f)=A(\sigma)P_0$ as above. Then
\[
 B(f)=f(1)=\int A\,d\mu_v,\qquad
 B^w(f)=\int \epsilon(\sigma) A(\sigma)\,d\mu_v(\sigma).
\]
For $\delta=1,w$, write $B^\delta=B,B^w$, respectively.
If $db$ gives $\OO_v$ mass one, then
\begin{align}
 \int f(a(y)\delta n(b))\psi^0(b)\dd b\dx y
    &=\zeta_v(1) B^\delta(f),\label{localWT}\\
 \int f(n(b))\psi^0(b)\dd b&=\zeta_v(1) B(f).\label{localWW}
\end{align}
\end{lemma}
```

<a name="item-24-1"></a>

## Item 24.1

Proposition 24.1, page 70, TeX lines 5404–5421. **Relative.** [Three trace estimates for a common choice of tests](../../hilbert/coord/Applications.md#item-24-1). The three estimates use common spectral data. The identification of the real part of the regular remainder with that remainder on these tests uses the inversion argument in the input notes.

```tex
\begin{proposition}\label{traces}
For $1\le m\le K$, uniformly with the local tests fixed, one has
\begin{align}
 {\cal E}_S(A;\lambda_\pi(\m))
 &= B\1_{\m=\OO_F}+O_\eps\big(K^{-3+\eps}m^{3/2+\eps}\big),
       \label{ww}\\
 {\cal E}_S(A;\lambda_\pi(\m)L_S)
 &= B_+m^{-1/2}+O_\eps\big(K^{-3/2+\eps}m^{5/2+\eps}\big),
       \label{wt}\\
 {\cal E}_S(A;\lambda_\pi(\m)L_S^2)
 &=2\kappa_S\frac{\tau(\m)}{\sqrt m}
   \left[B_+\left(\log K-\tfrac12\log m\right)+C_{\bk,f}\right]
   +{\cal R}(\m),\label{tt}\\
 |{\cal R}(\m)|&\ll_\eps K^{-1/2}m^{1/2+\eps}.\label{abstt}
\end{align}
Here $C_{\bk,f}=O_f(1)$ is independent of $\m$. Implied constants
can also depend on $F,S$ and the local test functions.
\end{proposition}
```

<a name="item-27-1"></a>

## Item 27.1

Proposition 27.1, page 78, TeX lines 5975–5982. **Relative.** [Average bound for the regular orbits](../../hilbert/coord/Applications.md#item-27-1). The geometric estimate applies for 1 ≤ R ≤ K^(2/3). Taking the real part costs at most the complex absolute value and requires no reality assertion for arbitrary tests.

```tex
\begin{proposition}\label{prop:quarter}
For $1\le R\le K^{2/3}$ and every $\eps>0$ one has
\begin{equation}\label{eq:quarter}
 \sum_{\substack{\N\m\le R\\(\m,S)=1}}
    \frac{|\mathcal R(\m)|}{\sqrt{\N\m}}
 \ll_{\eps,F,S,f_S} K^{-1/3+\eps}\sqrt R .
\end{equation}
\end{proposition}
```

<a name="item-29-1"></a>

## Item 29.1

Lemma 29.1, page 87, TeX lines 6671–6678. **Relative.** [Normalization of the harmonic weights](../../hilbert/coord/Applications.md#item-29-1). Use the selected vector in each admitted summand for each permitted S. The ordinary smooth Whittaker norm formula and the identification of the tensor on which it is applied are external inputs.

```tex
\begin{lemma}\label{normlemma}
There is a positive $c(F)$, independent of $\pi,S,\bk$, such that
\begin{equation}\label{weight}
 d_S(\pi) W_S(\pi)=\frac{c(F)}{\prod_{v\mid\infty}(k_v-1)}
                 =:a_{\bk}.
\end{equation}
Here $\pi$ is spherical off $S$ at finite places.
\end{lemma}
```

<a name="item-29-2"></a>

## Item 29.2

Lemma 29.2, page 88, TeX lines 6740–6748. **Relative.** [Uniform removal of harmonic weights](../../hilbert/coord/Applications.md#item-29-2). The supremum over subsets is inside the weight limsup. Take the product-height limsup before the cutoff tends to infinity. This comparison applies to both signs.

```tex
\begin{lemma}\label{locweight}
Uniformly over all subsets $\mathcal A_{\bk}$ of the family in
\eqref{harm},
\[
 \lim_{R\to\infty}\limsup_{K\to\infty}
 \left|a_{\bk}\#\mathcal A_{\bk}-
     \sum_{\pi\in\mathcal A_{\bk}}d_{S_R}(\pi)\right|=0 .
\]
\end{lemma}
```

<a name="item-30-1"></a>

## Item 30.1

Corollary 30.1, page 91, TeX lines 6985–6990. **Relative.** [Atkin–Lehner patterns at squarefree level](../../hilbert/coord/Applications.md#item-30-1). The general branch gives a quarter in each positive pattern and pointwise vanishing in every negative pattern. The whole-space eighth through all even weights uses nonempty residual support, equivalently N₀ > 1.

```tex
\begin{corollary}\label{allpatterns}
In each pattern with \eqref{clas} positive the lower limit is at
least $1/4$ at the threshold of Theorem~\ref{main}. In each negative
pattern all values vanish. If $N_0>1$, the lower limit in the
whole newspace, through all even weights, is at least $1/8$.
\end{corollary}
```
