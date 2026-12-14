# Quadratic twists in Lean 4

**Partial formalization • 13 December 2026 • Chicago**

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, version `Quadratic_Twists_2026-12-13_18-02-00_CST.pdf`, 92 pages. The section, equation and theorem numbers below refer to that version. The checksum of the source PDF is `97af9a2a9aa4ede0ae20f226aca04f4a49496a13b44aba4ba7ec8915b33cb4ca` (SHA-256). The PDF is unchanged and separate from this package.

**[certain] Scope.** The project proves the probability lemma, real-variable calculations, estimates for the projection constants, the first-derivative optimization, and several implications from moment estimates. The arithmetic theorems of the paper remain conditional in this formalization. In particular, no theorem in this package derives simultaneous nonvanishing solely from the hypotheses on the discriminants and the weight. This distinction concerns the formalization and carries no verdict on the paper's handwritten proofs.

## Start here

All names in the table have prefix `QuadraticTwists.`. Use `Theorems.tsv` for a searchable index with file and line numbers. A public theorem count includes supporting results and multiple versions of a conclusion.

| Paper | Lean entry point | What Lean proves | What remains an input or lies outside the project |
|---|---|---|---|
| §3 | `Projection.phase_mixed`, `shifted_deriv_bounds`, `shifted_deriv_anti` in that namespace | Differentiation of the arctangent phase, a mixed derivative and bounds and monotonicity for the shifted derivative under the stated parameter restrictions | The exponential sums, trace formula and aggregate error estimates |
| §§10–12 | `Projection.ordinary_change_basis`, `Projection.logarithmic_change_basis`, `Projection.density_cancellation`, `Moments.Family.ordinary_counting` | Local identities, a mean-square comparison and a passage to cardinalities | Local distribution of eigenvalues, construction of the approximants, mollifier asymptotics |
| Lemma 13.1 | `General.intersection_limit` and `lemma13_1` | The probability inequality and existence of the outer right limit, with a second proof for finite weighted families | Only the probability lemma's moment and regularity hypotheses |
| §§14–15 | `Projection.projection_integral`, `Projection.c_bounds`, `Projection.residual_gap`, `Projection.small_lt`, `components_bound` | Four real integrals, exact logarithm bounds, the numerical separation, and the finite restricted-norm bound behind (15.2) | Identification of the real integrals with the prime sums and the moment estimates for the projection |
| Theorem 1.1 | `PairData.positive_threshold`, `Arithmetic.Pair.weighted`, `Arithmetic.Pair.ordinary` | A fixed positive threshold for the mollified values and the lower limit \(10^{-16}\) for the joint central nonzero event under the inputs below | Construction of the families, continuations, mollifiers and moment estimates, and the ordinary-measure approximation |
| Theorem 1.2, §§16–18, Theorem 20.3 | `PairData.uncondition` | A conditional mass estimate passes to a lower bound \(z\,10^{-16}\) for a target event | The conditioned moments, probability limit \(z\), event comparison, Gaussian limit, rectangle approximation and arithmetic uniformity |
| Theorem 1.4 and §10 | `Moments.Family.single_twist`, `Arithmetic.Instance.central_lower` | Lower fraction \((1-2\delta)/(4+\delta)\) from bounds for all interior lengths, including \(1/4\) at \(\delta=0\) | Estimates for the threshold event and uniformity over \(q\ll K^\delta\) |
| Theorem 19.1 | `Moments.Family.fixed_list_of_pairs`, `fixed_list` and `growing_prefix` in that namespace | The lower bound \(t/(t+3)\) and the density-one argument for fixed numbers of successes using blocks | Pairwise moments and negligible contribution on failure for the twists. The span assertion of Theorem 19.2 is outside the project |
| Theorem 20.1 | `Lists.growing_lists` | The full limiting inequality for lists from `Lists.PairInputs`, including \(s=o(t)\) | Arithmetic estimates and verification that only \(o(t^2)\) ordered pairs are exceptional |
| Theorems 20.4–20.5 | `Law.product_count`, `Law.exponential_count` | Finite lower bounds \(K^{1-\varepsilon}/(q_1q_2)\) and \(K^{1-\varepsilon}\) with explicit sufficient moment inequalities | Cubic moments, the mixed surplus, individual weight bounds and the resonator estimates at the desired height |
| Theorem 21.1 | `Derivative.sharp`, `Derivative.optimize`, `Arithmetic.Instance.simple_lower_smooth`, `Moments.Family.rank_fraction` | The first-derivative optimization and conditional simple-zero bound \(37/64\). The general rank argument takes the limiting quotient as input | Functional equation, Proposition 21.2, failure estimates, general Legendre optimization and rank interpretation |
| §§22–30 | `Moments.Family.hilbert_local`, `Moments.Family.hilbert_quarter` | Numerical and limiting steps from the specified local tests and approximation hypotheses | Hilbert modular forms, the Hilbert trace and moment formulas, local analysis, choice of tests and removal of harmonic weights |

## Three proofs in detail

### 1. The intersection lemma

A row of `General.Experiment` contains a probability measure, measurable \(X,Y\), the statistic \(T\), and integrability of the five expressions used by the proof. The sample space can change with the natural-number index \(k\). Write \(E_a=\{\min(|X|,|Y|)\ge a\}\). Assume bounded second moments, \(\mathbb E XY\to1\), \(\mathbb E(X+Y-T)^2\to d\) with \(0<d<4\), and a third absolute moment bounded eventually by a sequence tending to \(C^3\), \(C>0\). Then

\[
\lim_{a\downarrow0}\liminf_{k\to\infty}\Pr_k(E_a)
\ \ge\ \left(\frac{2-\sqrt d}{C}\right)^6 .
\]

Take \(C=10\) and \(d=2/\theta-2c\) for (13.1). The third-norm assumption is encoded in cubed form. The formal theorem uses integrable representatives in each row. Discarding finitely many initial weights is harmless for a limiting application.

The general proof integrates the pointwise inequality, for \(u,z>0\),

\[
4XY \le 4a(1+X^2+Y^2)+(1+z)(X+Y-T)^2+
(1+1/z)\left(\frac{2|T|^3}{3u}+\frac{u^2}{3}\mathbf1_{E_a}\right).
\]

For \(0<q<(2-\sqrt d)/C\), choose \(u=C/q^2\) and \(z=Cq/\sqrt d\). A probability at most \(q^6\) would leave a limiting upper bound \((\sqrt d+Cq)^2<4\) apart from the cutoff loss. Fix a small positive \(a\) first. The proof derives the eventual strict inequality \(\Pr_k(E_a)>q^6\), takes the lower limit in \(k\), and uses monotonicity in \(a\). The separate finite proof uses restricted norms and accepts zero atom weights.

### 2. Joint nonvanishing

The passage to \(10^{-16}\) needs the separate component bounds of §15. Substituting \(C=10\) into Lemma 13.1 alone would lose strength. For \(\theta=3333/10000\), Lean checks \(1.025<c<1.027\) and

\[
2-\sqrt{2/\theta-2c}>0.012,\qquad
2\sqrt p+2.52p^{1/4}+4.58p^{1/6}<0.011
\quad(0\le p\le10^{-16}).
\]

In `PairData` the second moments of both normalized statistics must converge to \(1+1/\theta\), their mixed moment to \(1\), and both \(\mathbb E[T(V_1+V_2)]\) and \(\mathbb E[T^2]\) to \(4+2c\). The decomposition \(T=2+P_1+P_2+D_1+D_2\) has fourth-norm bounds tending to 1.26 for the two prime parts and third-norm bounds tending to 2.29 for the two semiprime parts. Existence of functions with these bounds is part of the hypothesis. The strict gap gives a fixed positive cutoff simultaneously for both normalized values. The event then implies joint nonvanishing.

`Arithmetic.Population` requires a full basis of level-one cusp forms of weight \(2\ell\), first Fourier coefficient one and the Hecke recurrences at every prime. `Arithmetic.Twist` specifies a primitive Dirichlet character of order dividing two. `Arithmetic.Continued` requires an entire function agreeing with the twisted Fourier-coefficient series for \(\Re s>\ell+1\). Uniqueness follows from the identity principle. The center is evaluated at \(s=\ell\). The project leaves existence of these data and identification with fundamental discriminants to subsequent work.

For distinct compatible twists, `Arithmetic.Pair.HasMoments` asks for two real multipliers of the real parts of the central values and a projection satisfying `PairData`. The implication only needs the fact that a zero has zero real part. The ordinary-counting result additionally requires test laws whose probabilities are bounded above by the corresponding cardinal fractions plus an error tending to zero, eventually for all sets at each fixed test. A theorem about arbitrary input sequences does not by itself show that a prescribed conductor range supplies the inputs.

### 3. Optimizing the first derivative

For \(R(y)=y\), `Derivative.first_eq` and `Derivative.excess_eq` identify the moment functionals from §21 with

\[
m(g)=\int_0^a (1+x)g(x)\,dx,\qquad
e(g)=\int_0^a g(x)^2/3\,dx .
\]

`Derivative.sharp` proves \(m(g)^2\le ((1+a)^3-1)e(g)\) for any continuous profile and \(a>0\). For \(0<b<a<A\) the formal proof uses the smooth function

\[
g(x)=3(1+x)\,\mathrm{smoothTransition}\left(\frac{a+b-2x}{a-b}\right).
\]

It equals \(3(1+x)\) through \(b\) and vanishes from \((a+b)/2\) onwards. Thus \(m(g)\ge(1+b)^3-1\) and \(0\le e(g)\le m(g)\). The moment lower fraction is at least \(1-(1+b)^{-3}\). Taking \(a=(A+b)/2\) and then \(b\uparrow A\) gives \(1-(1+A)^{-3}\). At \(A=1/3\) this is \(37/64\).

For each fixed admissible smooth profile, `Derivative.Inputs` requires a statistic with limiting first moment \(m(g)\), a negligible signed first moment on the complement of the derivative event and a second-moment upper envelope tending to \(m(g)^2+e(g)\). These are the arithmetic tasks behind Proposition 21.2 and the use of (10.7). No optimized quotient is assumed in `simple_lower_smooth`. The other route, `simple_lower`, accepts the abstract `RankProfiles` hypothesis. At a central zero, `Arithmetic.Instance.completed_deriv` proves that the derivative of the normalized completion equals the derivative of the original continued twist. Vanishing itself uses the assumed negative-sign functional equation.

## How to inspect the proofs

**[certain] Verification.** The package contains 11 proof modules with 3,358 lines and 152 public theorem declarations. A fresh build of the project modules used the pinned dependencies and cached Mathlib objects. Lean also checked the consolidated source independently as one file. No project source declares an axiom or uses `sorry`, `admit` or `native_decide`. The axiom check covers every public theorem listed in `Theorems.tsv`. The only dependencies reported are `propext`, `Classical.choice` and `Quot.sound`. The explicit arguments of a theorem are hypotheses, so this audit cannot discharge a missing moment estimate. No independent rebuild of Lean or replay of all Mathlib proofs was performed.

The package uses [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0) and [Mathlib at c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). The Lake manifest pins the dependency revisions. Mathlib supplies the definitions of modular forms, q-expansions, Dirichlet characters and Dirichlet series, the analytic identity principle, Bochner and interval integration, the Gamma function, smooth transition functions, and real analysis used here. The arguments and numbering are based on the supplied article, with the alternative pointwise estimate and smooth-profile argument described above. No external arithmetic estimate is introduced as a Lean axiom.

With Elan, Git, Bash and Python 3 available, run these commands in the extracted project directory. The first command fetches the precompiled dependencies for the actual Mathlib imports and needs network access on a new installation.

```bash
lake exe cache get $(grep -h '^import Mathlib\.' QuadraticTwists/*.lean | awk '{print $2}' | sort -u)
bash check.sh
```

`check.sh` runs `lake build`, then `lake env lean Audit.lean`, compares all reports with the index, and rejects unexpected axiom dependencies. The recorded build, axiom output and tool versions are in `verification/`. The separate consolidated file needs the same Mathlib version. Use it on its own in a matching Mathlib project, since importing both versions would define the names twice.

To see the hypotheses in the modular project, put the following in a fresh file and use `lake env lean` on it.

```lean
import QuadraticTwists
open QuadraticTwists
#check General.intersection_limit
#print PairData
#print Arithmetic.Pair.HasMoments
#check Arithmetic.Pair.ordinary
#print Moments.Family.Bounds
#print Derivative.Inputs
#check Arithmetic.Instance.simple_lower_smooth
#print axioms Arithmetic.Instance.simple_lower_smooth
```

## Where the formalization should resume

**[likely] Highest-value next step.** Work backward from `Arithmetic.Pair.HasMoments`. Construct the arithmetic probability laws and the mollified rows with the article's normalizations. Prove the diagonal and mixed limits of Proposition 12.1 and then the projected limits and component estimates of Lemma 14.1. This separates the number theory from the checked implication in `Pair.lean`.

A major upstream target is Theorem 2.1. For the paper's error \(E_q(r)\), the required aggregate estimate is

\[
\sum_{r\le R}\frac{|E_q(r)|}{\sqrt r}
 \ll_{\eta,\varepsilon} K^{-1/3+\varepsilon}q^{2/3}\sqrt R,
\qquad R\ge1,\quad q^2R\le K^{1-\eta},\quad q^{4/3}R\le K^{2/3}.
\]

The corresponding first-moment formula, the mixed estimates of §9, and the uniform weight-removal arguments also need proofs. None follows from the phase calculus alone. The general Hilbert modular case requires additional arithmetic definitions and independent analysis. An end-to-end result would need to construct these objects and derive the estimates from the hypotheses of each original theorem.
