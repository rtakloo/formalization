# Quadratic twists in a single weight

Lean 4 formalization of the classical results in Ramin Takloo-Bighash’s
*Quadratic twists of modular and Hilbert modular forms in a single weight*,
22 December 2026, 10:41:37 CST. The [source notes on earlier work](nonvanishing/docs/External.md#iwaniec-and-sarnak) explain the comparison with Iwaniec and Sarnak and the origins of the methods used in the paper.

**Scope.** The [claim register](nonvanishing/docs/Claims.md) covers all 28 numbered results in
Sections 1–21. The proofs are relative to the [stated inputs](nonvanishing/docs/Premises.pdf).
These include theorems from the literature and hypotheses on the Hecke basis, analytic
continuations and Legendre family. The Hilbert modular results in Sections 22–30
are outside the verification claim.

Remark 1.6 on page 6 of the manuscript cites [proof revision `64f7b49167`](https://github.com/rtakloo/formalization/tree/64f7b49167c2e230a89b7a0c44d179080fa2a5ca/nonvanishing).
The [manuscript guide](nonvanishing/docs/Status.md) identifies the exact source and explains how the Lean statements correspond to the paper.

## Read a proof

| Manuscript | Result | Lean source |
| --- | --- | --- |
| Theorem 1.1, p. 2 | Simultaneous nonvanishing and a common lower bound for two fixed twists | [`theorem_1_1`](nonvanishing/QuadraticTwists/SemiPowers.lean#L364) |
| Theorem 1.2, p. 2 | Joint logarithmic windows and local tests | [`theorem_1_2`](nonvanishing/QuadraticTwists/CountingWindows.lean#L75) and [local laws](nonvanishing/QuadraticTwists/ZWindowLaws.lean) |
| Theorem 21.1, p. 59 | Rank bounds and a lower limit of at least 37/64 for the proportion of simple central zeros for each fixed twist of negative root number | [Rank bounds](nonvanishing/QuadraticTwists/ZPolynomialMoments.lean#L203) and [simple zeros](nonvanishing/QuadraticTwists/ZPolynomialMoments.lean#L235) |
| Proposition 21.2, p. 60 | First and mixed moments for two independent smooth profiles | [`polynomial_moments_smooth`](nonvanishing/QuadraticTwists/ZZPolynomialProfiles.lean#L95) |

Proposition 21.2 allows nonzero values at the right endpoint. Lean proves both
limits for [continuous profiles](nonvanishing/QuadraticTwists/ZZPolynomialProfiles.lean#L68)
on the closed interval and then specializes to smooth profiles. The
[application tests](nonvanishing/tools/Edge.lean) include the pair of functions
$g(x)=1$ and $f(x)=x$.

## Check the development

With Git, Python 3 and [Lean via elan](https://leanprover-community.github.io/get_started.html) installed, run

```bash
git clone https://github.com/rtakloo/formalization.git
cd formalization/nonvanishing
lake exe cache get
bash check.sh
bash tools/check-axioms.sh
lake env lean tools/Edge.lean
```

The [build guide](nonvanishing/README.md) explains the pinned versions, checksums and audit commands.
The [audit](nonvanishing/verification/audit.txt) covers 5,480 indexed public theorems and
9,347 proof declarations including generated and private helpers. Their combined
axiom set is `propext`, `Classical.choice` and `Quot.sound`.

Use the [current statement locations](nonvanishing/docs/Submission.tsv) and
[Lean declarations](nonvanishing/verification/final.tsv) for the December 22 paper.
Earlier handovers, recovery notes and the [single-file distribution](nonvanishing/distribution/)
document previous stages of the project.
