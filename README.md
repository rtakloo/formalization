# Quadratic twists of automorphic forms

Relative formalization in Lean 4 of Sections 1–30 of Ramin Takloo-Bighash’s
[*Quadratic twists of automorphic forms*, v1](https://hexagonmath.org/2612.06160v1).

| Part | Numbered results | Indexed Lean theorems | Guide |
|---|---:|---:|---|
| [Classical modular forms, §§1–21](nonvanishing/) | 28 | 5,480 | [Proofs](nonvanishing/verification/final.tsv) · [Hypotheses](nonvanishing/docs/Premises.md) |
| [Hilbert modular forms, §§22–30](hilbert/README.md) | 10 | 5,828 | [Applications and inputs](hilbert/coord/Applications.md) · [Audit](hilbert/verification/Audit.txt) |
| **Total** | **38** | **11,308** | [Statement register](nonvanishing/docs/Claims.md) |

**What Lean verifies.** Lean checks the deductions from explicitly stated hypotheses.
These include results from the literature and conditions on the data. Matching the
formal data to the objects of the paper and checking the applicability and
normalizations of external results are mathematical arguments outside Lean.
The two axiom audits report only `propext`, `Classical.choice` and `Quot.sound`.
The theorem parameters remain premises.

## Read a proof

| Statement | Conclusion | Where to start |
|---|---|---|
| Theorem 1.1 | Simultaneous nonvanishing for two fixed twists | [Common lower bound](nonvanishing/QuadraticTwists/SemiPowers.lean#L364) |
| Theorem 1.2 | Joint logarithmic windows and local tests | [Windows](nonvanishing/QuadraticTwists/CountingWindows.lean#L75) · [Local laws](nonvanishing/QuadraticTwists/ZWindowLaws.lean) |
| Theorem 21.1 | Rank bounds and the lower bound 37/64 for simple central zeros | [Rank bounds](nonvanishing/QuadraticTwists/ZPolynomialMoments.lean#L203) · [Simple zeros](nonvanishing/QuadraticTwists/ZPolynomialMoments.lean#L235) |
| Proposition 21.2 | First and mixed moments for independent smooth profiles on a closed interval | [Continuous profiles](nonvanishing/QuadraticTwists/ZZPolynomialProfiles.lean#L68) · [Smooth profiles](nonvanishing/QuadraticTwists/ZZPolynomialProfiles.lean#L95) |
| Theorem 22.1 | Lower limit of at least 1/4 through individual eligible weights | [Main theorem and weight quantifiers](hilbert/coord/Applications.md#item-22-1) |
| Corollaries 22.2 and 30.1 | Rational level and Atkin–Lehner sign patterns | [Specializations](hilbert/coord/RationalApplications.md) |
| Corollary 22.3 | Local Hecke statistics and conditioning on boxes | [Local distribution](hilbert/coord/LocalApplication.md) |
| Proposition 24.1 | Three trace estimates on the same family | [Trace identities and assumptions](hilbert/coord/Applications.md#item-24-1) |
| Lemmas 29.1 and 29.2 | Normalization and uniform removal of harmonic weights | [Norm](hilbert/coord/Applications.md#item-29-1) · [Comparison](hilbert/coord/Applications.md#item-29-2) |

## Reproduce the checks

Use Git, Bash, Python 3 and [Lean via elan](https://leanprover-community.github.io/get_started.html).
The classical project pins Lean 4.19.0 and Mathlib `c44e0c8`. The Hilbert modules
import this library. Run the two checks in order from a fresh checkout.

```bash
git clone https://github.com/rtakloo/formalization.git
cd formalization
cd nonvanishing
lake exe cache get
bash check.sh
bash tools/check-axioms.sh
lake env lean tools/Edge.lean
cd ..
bash hilbert/check.sh --premises hilbert-report.txt
```

A complete source build can be lengthy. For an inventory check without Lean,
run `bash hilbert/check.sh --dry-run`. See the [classical build guide](nonvanishing/README.md)
and [Hilbert build guide](hilbert/README.md) for the exact scope of each check.

## Manuscript versions

[Manuscript.tsv](Manuscript.tsv) gives the labels, inclusive TeX line ranges and
SHA-256 digests of the 38 numbered statement blocks in v1. The TeX source digest is
`7423a464433fd02bb820b7802c992968040736ad312799fc087231543db0a763`.
Each statement block agrees with the [December 22 register](nonvanishing/docs/Submission.tsv).
Its pagination and the [classical source notes](nonvanishing/docs/Status.md) refer
to the earlier manuscript. Section 1.8 of v1 describes the classical verification
then available. The Hilbert extension is included here.

The [source notes on earlier work](nonvanishing/docs/External.md#iwaniec-and-sarnak)
explain the comparison with Iwaniec and Sarnak and the origins of the methods.
The earlier handovers and [single-file distribution](nonvanishing/distribution/)
are historical records.
