# Hilbert modular forms in a single weight

This directory contains the Lean proofs for Sections 22–30 of
[*Quadratic twists of automorphic forms*](https://hexagonmath.org/2612.06160v1).
The [ten applications](coord/Applications.md) link each paper statement to
the relevant Lean declarations, their types, and the arguments for applying
them to the objects of the paper.

## What is verified

There are 1,541 Hilbert modules and 5,828 indexed theorems. The
[theorem index](coord/Index.tsv) lists declarations by module. Its optional
tag and line fields are development references. Use the
[manuscript table](../Manuscript.tsv) for the exact v1 statement locations.

Lean checks implications under explicit hypotheses. The mathematical
identification of the data and the use of external theorems are explained
in the following guides.

* [Local models](coord/LocalInputs.md) and [trace estimates](coord/TraceInputs.md)
  specify the representations, Haar measures and spectral inputs.
* [Packet data](coord/PacketInputs.md), [norm conventions](coord/NormInputs.md)
  and [analytic inputs](coord/AnalyticInputs.md) describe the original and
  twisted families, functional equations, conductor calculations and density estimate.
* [Main theorem and harmonic weights](coord/PairedApplications.md) and
  [local statistics](coord/LocalApplication.md) describe the order of limits
  and the distinction between the original and twisted Hecke coordinates.
* [Rational inputs](coord/RationalInputs.md), [continuous representatives](coord/ContinuousNorm.md)
  and [rational applications](coord/RationalApplications.md) explain the
  squarefree level, Atkin–Lehner patterns and central-value normalization.

The [audit](verification/Audit.txt) covers the entire Hilbert index.
The union of transitive axioms is `propext`, `Classical.choice` and
`Quot.sound`. The [report index](verification/Reports.tsv) gives the
file and starting line of each theorem in the checked output. Each
`THEOREM` block prints its type. Each `INPUT` line identifies an outer
proposition-valued argument by position. The 30,234 occurrences count
repetitions. Bundled hypotheses require inspecting the relevant definitions.

## Build from source

Use the Lean toolchain pinned by [the classical library](../nonvanishing/lean-toolchain).
With Git, elan, Python 3.9 or newer and Bash installed, run from the repository root.

```bash
(cd nonvanishing && lake exe cache get && lake build)
bash hilbert/check.sh --premises hilbert-report.txt
```

The script resolves Lean through the classical Lake project, builds the
Hilbert modules in dependency order in a temporary directory, compiles
[PremiseAudit.lean](PremiseAudit.lean), runs [Regression.lean](Regression.lean)
and checks all indexed names, the axiom union and the premise count in one
Lean environment. Allow time and temporary storage for a full source build.
The temporary directory is removed on exit. The optional `--premises` argument
saves the full combined output to a **new** file. To check only the source
inventory and import order without running Lean, use `bash hilbert/check.sh --dry-run`.

For an independent classical audit follow the [classical instructions](../nonvanishing/README.md).
On macOS the checksum command for these release files is
`(cd hilbert && shasum -a 256 -c SHA256SUMS)`. On Linux use `sha256sum -c SHA256SUMS`
in the same directory.

## Checkpoint verification

The release was checked with Lean 4.19.0 on Apple Silicon using the verified
compiled checkpoint for unchanged dependencies. New and changed proofs were
compiled natively. The combined run checked every indexed theorem and the
regression examples. To audit an existing, independently verified set of
compiled objects, supply `--checkpoint DIR` with the directory containing
the matching Hilbert `.olean` files. The optional `--base DIR` selects the
classical Lake project. A checkpoint run trusts the supplied objects. Use
the source build to establish correspondence independently.

The [published report](verification/Reports.tsv) is split into numbered
text files at theorem boundaries. To reconstruct the audited output from
the repository root, run

```bash
(head -n 1 hilbert/verification/Audit.txt && cat hilbert/verification/Premises-*.txt) > recorded.txt
```

The SHA-256 in the audit refers to this file. Generated binder names can
vary across runs. When reconciling the original individual checks with the
combined check, Lean printed the fifth binder of `harmonic_pattern_isolate`
and `harmonic_pattern_vanish` as `Module ℂ W` in isolation and
`_root_.Module ℂ W` in the combined report. A separate Lean inspection
confirmed the same root constant and matching type hashes. The report here
preserves the combined output. The [rational compatibility check](coord/RationalCheck.md)
also tests the reverse lift as an argument to both rational results.
