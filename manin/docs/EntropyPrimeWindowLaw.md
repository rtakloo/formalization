# Prime-only reciprocal law for a fixed stage grid

The Lean source `Manin/EntropyPrimeWindowLaw.lean` restricts one global
`UnitaryMarkWindows K S (Fin B × α)` grid to its individual stages. Here `B`
is a local Lean variable for the **number of stages**, not the manuscript's
height parameter B. This is the
fixed eligible-prime, place and label data used in the marked-prime machinery;
`unitary_mark_fixed` constructs such a grid from fixed windows when its input
parameters are supplied. The proof assumes every stage/slot window is nonempty.

The global grid's `separate` condition proves that windows, and hence selected
primes, at different stages are disjoint. The `b`th zero-based grid stage is the
canonical sample's ordinal `b+1`. The code extends this finite family
periodically to other natural indices solely because `Canonical.Laws` asks for a
law at every index; only indices `1,…,B` occur in the original `B`-stage
sample. At an actual ordinal, its weight is the existing
`unitaryMarkProbability` of that stage, with no collision filter and no
renormalization. Existing `unitary_mark_probability_nonneg` and
`unitary_mark_probability_sum` give `Canonical.Laws`; the unit-seeded
`Canonical.pool_nn` and `Canonical.pool_one` give nonnegative, total-one mass
for the common **prime-only** sample, including all auxiliary copies.

This is one permitted reciprocal-prime choice within §28's normalized slot
weights. It does not construct or identify the manuscript's specified
`s_* = n(n²+1)` slots, their prime ranges, or the required maximum-weight
bound. It does not prove that the manuscript's §28 slot windows and
weights are this global grid for every admissible box, or that the necessary
windows are nonempty in the required uniform range. The §20 normalized
right-K-coset contact law, its possibly unequal masses, the full §28 prime
times coset block weights, and the identification with the actual rational
frame sample remain open. No conclusion about Proposition 30.2 follows from
this prime-only normalization.

Direct Lean 4.19.0 check passed:

```sh
cd manin
lake env lean Manin/EntropyPrimeWindowLaw.lean
```

The file printed the axiom lists of all ten theorems; each list was a subset
of `propext`, `Classical.choice` and `Quot.sound`. A source scan found no
`sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`. No full Manin build or
kernel dependency audit was run for this file. Bootstrap should independently
review its scope and integrate it as a prime-only reduction.
