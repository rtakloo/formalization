# Growing lists, Theorem 20.1 and Corollary 20.2

Manuscript lines 3563–3575, 3830–3886. The public results in
`GrowingTheorem.lean` are `Exceptions.ListCharacters.Batch.theorem_20_1`
and `Exceptions.ListCharacters.Batch.corollary_20_2`. The seven modules
here discharge the list-specific inputs left open in [Exceptions](Exceptions.md)
and [ListCross](ListCross.md).

* `ListCharacters` implements `Batch` on the existing population, with a
  nonempty finite row of distinct admissible primitive quadratic characters
  and their analytic continuations. The order condition allows conductor
  one. Inflating to levels divisible by the square of the product of all
  conductors realizes `Products`. Equality at that common level descends
  to the least common multiple and gives equality of primitive twists.
  The common parity and classification give distinct conductors.
  `disk_free` identifies the primitive product in `Products` with the one
  in the mixed moment. `exceptional` gives the negligible exceptional
  fraction including the diagonal.
* `GrowingPair` proves `clipped_pair` via `CrossPad.sharp_uniform` on
  nonexceptional pairs, subtracting the ordinary local trace. The
  residual is identically zero on bad pairs, so no choice of a good
  pair is needed when a row has none. The two squares plus one give
  an integrable majorant with bounded harmonic means for clipping.
* `ListTransfer` proves `one_column` along every sequence of column
  choices, using the sharp single moments, domination by harmonic mass,
  smoothing and absolute leakage. The second moment has an eventual
  majorant converging to 1 + (1 + δ)/θ.
* `GrowingSelection` chooses maxima in each finite row, separately for
  the first moment deficit, second moment and masked mixed residual.
  The common error tends to zero. A fourth maximum bounds the average
  absolute unsuccessful contribution after interchanging finite sums.
* `GrowingRows` uses the real central value with a weak ≥ threshold.
  Reality and Kohnen–Zagier nonnegativity identify it with the norm.
  Applying `Exceptions.theorem20_1` gives both conclusions under every
  fixed positive truncation. `GrowingLaw` transfers the upper limsup and
  density one to counting measure, first choosing a fixed truncation
  to make the transfer error small and only then taking the weight limit.
* `GrowingTheorem` constructs the transfer inputs via `from_formulas`.
  Truncation one is normalized harmonic measure by `harmonic_event`.
  Theorem 20.1 retains 0 < δ < 1/2 and any positive conductor constant,
  with the conductor bound only required eventually. For every 0 < α < 1
  the upper bound is min(1, 4(1+δ)α/((1−2δ)(1−α))).
  The density-one statement permits all natural s = o(t), including zero.
  For Corollary 20.2 eventual domination of any fixed positive power of
  log K by K^(1/4) gives the conductor bound.

## Relative inputs

The degree-one, height-one Thorner–Zaman bound (Theorem 1.2 as
identified in [Exceptions](Exceptions.md)) is used as `Density zeros`.
Here `zeros.family Q` enumerates all primitive complex characters of
positive integral conductor at most Q for Q ≥ 1. The summand is only the
indicator of existence of an L-function zero with real part strictly
greater than σ and ordinate of absolute value at most one. For σ ≥ 0
this is bounded by the usual zero count with multiplicity, up to at
most one extra term for the trivial character if needed at the pole.
That term can be absorbed by increasing the implied constant.

Other relative inputs are the existing Mertens estimates, square-trace
classical inputs, Fourier inversion and Fresnel formula, Ramanujan,
ordered Dirichlet convergence at one, primitive Hadamard formulas,
Kohnen–Zagier nonnegativity for the row, positive weights,
Eichler–Selberg and the symmetric-square norm formula. The batch sign,
distinctness, weight and list growth, diverging threshold parameter
and conductor restrictions are explicit. No list moment estimate is
a hypothesis of either public result.
