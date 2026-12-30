# Height inequality and the semisimple case

This initial audit covers one external result and its use in
[arXiv:2612.37749v1](https://arxiv.org/abs/2612.37749v1). The labels below
refer to that version. It records dependencies for future proofs.

## External input [56], Theorem A

The cited declaration is `OAI.NumberTheory.Vojta.truncated_height_inequality`.
I checked its signature and the presence of a proof in the
[solution at d8a83e95f278, lines 40–61](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Vojta/Main.lean#L40-L61).
The [comparison file, lines 252–263](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/TruncatedVojta.lean#L252-L263)
ends the statement with a placeholder. Only the solution is a proof source.
[Sutherland's report [75], TruncatedVojta](https://math.mit.edu/~drew/vojta/)
records successful comparison and kernel replay using Lean 4.34.1 for the
original build. This project uses Lean 4.19.0. I did not import or replay
that external development here.

Over a number field, fix a smooth proper integral variety, a normal crossings
divisor, a big line bundle, a counting model, a degree bound at least one and
positive ε. The proper closed exceptional set is chosen **before** the two
Weil heights. The additive constant follows the heights and must work for
every eligible point and presentation of its minimal field. See the
[checked definitions, lines 145–183 and 239–262](https://math.mit.edu/~drew/vojta/logs/TruncatedVojta.lean).

## Internal step still open

[Lemma A.1, pp. 166–167](https://arxiv.org/pdf/2612.37749v1#page=166)
must specialize the external theorem to give
[(V0), equation (18.1), p. 85](https://arxiv.org/pdf/2612.37749v1#page=85).
For the empty divisor the contact term vanishes. With degree bound one
the discriminant term is constant. Multiplying by `[F : ℚ]` changes it to
`log |disc F|`, absorbed in the additive constant. This arithmetic matches
the cited definitions. Lean still needs the geometric and metric comparisons,
including very ample implying big, the counting model, the canonical bundle
identification, rational point descent, and uniform comparison of absolute
Weil heights on algebraic points. Changes of adelic metrics on rational
points must preserve the exceptional set.

## Where to pass the hypothesis

For general (G), the relevant path through the paper is
[(V0) → Lemma 26.2 → Proposition 26.3 → Theorem 23.1](https://arxiv.org/pdf/2612.37749v1#page=105)
→ [Proposition 27.1 → (21.2)](https://arxiv.org/pdf/2612.37749v1#page=106)
→ [Theorem 21.3](https://arxiv.org/pdf/2612.37749v1#page=97).
In Lemma 26.2 the inequality applies to a resolution of a component of the
stable closure. Its hypotheses must be checked on that resolution.

Use (21.2) as the input to the counting argument, with uniformity over
admissible scales. [Corollary 21.4](https://arxiv.org/pdf/2612.37749v1#page=97)
handles the anisotropic case by compactness.
[Proposition 36.2](https://arxiv.org/pdf/2612.37749v1#page=136) supplies a
direct estimate for the particular blowup in Example 36.1. Neither route
requires (V0). Keep it out of [(S) and (H)](https://arxiv.org/pdf/2612.37749v1#page=2)
as well. These are dependencies read from the paper, with the proofs of the
intermediate results still to be formalized.
