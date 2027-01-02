# §28 unrestricted block law, issue #62

This source audit is partial. The full block law and Proposition 30.2 remain open.

## Source comparison

| Claim | arXiv:2612.37749v1 | Existing Lean input | Required bridge |
| --- | --- | --- | --- |
| Prime choices are normalized before exclusions | Lemma 19.2, pp. 92–93; §28, p. 108 | `UnitaryMarkFixed.lean` proves nonnegativity and mass one for `unitaryMarkProbability w x = ∏ₐ (pₐ m(Wₐ))⁻¹`, assuming every window is nonempty. | Match the actual §28 slots and weights to these windows and reciprocal masses, or prove normalization for the paper's specified weights. §28 permits normalized nonnegative slot weights with a maximum bound. It does not identify them automatically with the §19 reciprocal law. |
| All stage and auxiliary prime choices have original product weights | §28, p. 108; §30, p. 115 | `UnitaryMarkChoice w` is the finite product over slots of `UnitaryMarkWindows`; its `separate` field makes windows disjoint. `UnitaryMarkEnlarged.lean` regroups blocks without changing original prime weights. | Construct the exact finite stage and auxiliary-copy index, windows, labels and ranges. Preserve choices whose later collision or exclusion tests vanish. |
| Each local right-`K`-coset receives its contact mass | §20, p. 94 | No construction was identified in the inspected arithmetic Lean files of the normalized contact-type Haar law pushed to the finite right-coset support. | Define the local group, contact type, support, normalized measure and pushforward, then prove nonnegativity and total mass one. The paper allows unequal coset masses and does not require a contact type to be a union of cosets. |
| The raw §30 sample has the manuscript law | §30, p. 115 | `EntropyGlobalRecordCoherence.lean` defines `Raw58 W T B` and `rawMass58 w x` from an abstract stage law. `EntropyCanonicalStageViews.lean` assumes `Replay.Canonical.Laws w T`, including `positive`, `nn`, and `one`. | Identify actual §28 block types and weights with `W_b`, `w`, and unrestricted raw mass. Include zero-weight values and repeated tags. |

The §19 theorem supplies a prime-only normalization lemma under its nonempty-window hypothesis. Its use for the actual §28 law still needs a source-to-Lean identification. The generic `Laws` record does not establish that application.

## Access and checks

An independent reviewer downloaded and read the exact [arXiv:2612.37749v1 PDF](https://arxiv.org/pdf/2612.37749v1), §§19–20, 28, and 30, pp. 92–94, 108, and 115. A separate reviewer inspected the arithmetic Lean sources at `2fb9aac292f767772f3824228c81a32ccca72326` and iPad sample interfaces at `2e548358ff15c13df6289fd1b0a2f8c8c3cfff33`. The current checkout has no `lean` or `lake` executable or Mathlib package cache. No Lean build, type check, or proof verification was performed for issue #62. The prime-only Lean milestone remains pending.
