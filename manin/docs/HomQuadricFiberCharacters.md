# Base-fiber characters on the explicit quadric

`HomQuadricFiberCharacters.lean` uses the same quotient `T\SL₂` and two concrete
line-bundle models as `HomQuadricOrbitHeightInstance.lean` and
`HomOrbitHeightCompatibility.lean`.

At the base projection `z₀ = diag(1,0)`, the stabilizer is
`t ↦ diag(t,t⁻¹)`. The canonical vector of the diagonal bundle `𝒪(D)` is
fixed by this torus. The row vector `(1,0)` of `𝒪(−1,0)` transforms as
`(1,0) diag(t,t⁻¹) = t(1,0)`. The theorem for an arbitrary stabilizing matrix
recovers its unique parameter `t` and this same fiber action.

These calculations use the existing linearizations and prove the stabilizer
characters for these **specific modeled fibers**. They do not identify the
two modeled bundles with an integral basis of the compactification's Picard
group, descend that basis over a number field, or construct an adelic measure.
In particular, they do not complete Proposition 1.1, (13.5), or Proposition
13.1. An actual Picard application must establish the geometric line-bundle
and rational-point descent identifications separately.

## Verification

- `lake env lean Manin/HomQuadricFiberCharacters.lean` passed with Lean 4.19.0 and the
  project imports. The only initial error was a row-action expression not unfolded
  in the proof of the line character; the corrected direct run passed.
- A direct run with `#print axioms` for `hom_qfc_boundary_character`,
  `hom_qfc_line_character`, and `hom_qfc_stabilizer_character` passed. Each theorem
  reported only `propext`, `Classical.choice`, and `Quot.sound`.
- No full Lake build or project-wide `check.py` was run for this isolated new file.
