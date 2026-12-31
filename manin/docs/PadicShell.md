# Split-place characters and Lemma 6.3

[The local estimates](../Manin/PadicEstimate.lean) apply to any complex additive character of ℚₚ of modulus one with kernel ℤₚ. Fix an integer m with 0 < m < p. Suppose the disjoint good cells have complement of probability at most C/p and each has the [p-adic description](../Manin/PadicPoint.lean) below. If p ≥ 2(C+2) and the phase is integrable, the preimage under f of every coset of ℤₚ has measure at most (C+2m)/p, and the mean of the phase has absolute value at most 1/2.

## One character at all levels

[PadicCharacter](../Manin/PadicCharacter.lean) constructs a continuous character θ by representing each class modulo ℤₚ by a rational in ℤ[1/p]. Two such representatives differ by an integer. The value on a/pⁿ is exp(2πi a/pⁿ) for a an integer. [PadicStandard](../Manin/PadicStandard.lean) chooses this character once for each p, before the pole, the measure and the good cells are given.

The positive sign is a convention in this construction. The manuscript specifies the adelic character induced by the trace. To use the specific construction, check the sign at infinity and the conjugation in the layer character. The estimates for a general θ also work with the opposite convention. The exact kernel assertion here concerns the rational p-adic field. At other places the trace pairing needs separate treatment.

[PadicShell](../Manin/PadicShell.lean) constructs the finite character Ψ of ℤ/pᵐℤ by applying θ to an integral lift divided by pᵐ. Two lifts have equal phase exactly when their residues agree. With ψ the corresponding character at level one, [PadicParameters](../Manin/PadicParameters.lean) gives Ψ(pᵐ⁻¹y) = ψ(y mod p). In particular, ψ has trivial kernel.

## From coordinates to finite sums

On one good residue cell write the normal coordinate as pw with w in ℤₚˣ. The local function is b w⁻ᵐ/pᵐ where b is integral with fixed nonzero reduction a. If two function values differ by an integer of ℚₚ then their scaled numerators agree modulo p. This fixes a times the inverse mth power of the residue of w on each occupied coset. The number of possible normal residues is at most m.

The [reduction](../Manin/PadicReduction.lean) uses equal masses on the nonzero normal residues. For m = 1, summing over them gives the average −1/(p−1). For m > 1, translating w by pᵐ⁻¹ preserves the residue and changes the highest digit. The numerator b must be unchanged modulo pᵐ, a stronger condition than having a constant reduction modulo p. The [translation on ℤₚ](../Manin/PadicShift.lean) preserves additive Haar measure on each residue fiber.

[PadicResidue](../Manin/PadicResidue.lean) supplies the finite character and point data for [the unipotent application](NilResidues.md). For the higher-layer separation it suffices to take the integral scalar 1 because θ has kernel ℤₚ.

## Open comparisons

The [field isometry](SplitCompletion.md) supplies the local field at each selected place. Identify the given character there, verify the Haar and height normalization, and construct the cell partition after spreading out the [boundary pole equation](BoundaryPole.md). The [centered chart argument](PadicCharts.md) derives the uniform fiber law and translation on the conditioned measure. Realize the regular numerator in these coordinates and prove the exceptional-set estimate. The individual coordinate tests do not yet identify these objects on the manuscript's compactification.
