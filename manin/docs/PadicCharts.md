# Centered coordinates in Lemmas 6.2 and 6.3

The [tube calculation](../Manin/PadicTube.lean) starts at a split place. It takes a finite disjoint covering of a first-contact tube by residue cells, the local chart data, two point counts and a character of modulus one with kernel ℤₚ. It also requires almost everywhere strong measurability of the phase for the conditioned measure. It proves the raw tube mass, the bound for every integral coset and the character estimate. [The character construction](PadicShell.md) gives one choice of local character.

[The unscaled calculation](PadicDisk.md) gives the centered hypothesis from the original metric coordinates. It also derives phase integrability from continuity of the local function and the kernel of the character.

## Coordinate law

Take d ≥ 1 and the [additive Haar probability](../Manin/PadicHaar.lean) σ on ℤₚ. Use w in ℤₚ with nonzero reduction, normal coordinate x = pw and d−1 centered tangential coordinates y. Each tangential coordinate belongs to the subtype of elements reducing to zero. The [transverse measure](../Manin/PadicTransverse.lean) is the product of the restrictions to these disks times 1/p. Its mass is p⁻ᵈ, including for d = 1. Using the subtype ensures that the chart inverse is required only on the centered disks.

[The centered construction](../Manin/PadicCentered.lean) requires a measurable parameterization and inverse coordinates on each cell. The inverse must recover (y,w) throughout the parameter domain with w a unit. The restricted local measure must be the pushforward of the transverse measure times σ restricted to the unit locus. These assumptions give each cell mass (p−1)/pᵈ⁺¹. The [partition argument](../Manin/PadicPartition.lean) includes every exceptional cell in this computation. For n cells the raw mass is n(p−1)/pᵈ⁺¹. Division by the mass of the entire local space is a separate step in [Lemma 6.2](ContactTubes.md).

## Regular numerator and conditioning

On each good cell write f = B(y,pw)/(pw)ᵐ. The residue of B(y,0) is a single nonzero value throughout the transverse disk. In the normal parameter B must preserve congruences on pℤₚ. This holds for [integral rational expressions](../Manin/PadicNumerator.lean) with denominator a unit at zero and for [pointwise limits of integral polynomials](../Manin/PadicLimits.lean), including convergent integral power series. No convergence rate uniform in y is required.

[Conditioning on the full tube](../Manin/PadicCondition.lean) rescales only the transverse measure in each cell. The [chart argument](../Manin/PadicCoordinates.lean) gives equal weights to all nonzero normal residues. For m > 1, replacing w by w + pᵐ⁻¹ changes pw by pᵐ and hence fixes the numerator modulo pᵐ. The map in the cell acts by reading coordinates, adding pᵐ⁻¹, then applying the parameterization. The [transport proof](../Manin/ChartTransport.lean) checks invariance on each restricted measure.

## Quantitative hypotheses and remaining work

Write N = p raised to d−1. Assume |n−N| ≤ AN/√p and at most CN/p exceptions, with C ≥ 0. For 0 < m < p, p ≥ (2A)² and p ≥ 2(2C+2), the point count guarantees positive tube mass. Under the conditioned probability, every integral coset has preimage of mass at most (2C+2m)/p. The absolute value of the character mean is at most 1/2. The companion theorem `nil_residue_of_raw` supplies the [layer argument](NilResidues.md) from raw charts, a layer identity and integrability.

For the paper, construct the charts after spreading out, verify their measure identity and the pole expression in these coordinates, establish the two counts with uniform constants, and match the local phase and height normalization. The estimates here apply to split places. The geometric statements at all good places in Lemma 6.2 still require the general local model.
