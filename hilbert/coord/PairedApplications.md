# Applying the norm and paired estimates

The equations used here are proved in the linked Lean declarations. The choice of the actual automorphic objects and the use of the external theorems are mathematical specializations. The [packet](PacketInputs.md), [analytic](AnalyticInputs.md), [trace](TraceInputs.md) and [norm](NormInputs.md) notes specify the standard inputs.

## The norm equation for an individual representation

For Lemma 29.1, fix any permitted S and admitted index i spherical outside S. Set E = S. Use the constant sequence of this weight in the [packet construction](../HilbertHarmonicSelectedShells.lean#L276). Select coefficients by [harmonic_coefficient_selection](../HilbertHarmonicCoefficientChoice.lean#L89). At every prime of S take the test cutoff covering the actual conductor of i and use zero local twist exponent. The multiplier there is nonzero. Thus [harmonic_selected_vector](../HilbertHarmonicSelectedShells.lean#L85) supplies both a ray packet and a selected tensor in the correct summand. No lower bound on a weight index and no membership in an eventual image family enter this step.

### Why the selected vector is a pure tensor

Write z for the unit vector in the summand Qᵢ given by the [selected tensor](../HilbertHarmonicSelectedShells.lean#L65) and [ray packet](../HilbertHarmonicIndexedRay.lean#L102) conditions. The following identification uses the actual equivariant restricted tensor decomposition and smooth realization from the [trace application](TraceInputs.md).

At w ∈ S split Qᵢ as X_w ⊗ H′, using the irreducible [local model](LocalInputs.md) for X_w. Write h for the unit vector corresponding to the indicator of the units in its Kirillov realization. For g supported at w the packet action and pairing laws, with all other factors normalized, give

    ⟨z, π(g)z⟩ = ⟨h, π_w(g)h⟩.

By unitarity the Gram matrices of any finite lists of corresponding translates agree. Hence π_w(g)h ↦ π(g)z extends linearly and by completion to an isometric intertwiner V from X_w into Qᵢ. The translates span densely by local irreducibility. Contract V against each bounded linear functional on H′. The resulting endomorphism of X_w commutes with the local representation and is scalar by Schur's lemma. All such slices of z = Vh therefore lie in the line of h. It follows that z belongs to ℂh ⊗ H′. Repeat at every w ∈ S.

At good places outside S the packet laws give maximal compact invariance both at listed coordinates and at omitted ones. The spherical lines there are one-dimensional. Their unit generators give the reference vectors of the restricted tensor product. Elementary tensors with a perpendicular factor at any such place are orthogonal to z, so density fixes the full spherical tail. At each real place the prescribed positive rotation weight selects the one-dimensional lowest line. Together these conditions specify the pure tensor up to phase.

The local stabilizers and smooth real lowest vectors give a smooth cuspidal vector. Its genuine continuous representative agrees with the selected one almost everywhere, hence everywhere by full support. Its Whittaker integral therefore uses precisely this representative and the same global character. This reasoning applies to any witness satisfying both packet conditions and uses no norm formula for arbitrary continuous vectors.

### Calculation of the mass

Use the full finite adjoint function g of i and the completed Rankin function R against its contragredient, without the conductor power. Use the first section of [the analytic notes](AnalyticInputs.md) for the right germ and the pole, and the ordinary [Michel–Venkatesh formula](NormInputs.md) on the vector just selected. With the local data of adjoint_selected_base take T = S and the identity twist in [harmonic_vector_source](../HilbertHarmonicSelectedJoin.lean#L76) and [harmonic_selected_weight](../HilbertHarmonicSelectedJoin.lean#L102). The source and target may be this same packet. The resulting coefficient mass d is the actual shifted coefficient mass at S. The deleted adjoint value is g(1) times the exceptional inverse Euler polynomials at one. Division by the deleted zeta at two gives W. The conclusion gives positive d, W and c(F) and

    d W = c(F) / ∏ᵥ (kᵥ−1).

The Haar choices and field are fixed before i, S or the weights vary. Applying the equation again at S ∪ {v} for an additional spherical prime v and dividing gives d(S ∪ {v}) / d(S) = Lᵥ(1,Ad)/ζᵥ(2). This proof of the individual formula uses neither an arbitrary continuous-vector norm identity nor the family cutoffs.

## One realization for the counting and comparison arguments

1. Choose H using [harmonic_weight_exhaustion](../HilbertHarmonicWeightExhaustion.lean#L48) on the infinite places. It lists each admissible tuple of half-weights once, with product of twice the coordinates tending to infinity. Build the spectral decomposition and disks as in the trace specialization. Keep the same realization throughout, including the additive domain, component embeddings and the local Kirillov models. Use the actual local sign and conductor compatibility witnesses of [the packet note](PacketInputs.md).
2. Let ρ be the original row of exact conductor with mandatory translated signs γ, and the original signs and translated conductor exponents wherever prescribed. Use the single determinant twist tw. The adjoint label, polynomial at a bad place and inducing character data are chosen on the original row. Use the actual standard coefficients, physical summand and Rankin function on its translated image. The polynomial of the adjoint is unchanged by the scalar twist. At an overlap the local reciprocal parameter uses the same inertia quotient and the same geometric Frobenius element for both actions. Its two-dimensional matrix on the twist is χᵥ(ϖ)g when the original matrix is g.
3. Keep the full output of harmonic_selected_shells. Apply [harmonic_selected_join](../HilbertHarmonicSelectedJoin.lean#L170) to the packet, nonzero coefficient, occurrence and tensor at the base and at each required enlargement. The two ordinary norm inputs follow from the preceding vector argument on the respective representatives. Keep the original exceptional set fixed in the analytic deletion. In the enlarged case the order is eventually in the cutoff, then eventually in the weight index.
4. For [harmonic_named_lift](../HilbertHarmonicNamedLift.lean#L189) fix the quadratic extensions before the character set and the bound on induced members. Supply the actual common family of distinct cuspidal adjoint classes, local factors and analytic functions. Use the extended polynomials returned by the preceding step, their bad-place identities, and the first two parameter fields restricted to cuspidal labels. Apply the image projection on each eventual row. Use the identical projected lift and paired occurrence conclusion for all consumers. No new bound on the size of a fiber or on the exceptional subset is assumed.

## Theorem 22.1

Apply [harmonic_paired_main](../HilbertHarmonicPairedMain.lean#L54) with the original row, translated central function Z(i) = G(tw i)(1/2), and the common paired data. Write b for the product of the local compatible-set masses, and c(F) for the field constant denoted by c₁ in the Lean proof. The theorem gives positive b and c(F). The lower and upper count constants are b 2^(−[F:ℚ])/(2c(F)) and 2b/c(F), respectively. The counts apply in either phase.

For an admissible tuple h put row(h) = ρ(H⁻¹h) using the left inverse of the enumeration. Coverage gives H(H⁻¹h) = h and injectivity gives row(H n) = ρ(n). Thus its product height, actual class and Hecke coordinates agree without choices of a new spectrum. Use [harmonic_weight_quarter](../HilbertHarmonicWeightExhaustion.lean#L171) with phase predicate ∏ᵥ(−1)^hᵥ ∏w∈E ηw = 1. For every real h₀ tending to infinity take h₀ composed with the product height. For every q < 1/4 the proportion above the strict threshold exceeds q at every sufficiently large eligible individual weight. This yields the liminf bound. The theorem also gives the logarithmic bounds for every positive epsilon and nonvanishing. No balance of the coordinates is required. The negative phase uses the functional equation of [the same translated standard function](PacketInputs.md).

## Uniform weight comparison in Lemma 29.2

Use [harmonic_paired_weights](../HilbertHarmonicPairedWeights.lean#L145) with the common data above. In harmonicPairedLaw take the actual coefficient occurrence relation on the physical translated index. At R use the finite enlargement adjointCutoff E R and the corresponding vector. The norm of its occurring coefficient is independent of phase and representative. The involution sends subsets of the original row bijectively to subsets of the translated row. The finite maximum of the absolute discrepancy over all subsets therefore bounds every choice of subsets, including choices depending on the individual weight. The inner limsup is taken in the product-height filter on admissible tuples and the outer limit sends R to infinity. The tests admit both signs. The order of limits allows the weight threshold to depend on R.
