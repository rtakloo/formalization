# First-contact tubes in §6

These are conditional results for [Lemmas 6.2 and 6.3](https://arxiv.org/pdf/2612.37749v1). The remaining geometric inputs include the integral charts, the character comparison and uniform bounds across split places. None of these inputs is a Lean axiom.

The [finite-place calculation](PlaceTubes.md) supplies the arithmetic of the first and second reductions and derives the mass from the local coordinate law.

## Mass and height

[ContactTube](../Manin/ContactTube.lean) models reduction modulo the square of a good prime. The projection to the first residue point must lie in the smooth open away from other branches. Of the q normal residues, one gives contact of order at least two and is excluded. Local constancy gives clopenness. Stability follows when integral right translation acts on the second reduction, preserves the chosen open, and preserves the excluded residue condition. The metric identities with a parameter of absolute value 1/q give the logarithmic coordinate and local height.

With full residue fibers of mass 1/qᵈ and q equal normal parts, the relative mass for N smooth points is N(q−1)/(qᵈ⁺¹ω). Here ω is the mass of the **whole compactification** for the local metric measure. At a split prime take just one geometric component. [ContactRate](../Manin/ContactRate.lean) gives error O(q⁻³ᐟ²) from 1/q and an eventual lower bound 1/(2q), assuming N = qᵈ⁻¹(1 + O(1/√q)) and ω = 1 + O(1/q). For the second estimate apply Lemma 3.2 with trivial phase, unit integral mass and boundedly many branches, verifying that the boundary has measure zero. See [the local counts](LocalSources.md) for the degree and uniformity requirements.

## Conditional probability on one component

Pull both measures to the open orbit or use the same chart. On this tube the metric measure restricts to q raised to −κⱼ times the Haar restriction. [TubeCondition](../Manin/TubeCondition.lean) shows that this scale cancels in the conditional measure. Equal point fibers give mass 1/N per point. Above each point the q−1 normal units have equal shares. Neither ambient measure needs to be finite.

The points where the reduced numerator vanishes remain in the tube. These are distinct from the excluded normal residues above. [ShellExceptional](../Manin/ShellExceptional.lean) bounds their conditional mass by 2C/p from a count at most C pᵈ⁻¹/p and |N − pᵈ⁻¹| ≤ A pᵈ⁻¹/√p once p ≥ (2A)². In the Lean theorem, the main term pᵈ⁻¹ is named N and the actual count is Fintype.card P. To use this bound, spread out finitely many charts with a regular numerator generically a unit. Bound the degree and dimension of its zero locus after deleting finitely many primes.

## Two estimates at a split prime

[ShellTube](../Manin/ShellTube.lean) gives a bound (2C+2m)/p for every additive coset and 1/2 for the absolute character average on the conditional probability. It uses the count estimates above and p ≥ 2(2C+2), with p not dividing the positive pole order m. [ShellPoint](../Manin/ShellData.lean) records the data at each remaining point.

* For the coset estimate, membership of f−u in the integers determines at most one reduction of pᵐf. This reduction is a nonzero multiple of the inverse m-th power of the normal unit. [ShellFibers](../Manin/ShellFibers.lean) bounds its fibers by the degree m. No additivity of f is required.
* For m = 1 the normalized phase average over the units is −1/(p−1). Take the residue ring equal to the prime field, reduction the identity, and the uniformizer class zero.
* For m > 1 take R = ℤ/pᵐℤ, ϖ the class of p and reduction to the prime field. The phase Ψ on R evaluates the local character at a lift divided by pᵐ. Its restriction along multiplication by ϖᵐ⁻¹ must agree with the residue character ψ after reduction. The kernel condition on ψ uses that the residue field is prime.
* Write x = pw in integral coordinates. At fixed remaining coordinates, replacing w by w + pᵐ⁻¹ changes x by pᵐ, leaving the regular numerator unchanged modulo pᵐ. [ShellDigit](../Manin/ShellDigit.lean) expands the inverse power using a square-zero increment. [ShellPhase](../Manin/ShellPhase.lean) gives a fixed multiplier different from one in each normal residue cell. [ShellCells](../Manin/ShellCells.lean) proves exact cancellation if the shift preserves the restricted measure. This uses finite congruences in place of the paper's change of parameter.

In the actual application verify integrability, the normal residue implications, the conductor and the shifts in integral étale coordinates. Extend each shift measurably outside its cell. The normalized measure of every coset has a common upper bound, which also bounds the supremum in §5.
