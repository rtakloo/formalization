# Finite characters in Lemma 3.3

[The vanishing theorem](../Manin/FiniteCount.lean) applies to the restricted product with a finite family of rows. One row must be missing or carry a nontrivial finite-order twist. The conclusion is the zero limit against every continuous compactly supported test. Both the ordinary and twisted local estimates, the conditions on the reference sets and phases, and the exceptional factor bounds are hypotheses. This route uses no Tauberian theorem.

## Count and character inputs

The ordinary count uses the elementary normalization 1 in absolute degree one. In higher degree it uses the full Dedekind zeta residue before deleting the specified Euler factors, via the fixed-field [class estimate](RaySources.md) and full residue limit at the base modulus. The degree condition in that input makes it vacuous in degree one.

For each nontrivial twist [FiniteCharacterInput](../Manin/FiniteTwist.lean) requires continuity and finite exponent, triviality on the principal idèles and unramifiedness outside the excluded primes. It also requires the Milne comparison in all degrees and the GRS estimate with the full zeta residue in degrees at least two for every modulus of the form qⁿq, where q is the original prime modulus. The [source comparison](RaySources.md) supplies the transfer from those external results. The identification of the actual phases remains open. See [the arithmetic handoff](ArithmeticProgress.md).

## Changing the conductor

[The Euler coordinate](../Manin/FiniteIdeleRow.lean) uses the count and mean for a single enlarged modulus supplied by the conductor argument. A nonzero exponent is unnecessary because qⁿq retains the original exclusions even at n = 0. [Equality of the rows](../Manin/FiniteModulus.lean) uses the same selected idèle for each prime of either modulus. For [other choices of uniformizer](../Manin/FiniteUniformizer.lean), the quotient is a unit at that prime and 1 at every other component. Single-place unramifiedness then identifies the two character values.

The [vanishing step](../Manin/FiniteVolume.lean) uses the zero coordinate mean in the product of the row means. This includes nontrivial degree-one finite twists. General unitary twists still require the analytic argument.
