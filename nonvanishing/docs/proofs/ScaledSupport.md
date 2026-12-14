# Support on the scaled domain

R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, Lemma 7.1, (7.1) and the first paragraph after (7.3), with the same reduction in §9. Lean namespace `QuadraticTwists.Scaled`.

`support` treats any two periods with common multiple Q = gq, where q denotes the reduced modulus. At c = gC and signed frequencies ga, gb, a nonzero coefficient gives a nonzero summand indexed by a unit h modulo gC. The two divisibilities of `Poisson.congruences` with `Poisson.additive` cancel g separately, giving qvh + a = Cm and qh⁻¹ + b = Cn. Multiplying these congruences and using hh⁻¹ ≡ 1 modulo gC proves C ∣ q²v − ab. This separate cancellation is necessary when C and g have common factors. For example, C ∣ g(q²v − ab) alone would be insufficient. Since h⁻¹ and q are coprime to C, a Bézout identity for qh⁻¹ and C now gives gcd(|b|,C) = 1.

There is no added character hypothesis. The proof allows C = 1, either sign of each frequency and any natural v. Positivity of the complementary variable and equality of the two signs enter in the reindexing of the saddle candidates.
