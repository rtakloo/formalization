# Finite modulus and dyadic windows

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §5 nonzero frequencies, (5.8)–(5.10), and §9 for the common period. The namespace is `QuadraticTwists.DoublePoisson.Window`.

**Construction.** Take the common period parameter Q ≥ 1 and v ≥ 1 with Z = Q²v ≤ K. For 0 < ξ ≤ 1/20 write κ = 4B, where B = 4π exp(1) is the Petersson constant. Use c = k+1 for the modulus. For M = 2ᵐ and N = 2ⁿ, `criterion` identifies the retained boxes exactly by

- M,N < K Q K^ξ,
- c K < κ √(vMN).

Both boundaries belong to the discarded set. The proof includes the negative dyadic indices. Since M,N ≤ K³ and each reciprocal is bounded by (1+κ²)K³, both m and n belong to the integer interval from −⌈w⌉ through ⌈w⌉, where w = (log(1+κ²) + 3 log K)/log 2. Thus `count_boxes` gives at most (2w+3)² pairs of scales for a modulus. Every retained modulus satisfies c < κ K^ξ √Z. The finite outer sum uses the first ⌈κ K^ξ √Z⌉ moduli, allowing an empty final row.

**Frequency geometry.** If Z ≤ K^(1−η), `geometry` bounds the two frequency spacings M/(cQ), N/(cQ) from below by c K^(η−ξ)/κ². For C = 4π√(vMN)/c it proves 4π K/κ < C ≤ 4π K^(1+ξ) √Z. If ξ ≤ η/2, `scaling` gives C ≤ 4π K^(3/2) and both scales are at least K^(η−ξ)/κ².

**Truncation.** `truncate` uses the summable discarded contributions of DropBound, constructing the window explicitly and taking the constants before the period, weight, characters and insertion indices. The proof invokes the analytic bounds behind `omitted` directly to ensure this order of quantifiers. The specialization `square_truncate` uses the individual conductor and `mixed_truncate` uses the actual least common multiple of the conductors. `square_total` and `mixed_total` multiply by the full Petersson and character factors and sum over u dividing r. A saving of one additional power absorbs the bound τ(r) ≤ r ≤ K. The square case `moment` inserts the main term and retains an arbitrary power saving for q²r ≤ K^(1−η).

**Limit.** These windows are finite in c, m and n. Each retained box still has an infinite absolutely convergent series in the two Fourier frequencies. The quantitative removal of nonstationary frequencies and the full stationary-phase expansion of §6 remain separate analytic steps. No additional external analytic hypothesis is used in this module.

**Bounded frequency sets.** For a box of modulus d = k+1, the theorem `modes_cover` puts every pair of frequencies satisfying max(|A|,|B|) ≤ R into an explicit integer square of radius ⌈y⌉ with y = κ² R/(2π d K^(η−ξ)). Theorem `count_modes` gives at most (2y+3)² points. This count applies to every fixed bound R ≥ 0. [FiniteTrace](FiniteTrace.md) controls the terms beyond the frequency cutoff by applying the general nonstationary estimate.
