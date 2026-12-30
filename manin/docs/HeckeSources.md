# Analytic inputs for Lemma 8.1

[The manuscript, v1](https://arxiv.org/pdf/2612.37749v1#page=41) uses the three coefficients 1 + Re(cχ(𝔞)) with c in {0,1,i}. Each belongs to [0,2]. The L-series are for χ and the conjugate character evaluated at the **same** complex s. Conjugating the value of the first L-series would also conjugate s.

## Global zeta integrals and ordinary ideal series

[Tate, 1950 thesis, Main Theorem 4.4.1, p. 44](https://sites.math.rutgers.edu/~alexk/2023S572/Tate1950.pdf#page=49) continues the global zeta integral of an admissible test function in the idèle class quasi-character. The only possible poles are simple and occur at the trivial quasi-character and the norm. The scan has the original thesis pagination. The manuscript cites the 1967 reprint.

For a number field K and a unitary character trivial on the positive diagonal, twisting by the s-power of the norm gives a family. On the positive diagonal the norm is r raised to the absolute degree of K. Equality to either exceptional quasi-character for all r > 0 forces s = 0 or s = 1 respectively. Either equality on the entire idèle class group then forces χ trivial. This also applies to the conjugate character.

[Tate §4.5, pp. 48–53](https://sites.math.rutgers.edu/~alexk/2023S572/Tate1950.pdf#page=53) relates the integral to an Euler product and a series over integral ideals. [The local computations in §2.5](https://sites.math.rutgers.edu/~alexk/2023S572/Tate1950.pdf#page=21) determine the factors that must be removed. Use the uniformizer value χ(π) and the local norm of π equal to the inverse residue cardinality. At excluded finite places, restrict to units and cancel the character there. At infinity multiply a Gaussian by the inverse angular character and the compensating radial power. At a complex place with angular exponent m the multiplier is r^|m| exp(−imθ). At a real place of parity δ it is x^δ. The resulting shifted gamma factors must be checked for regularity and nonvanishing on Re s > 0. The ordinary ideal series are used on Re s > 1. If the exceptional set is enlarged to include primes of the different for the chosen Haar measures, restore every newly removed unramified factor. The denominator 1 − χ(π) N𝔭⁻ˢ is nonzero there because the second term has modulus less than one. Retain the scalar factors of local volumes when comparing residues.

The ordinary untwisted series has deleted residue A equal to the ordinary Dedekind zeta residue times the product of 1 − 1/N𝔭 over the distinct omitted finite primes. It is this A that is common to the three twists. A residue of a completed integral requires the comparison above. For nontrivial χ the two character terms are regular on the required domain.

## A precise Tauberian input

The manuscript refers to [Lang, Algebraic Number Theory, Chapter XV, §3](https://link.springer.com/chapter/10.1007/978-1-4612-0853-2_15). The publisher preview did not expose the full section. We use the independently checked special case of [Ryo Kato, Theorem 3.1, p. 52 (2015)](https://rikkyo.repo.nii.ac.jp/record/11536/files/AA00610867_64-01_04.pdf#page=6), also [arXiv:1406.0427, p. 5](https://arxiv.org/pdf/1406.0427#page=5), with d = m = ℓ = 1.

Fix a sequence of nonnegative real coefficients indexed by integers n ≥ 1. Its Dirichlet series must converge absolutely on Re s > 1. Assume a meromorphic continuation to an open set containing Re s ≥ 1, holomorphic there except at 1, with a simple pole at 1 and positive real residue A. Then as real X tends to infinity the sum for n ≤ X divided by X tends to A. Here Γ(1) = 1. No vertical growth bound is used.

Group the ideals coprime to the modulus by their positive integral norms. Each fiber is finite, including for the trivial character. The bound by twice the untwisted coefficients gives absolute convergence from the ordinary zeta series. [Norm fibers](../Manin/NormFibers.lean) and [the grouped series](../Manin/HeckeSeries.lean) identify the grouped sum through X with the original norm window before applying [the real and imaginary part argument](../Manin/HeckeSplit.lean).

## Lean deductions

[The diagonal calculation](../Manin/TateLine.lean) differentiates along the positive diagonal. [The comparison step](../Manin/TateComparison.lean) divides by the nonvanishing factors and intersects the continuation domains. [The Tauberian deduction](../Manin/HeckeTauberian.lean) applies the one external statement three times. [The combined application](../Manin/HeckeApplication.lean) concludes cancellation on the norm windows.

The input `TateComparison` existentially quantifies the global function and the comparison factor. It does not construct the Tate integral. With a factor identically one, proving this premise would already require the corresponding analytic continuation. The intended application must supply the actual functions, specify the character convention, prove the local identities, and relate the integral to the Euler series. The regular part and positive residue of the deleted untwisted zeta series are also explicit inputs.

## Review status

The source audit checked the cited statements and the normalization needed in the application. The idèle class group, analytic comparison of the three series and construction of the data for the external theorems are separate Lean obligations. The external results must remain explicit hypotheses on their full domains of application.
