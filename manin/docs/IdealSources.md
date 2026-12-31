# Ideal counts in Lemma 3.3

[The manuscript, v1, pp. 24–25](https://arxiv.org/pdf/2612.37749v1#page=25) needs a linear main term for counts prime to a finite set and cancellation for nontrivial characters. These lead to limits for translates of the weighted log-norm series. The algebraic and analytic inputs have different scopes.

See [the formal application of the external inputs](RaySources.md) for the current quotient, prime convention and residue normalization.

## The class estimate

Reference [37] is Gun, Ramaré and Sivaraman, *Counting ideals in ray classes*, Journal of Number Theory 243 (2023), 13–37. [Published Theorem 1, p. 14](https://ramare-olivier.github.io/Maths/CountingIdeals-jnt.pdf#page=2) and [arXiv:2208.06602v2, p. 2](https://arxiv.org/pdf/2208.06602v2#page=2) agree on the estimate used here. The notation on the next page assumes an absolute degree of at least two.

Fix a number field K of degree n ≥ 2 and a nonzero integral ideal q. Write H for the narrow ray class group including all real places, α for the residue of the full Dedekind zeta function at 1, and φ(q) for the order of the units of the quotient ring. For every class j in H and every real X ≥ 1 let Aⱼ(X) count the nonzero integral ideals in that class with absolute norm at most X. The fixed-field consequence used in Lean is

$$
\left| A_j(X) - \frac{\alpha\,\varphi(\mathfrak q)}{|H|}\frac{X}{N\mathfrak q}\right|
\le C\left(\frac X{N\mathfrak q}\right)^{1-1/n} + D .
$$

The source gives explicit coefficients. Here C and D may depend on K and q, are nonnegative, and are chosen before j and X. No uniformity in the modulus is used. [RayClassEstimate](../Manin/NumberFieldIdeals.lean) uses the cardinality of the actual quotient unit group. Its ideal indices, norm and windows are [constructed in Lean](../Manin/NormWindows.lean). The estimate is an ordinary argument to the result. Its application needs the correct narrow ray class map and the identification of α. The source review covered the statement and coefficient normalization. It did not verify the proof of the external theorem in Lean.

## Matching the deleted Euler factors

For field K = Fⱼ take the finite support of q to be exactly the primes over finite places of S. Give each such prime a positive exponent, increased as needed for the conductor. Then α φ(q)/Nq equals the desired residue after deleting the Euler factors at S. Indeed φ(q)/Nq is the product of 1 − 1/N𝔭 over the distinct prime divisors 𝔭. See [GRS §2.3](https://ramare-olivier.github.io/Maths/CountingIdeals-jnt.pdf#page=4). All primes above a deleted place occur in this normalization, including higher residue degrees. The manuscript assigns the archimedean local factors value one. [IdealTotient](../Manin/IdealTotient.lean) proves this product identity using the prime-power reduction and the Chinese remainder theorem. [DeletedPrimes](../Manin/DeletedPrimes.lean) uses it to obtain the translated limit for any finite set of prime ideals with exactly the specified divisors. [The modulus construction](../Manin/PrimeModulus.lean) identifies the support of the product of the extended exceptional ideals. [The grouping proof](../Manin/ExceptionalPrimes.lean) uses disjointness of the relative prime sets to recover the deleted local factors, with the complex and real normalizations. [The more general indexing](../Manin/ArithmeticRows.lean) allows larger conductor exponents with unchanged support.

For the finite character interpretation, [Milne, *Class Field Theory*, v4.03, Chapter V, Proposition 4.6](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=182) identifies the idèle quotient for the modulus with the ray class group. The local subgroup uses units away from the modulus, principal units to the prescribed exponents at its finite support, and positive components at real places of the modulus. The application must show the character kills this subgroup, factors with the convention sending a uniformizer to its ideal prime and stays nontrivial when appropriate. Lean proves [orthogonality and cancellation on the specified finite group](../Manin/RayClassCount.lean).

## Degree one and general characters

Over ℚ the [progression count](../Manin/Progression.lean) proves an error of at most one for every positive modulus. [The series limit](../Manin/RationalIdeals.lean) then holds for every character of the unit group modulo q on positive integers prime to q. It includes q = 1 and proves the deleted Euler product by the totient identity. [Degree-one fields](../Manin/DegreeOneIdeals.lean) now use the norm-preserving bijection with those positive integers. The quotient ring equivalence identifies the unit proportion, giving the ordinary count with residue parameter one. Identifying the character with the manuscript's idèle character is a separate step.

[Larger moduli](../Manin/LargerModulus.lean) allow arbitrary conductor powers over the omitted places while preserving both the indexing condition and the deleted residue. The finite conductor is supplied by [continuity and finite order](../Manin/NarrowConductor.lean).

For general unitary characters [the analytic source notes](HeckeSources.md) give the precise simple-pole Tauberian input and the global zeta integral comparison used in Lemma 8.1. The Lean deduction now obtains the three real means from these data.
