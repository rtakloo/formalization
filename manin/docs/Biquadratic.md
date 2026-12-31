# Example 9.3 and the two biquadratic fields

[The example](https://arxiv.org/pdf/2612.37749v1#page=50) compares two norm-one tori over the rationals. Their global splitting fields have the same Galois group. The difference comes from the images of the local Galois groups.

## Global fields and signs

[The radical basis](../Manin/BiquadBasis.lean) writes every element of a quadratic field as a linear expression in the square root. If its square lies in the base field, at least one coefficient vanishes in characteristic zero. [The tower argument](../Manin/BiquadDegree.lean) then gives degree four for independent square classes and degree at most two for dependent ones. Both extensions are Galois.

[The global degrees](../Manin/BiquadFields.lean) follow from independence of distinct prime square classes. [The two signs](../Manin/BiquadSigns.lean) determine each automorphism because the two roots generate. Since the group has order four, its image is the full group of pairs of signs. The signs are written additively in ℤ/2 × ℤ/2.

## Local fields

In a Galois overfield containing both roots, [restriction to the radical field](../Manin/BiquadImage.lean) is continuous and surjective. The sign map is locally constant and its image has order the radical degree. This computes the local images without a choice of isomorphism between abstract groups of the same order.

| Roots | Place | Calculation | Image |
|---|---|---|---|
| √2 and √3 | 3 | Two is a nonsquare unit. Three and six have valuation one. | Full |
| √13 and √17 | 2 | Hensel's norm criterion at one lifts a square root of seventeen. | Proper |
| √13 and √17 | 13 or 17 | Two squared is seventeen modulo thirteen. Eight squared is thirteen modulo seventeen. | Proper |
| √13 and √17 | Other odd primes | Either a radicand or the product is a square unit. | Proper |
| √13 and √17 | Real | Both radicands are squares. | Trivial |

[The square tests](../Manin/BiquadSquare.lean), [the special primes](../Manin/BiquadLocal.lean) and [the resulting images](../Manin/BiquadPlaces.lean) supply these calculations.

## Cohomological comparison

[The normalized cocycle identities](../Manin/BiquadCocycle.lean) and [the cross term](../Manin/BiquadClasses.lean) describe two-cocycles on the sign group with trivial coefficients admitting halves. Their commutator on the two generators detects the class. Every value killed by two occurs.

To obtain the table in the paper, relate the character lattice to the geometric boundary and Picard groups, compare continuous global and local cohomology with these explicit classes, and specialize the evaluation map and duality from Lemma 8.2. The local image computations alone do not identify a Brauer group or a Tate–Shafarevich group.
