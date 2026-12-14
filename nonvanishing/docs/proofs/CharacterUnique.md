# Uniqueness at a prescribed conductor and parity

R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §9, ordering the two distinct twists by conductor. Lean theorem `QuadraticTwists.Arithmetic.classification` proves `MixedTrace.Classification` for all pairs of `Arithmetic.Twist`. The proof derives the required uniqueness from the unit groups, without a parametrization by fundamental discriminants.

For p dividing q, let H be the kernel of reduction of units modulo q to units modulo q/p.

- `CharacterUnique.odd_cyclic` embeds H into the units modulo p when p² does not divide q. This uses coprimality of p and q/p, and Mathlib's cyclicity theorem for the finite group of units of an integral domain. The conductor bound in `Scaled.no_odd_square` supplies the hypothesis at every odd p.
- `CharacterUnique.two_cyclic` shows that every nonidentity element of H at 2 must be 1 + q/2. The argument also covers a trivial kernel.
- `CharacterUnique.generator_value` proves that a primitive character of order dividing two must take the value −1 on any generator. The value +1 would give a factorization through the smaller level by `DirichletCharacter.factorsThrough_iff_ker_unitsMap`, contradicting minimality of the conductor. Thus `CharacterUnique.kernel_agreement` puts every such H in the equalizer subgroup of the two characters.
- Equal parity puts −1 in that subgroup. The generation theorem `Scaled.unit_generation` now proves equality on every unit. Both characters vanish on nonunits. The proof includes q = 1.

This supplies the argument to `MixedTrace.unequal` even for twists specified abstractly by Dirichlet characters. Lean's `#print axioms` for `Arithmetic.classification` lists only `propext`, `Classical.choice` and `Quot.sound`.
