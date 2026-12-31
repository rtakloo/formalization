# Boundary poles in Corollary 6.4 and Lemma 6.3

[The application at the identity](../Manin/PoleComponent.lean) works over any field K. Take an integral locally Noetherian scheme X universally closed over K with all stalks integrally closed. Let V be a nonempty open and e a K-point in V. A nonzero regular section s on V with zero evaluation at e has a pole on an irreducible component of the complement.

The output includes a point x whose closure in the complement is an irreducible component. Its stalk is a one-dimensional discrete valuation ring. There is a positive integer m such that for every uniformizer t the product s tᵐ in the function field is a unit of the stalk. Inside any open containing x there is an affine neighborhood W of x and sections a and b on W such that a generates the maximal ideal at x, b is invertible on W, and s aᵐ = b in the function field.

## Proof

1. [ProperConstants](../Manin/ProperConstants.lean) identifies the global functions with K using the rational point. [IdentitySection](../Manin/IdentitySection.lean) rules out extension of s. The evaluation of a nonzero scalar cannot vanish.
2. [ChartExtension](../Manin/ChartExtension.lean) glues representatives of the rational function on nonempty affine opens. Injectivity at the generic point makes these sections compatible. Thus some affine coordinate ring omits the function.
3. [AffinePole](../Manin/AffinePole.lean) enlarges its denominator ideal to a maximal proper denominator ideal. This ideal is prime. Multiplication by the corresponding fraction preserves any prime strictly below it. A nonzero such prime would make that fraction integral by the determinant argument, contrary to normality. The prime has height one.
4. [ChartPole](../Manin/ChartPole.lean) derives normality on the chart from the stalks. It transfers the height to the dimension of the local ring and excludes every point of V. [PoleOrder](../Manin/PoleOrder.lean) factors the inverse in the discrete valuation ring. [UniformPole](../Manin/UniformPole.lean) shows that one exponent works for every parameter.
5. [BoundaryGeneric](../Manin/BoundaryGeneric.lean) excludes any strict generalization within the boundary. [BoundaryComponent](../Manin/BoundaryComponent.lean) uses sobriety of the closed complement to prove maximal irreducibility. [PoleNeighborhood](../Manin/PoleNeighborhood.lean) represents the parameter, the unit and its inverse on one affine neighborhood.

## What still needs realization

For the geometric boundary in v1 apply the result after base change to an algebraic closure. Verify the properties of this compactification and realize a nonzero additive homomorphism as a nonzero regular section whose value at the identity vanishes. A component over the original field may split after base change.

The equation at the generic point does not yet supply smooth local coordinates at every relevant reduction point. Descend the component and equation to a finite field extension, spread out on finitely many charts and prove the exceptional point estimate. The [residue models](NilResidues.md) also need the local measure and conductor identities.
