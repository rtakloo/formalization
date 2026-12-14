# Corollary 1.3

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, 13 December 2026, TeX lines 183–189. The [endpoint](../../QuadraticTwists/CorollaryPlus.lean) obtains the lower bound 1/10^16 for both spaces in the eventual lower-bound formulation of liminf.

[PlusAction](../../QuadraticTwists/PlusAction.lean) uses Fourier expansions in a complex submodule. Simultaneous eigenvectors satisfy every odd-prime equation. [PlusNormalize](../../QuadraticTwists/PlusNormalize.lean) shows that each such line has exactly one vector whose first nonzero coefficient equals one. The index of a discriminant is its absolute value, represented by the primitive conductor.

The following are relative inputs from the manuscript's proof. They remain fields of System.Data. No half-integral weight theory is constructed here.

- Kohnen's Hecke correspondence as described by Kohnen and Zagier, pp. 176–177, identifies the normalized cusp lines with the integral basis. The cusp coordinates distinguish elements with constant coefficient zero and diagonalize the action at 3 there. Coordinates on the cusp kernel may be extended to linear functionals on the ambient space.
- Kohnen–Zagier, Theorem 1, equation (3), gives both squared coefficient identities with positive factors for the same correspondence.
- Su, arXiv 1403.7662v2, pp. 2–3 and Corollary 11.3, supplies the interpretation of the constant term kernel and the Hecke formula at index zero. Only this action and the identification of the cusp kernel are needed here. These source locators follow the manuscript.

At the odd prime 3 the quotient scalar is 1 plus the square of the Hecke normalization. Lean proves it exceeds twice that normalization. Deligne's bound thus rules out this scalar on the cusp space. Two normalized eigenvectors outside the kernel have identical constant terms and their difference must vanish. Sending the possible extra line to none and the cusp lines to their basis indices proves finiteness and the denominator bound without assuming an Eisenstein eigenline exists.

[PlusCounts](../../QuadraticTwists/PlusCounts.lean) uses reality of each central value and both positive-factor formulas to identify the successful cusp count exactly. The uniform part of Theorem 1.1 gives the lower bound. The dimension estimate makes the possible additional line negligible. See [input and axiom inspection](../../verification/plus-space.log).
