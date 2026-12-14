# Harmonic bounds for products in the projection argument

The projected moment argument in Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §§12–14, requires control of the absolute harmonic averages when approximating the weights. The predicate `Joint.BoundedRow` bounds these averages eventually along a given sequence of weights.

* `square_bounded` takes an eventual bound one above the limit of the second moments.
* `product_bounded` uses $|UV|\le U^2+V^2$ pointwise, then sums with positive harmonic weights. No independence is required.
* `first_bounded` pairs the given row with the constant one. Its harmonic second moment tends to one by Petersson orthogonality at indices $(1,1)$.
* `v_bounded` specializes the continuous single-twist moments to the constant test at the projection length. This supplies the square bound for the mollified central value $V$ at a fixed finite set of primes and along any admissible subpower conductor sequence.

These results provide the absolute bounds for approximation. The actual projected moment limits are separate assertions.
