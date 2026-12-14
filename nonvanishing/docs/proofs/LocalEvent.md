# Local event bounds in Corollary 1.5

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §11.

`Transfer.local_result` combines a continuous limit for the full populations with a relative comparison on each nonnegative continuous test. The same statement applies to either weighting. For an event sum $u_k$ and full sum $v_k$ with limit $m$, `lower_add_limit` turns the lower bound zero for $u_k-\rho v_k$ into the lower bound $\rho m$ for $u_k$. Given $p<\rho m$, choose $p<q<\rho m$. Eventually the difference exceeds $p-q$ and the main term exceeds $q$, so $u_k>p$.

The one-coordinate measure is an atomless probability measure positive on nonempty open sets. The density relative to its product is continuous and strictly positive. Each order-connected interval has finite boundary in the relative topology, so the product box is a continuity set. The mass conclusions include degenerate intervals. The fraction bound requires nonempty interiors in every coordinate, which guarantees positive limiting mass. The proof uses `box_measurable`, `box_frontier`, `box_positive` and `continuity_set`.
