# The error in one mixed Euler factor

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §12, the factorization of the two-variable Dirichlet series. The module gives a direct shift estimate for the discrepancy of the two local expressions.

Write $U,V$ for division of the first or second argument by $p$, $q=1/p$, $r=1/(p-1)$, $c=(1-e)r$, $d=er+cr$. Then
$$
N=(1-qU)(1-qV)(1-eqUV),\quad D=(1-eqU)(1-eqV),\quad F=1+c(U+V)+dUV .
$$
For $p\ge2$, $|e|\le1$, the inequalities $r\le2q$, $r\le1$ imply $|c|\le4q$ and $|d|\le6q$. The identities $c-(1-e)q=cq$ and $d-eq=eqr+cr$ bound these differences by $4q^2$ and $10q^2$. The residual terms in $FN-D$ come from the terms of order at least two in $N-D$ and the product $(F-1)(N-1)$.

Every required shift has the form $(X/(ap^i),X/(bp^j))$ with $0\le i,j\le3$. For a function controlled by $A(1+\log a+\log b)$ for all $a,b\ge1$, the absolute values on this grid are at most $B=6A(1+\log p)(1+\log a+\log b)$. At the shifts in $F-1$, the difference $(N-1)f$ is at most $7qB$ in absolute value. Summing the terms of $FN-D$ costs at most $(8+10+5+56+42)q^2 B$. Thus `patch_bound` gives the convenient constant $1000$ in place of $726$.

At an excluded prime the ratio $\lambda=(1-q)^2/(1-eq)$ satisfies $|\lambda|\le2$. The crude bounds $8B$ for $Nf$ and $4B$ for $Df$ give `exclude_bound` with cost $16B$, rounded up to $1000A(1+\log p)(1+\log a+\log b)$. The identities `patch_constant` and `exclude_constant` show that $FN-D$ and $N-\lambda D$ both annihilate constant functions. These estimates are local. Passing through a sequence of primes additionally requires the recurrence and bounds on the accumulated losses.
