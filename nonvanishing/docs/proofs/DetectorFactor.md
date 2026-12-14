# Rectangular sums of the detector

This finite step in (14.2) of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, separates the two prime variables. For each finite set $S$, write $s_k=\sum_{p\in S} w(p)t_p^k$, where $w(p)=\alpha_D(p)\alpha_E(p)$ and $t_p=\log p/\log X$. Use $t_k$ for the corresponding moments on a second set $T$.

* `Joint.rectSum_eq` expands the square $(t_p+t_r-1)^2$ and gives $s_2t_0+s_0t_2+s_0t_0+2s_1t_1-2s_1t_0-2s_0t_1$.
* `Joint.rectLeft_eq` factors the sum weighted by $t_p^2$ as $s_2t_0$.

The finite sums include all ordered pairs in $S\times T$, even for overlapping or empty sets. In particular the full square includes its diagonal. Restriction to the strict triangle requires a separate diagonal subtraction. No prime distribution hypothesis enters the identities.
