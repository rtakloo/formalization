# Joint size from separate missed first moments

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §15, the fixed positive cutoff and the size comparison following the projection estimate.

The finite lemma `Row.cutoff_comparison` uses arbitrary events $S,T$. At a point where $\min(|v|,|w|)\ge a>0$ but $S\cap T$ fails, at least one missed absolute value is at least $a$. Nonnegative weights therefore give
$$
a\,\Pr(\min(|v|,|w|)\ge a)
\le a\,\Pr(S\cap T)+\mathbb E[|v|\mathbf1_{S^c}]+\mathbb E[|w|\mathbf1_{T^c}].
$$

The theorem `PairData.joint_size` fixes the positive cutoff from `PairData.positive_threshold`. For every $p<10^{-16}$ the two error terms eventually sum to less than $a(10^{-16}-p)$. The joint event then has probability greater than $p$, proving the lower limit. The argument uses the separate missed first moments as inputs, so each application must establish their decay under its own probability law.
