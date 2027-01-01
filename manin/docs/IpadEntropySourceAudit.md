# §30 · From finite refinement to the residue sample

[Issue 9](https://github.com/rtakloo/formalization/issues/9) · [arXiv:2612.37749v1][paper], 22 December 2026 · [bootstrap][pin] 3fefff353bc69da535ed75040c9cb54f610d23f7.

**Verdict.** The statement of Lemma 30.1 matches the finite positive-weight result in [EntropyRefinement][ref], with explicit constant four. [EntropyAuxiliarySample][aux] supplies the permutation needed in Proposition 30.2. The permutation alone gives no comparison between the two observed records. The remaining argument below identifies the missing Lean steps, including the hypothesis called **haverage** in [EntropyTelescoping][tel]. No change to (30.4) is indicated.

This is a reading of the source declarations and proof passages at the pin. A separate reviewer compared v1 with all three modules and agreed on the refinement, permutation, shifted endpoint and missing averaging argument. No Lean build, elaboration or independent verification of compiled proofs was performed.

## Which probability space?

* V1 p. 91 defines normalized finite averages with **nonnegative** weights. Section 20, p. 94, pushes a mass-one measure to right cosets. Cosets need not be equiprobable. Section 28, p. 108, allows zero prime weights and multiplies slot weights. A slot is a prime together with a coset weighted conditionally on that prime. Independence is between the indicated product coordinates, not between a prime and its coset.
* Fix the background, intervals, rules, scales and one test prime $Q\le q<2Q$. Sections 30, pp. 114–115, and 28 use the original product of block weights. At fixed scales the sample is finite. Keep collisions with their original weights, using the fallback in (30.1). Do not condition on regularity, later cutoffs or the good set on p. 117. The increments and residues generally depend on the past.
* The partition paragraph on p. 116 explicitly requires strictly positive weights summing to one. Delete zero-mass outcomes in each raw coordinate, using identical supports in its copies. Product support is the product of supports. No renormalization is needed. All positive-mass fiber numerators and denominators are unchanged. Null fibers disappear and the weights of the events are unchanged. This support transport is an application step. It is different from discarding a positive-mass bad event.

For a record $R$ and $X:\Omega\to A$ with $m=|A|$, put

$$
p_i(x)=\frac{\operatorname{wt}(R=i,X=x)}{\operatorname{wt}(R=i)},\qquad
E_u(R)=\sum_i\operatorname{wt}(R=i)\sum_{x\in A}(p_i(x)-u)_+ .
$$

Only attained labels matter. This is threshold excess, not Shannon entropy. In Lean, **entropyRelative** and **entropyExcess** (lines 115–122) use real division returning zero at unused labels and sum the cell statistic over its weighted members. This convention does not weaken the strict positivity hypothesis **hw**. The finite record and value types can use finite images and decidable equality. For an abstract refinement, encode the coarse cell as a function of the fine cell, using attained labels to avoid extension questions.

## Lemma 30.1, p. 116

**entropy_fiber_pos**, **entropy_relative_mem** and **entropy_sample** (128–169) give positivity on observed fibers, frequencies in $[0,1]$ and the finite conditioning identity. **entropy_excess_bounds** (171) gives $0\le1-E_u\le\min(1,mu)$ for $u\ge0$. **entropyGain** (21) subtracts a supporting slope at the coarse frequency. Its linear correction averages to zero on coarse cells. **entropy_refinement_gain** and **entropy_refinement_mono** (205, 227) identify the difference and its sign.

For $t>0$, $h=\min(t,1)/4$, $u_k=e^{-kh}$, **entropy_grid_block**, **entropy_step_loss** and **entropy_grid_gain** (39, 70, 78) implement the log interval and gain estimate. **entropy_refinement_summable** (234) controls convergence. **entropy_refinement** (253–299) takes fine record $F$ and coarse $\pi\circ F$, with total mass one, and bounds $t$ times the weight of the strict event $p_{\rm fine}(X(\omega))>e^t p_{\rm coarse}(X(\omega))$ by four times the summed excess differences. The sum over possible values in the proof is converted back to the observed value by **entropy_sample**. There is no union over possible values.

## Records and the copy in (30.1)–(30.3)

For a fixed block $b$, $X=x_b$ is the reduction of $h_b$ at the test modulus, with alphabet $G_e(q)$. Starting at the empty record, $F_b$ appends to $F_{b-1}$ the mark $K_b$ (state and archimedean cell), the integer $r_b\in\{0,\ldots,T-1\}$ and the first $r_b$ lists with their entries and reductions of $H_b$. The fine record is $F_b^+=(F_{b_{\max}},x_{b+1},\ldots,x_{b_{\max}})$. Truncation gives the coarse record $F_b$. Their fibers determine the two **laws** $\mu_b,\mu_b^+$. Evaluating both at the actual $x_b$ also needs that value. In general the event is determined by $(F_b^+,x_b)$, and the union in (30.4) by the final record with all residues. The final record alone need not reveal them. In contrast the heavy set $\Omega_b$ on p. 117 is a function of the coarse law at fixed $q$.

For example, consider abstract constant records and two bits with masses $3/8$ at each equal pair and $1/8$ at each unequal pair. At $e^t=5/4$ the first bit's coarse frequency is $1/2$ and the frequency given the second is $3/4$ on equality and $1/4$ otherwise. The second bit has no gain. The union event is exactly equality, invisible to the constant final record. This illustrates the record distinction without claiming an arithmetic realization.

One raw list at $b$ has one independent entry for each later block and $T$ separate copies of each later stage's list, recursively. The multiplicities are $(1+T)^{b'-b-1}$ for $b'>b$. These are disjoint indices even when values coincide. Equations (30.2) and (30.3) bound modulus size and record count **after fixing the specified inputs**. Neither supplies independence. The last list is empty with mass one.

At this fixed $b$, flatten the original later blocks **and all their raw auxiliary lists** into tail 0. Enumerate these slots by a dependent finite family $B_i$. Each current list has exactly this shape. Pack the original blocks through $b$, earlier auxiliary inputs and earlier integers into the retained coordinates. Also retain the later integers separately as an independent tuple $R_{>b}$, which can be packed into **Earlier** provided its product factor is exhibited. Neither later integers nor computed reductions are freshly sampled inside the copies.

[EntropyAuxiliarySample][aux] lines 12–27 give **EntropyTail**, **EntropyAuxiliarySample** and finiteness under finite coordinate assumptions. Lines 81–86 define **entropyAuxiliaryWeight** as retained weight times all $T+1$ tail products divided by $T$. For $a:\mathrm{Fin}\ T$, **entropyAuxiliarySwap** (33) exchanges tail 0 with index **Fin.succ a**, the paper's list $a+1$. The results with prefix `entropy_auxiliary_swap_` for **earlier**, **stage**, **original**, **copy**, **weight** and **prefix** (57–114) preserve retained data, the stage integer, product weight and copies indexed $j<a$, and identify the two exchanged coordinates. This is a fixed-$a$ involution for arbitrary real weight functions. It does not change the integer to $a+1$.

Still supply the reindexing from the recursive sample, $T\ge1$, positive support, normalization and the stage marginal. Each normalized coordinate sums to one, so summing unused copies costs one and summing the $T$ choices of mass $1/T$ restores the original law. The structure alone allows $T=0$ with no stage values. It has no probability normalization theorem at this pin.

## How to obtain the averaging premise, p. 117

Write $P_a=(F_{b-1},K_b,\text{first }a\text{ lists with reductions})$ for $0\le a\le T$. The endpoint $P_T$ exists even though $r_b$ never equals $T$. All excesses below use the same $X=x_b$.

1. **Split on the stage integer.** Both records contain $r_b$. For each, its excess equals the sum of its conditional excesses on $r_b=a$, weighted by $1/T$, because every cell is in one slice. On that slice $F_b$ is $P_a$ up to a fixed label. The joint law of $(X,P_a)$ is unaffected by the slice since neither reads $r_b$. Thus the coarse contribution on the normalized slice is $E_u(P_a)$.
2. **Relabel on that slice.** Exchange the real later tail with current copy $a+1$. This preserves the slice, $X$, $K_b$, the earlier record and the observed prefix. Reindex both the cell masses and the joint cell/value masses. This preserves excess for the fine record composed with the swap. It does **not** assert that the original fine record is pointwise unchanged.
3. **Reconstruct the swapped fine record.** Given $P_{a+1}$ and $R_{>b}$ on the slice, the extra list supplies all later raw inputs and $H_b$ reduced at each needed modulus. Its state is in $K_b$. For the next block use (30.1) to obtain its increment and new state, hence its mark and test residue. For each still-needed modulus update the stored reduction by right multiplication by the determined increment. Iterate in increasing block order, using the later integers to select recorded prefixes and including their updated reductions. This uses the stated integrality at later slots, deterministic choices and collision rule. No recovery of $H_b$ as a rational matrix from its mark is required. The swapped $F_b^+$ is therefore a function of $(P_{a+1},R_{>b})$ on the slice. This is the direction required for monotonicity.
4. **Remove the later integers.** The raw product makes $R_{>b}$ independent of the **pair** $(X,P_{a+1})$ even given $r_b=a$. For each attained label the same factor $\Pr(R_{>b}=r)$ multiplies numerator and denominator. Summing over $r$ restores the excess. Also $(X,P_{a+1})$ is independent of $r_b$. Thus the conditional fine excess is at most $E_u(P_{a+1})$. No independence of future residues from $X$ is used.
5. **Average and shift.** Subtract and average to obtain

$$
A_u=E_u(F_b^+)-E_u(F_b)
\le \frac1T\sum_{a=0}^{T-1}\big(E_u(P_{a+1})-E_u(P_a)\big).
$$

This is the substantive **haverage** input. In **entropy_excess_telescope** and **entropy_excess_increment** (lines 15–31), use $E(a)=E_u(P_a)-E_u(P_0)$, extended constantly beyond $T$ if needed. Then $E(0)=0$ and $E(T)\le1-E_u(P_0)\le\min(1,mu)$. The endpoint bound is false for raw excess, for example $m=1,u=1/4$ gives $3/4$. The numerical result is $A_u\le\min(1,mu)/T$. The manuscript bounds the **increase**, correctly.

## Final steps to (30.4)

Apply Lemma 30.1 with fine $F_b^+$ and coarse $F_b$. For $m\ge1$ split at $K=\lceil\log(m)/h\rceil$. The first $K$ terms of the envelope cost at most $K$, the tail at most $1/(1-e^{-h})\le1+1/h$. Hence the sum is $O(\log(2m)/h)$. The geometric majorant used for convergence in **entropy_refinement_summable** alone would only give linear dependence on $m$. Combining the factors $1/t$ and $1/T$, substitute $h$, then use the union bound over $b$ and $|G_e(q)|\asymp q^{e\dim G}$ from §29 p. 112 to get the stated $O_{G,e,b_{\max}}(\log(2Q)/(Tt\min(t,1)))$. No independence between blocks' bad events is needed. The argument is uniform for insertion rules with the stated record dependence.

**Bootstrap recommendation.** Keep [Next.md line 41][next]'s distinction between Lemma 30.1 and the pending application. Qualify “finite probability weights” as strictly positive on the chosen support. The unassembled sample transport, slice and record comparisons, shifted endpoint instantiation, logarithmic grid estimate and union bound belong to the formalization. No substantive manuscript correction found. An optional clarification on p. 116 would explicitly discard zero-weight atoms before forming the partitions. This audit does not verify the arithmetic construction of the insertion rules or the downstream convolution theorem.

[paper]: https://arxiv.org/pdf/2612.37749v1#page=114
[pin]: https://github.com/rtakloo/formalization/tree/3fefff353bc69da535ed75040c9cb54f610d23f7/manin
[ref]: https://github.com/rtakloo/formalization/blob/3fefff353bc69da535ed75040c9cb54f610d23f7/manin/Manin/EntropyRefinement.lean#L110-L299
[aux]: https://github.com/rtakloo/formalization/blob/3fefff353bc69da535ed75040c9cb54f610d23f7/manin/Manin/EntropyAuxiliarySample.lean#L12-L114
[tel]: https://github.com/rtakloo/formalization/blob/3fefff353bc69da535ed75040c9cb54f610d23f7/manin/Manin/EntropyTelescoping.lean#L15-L31
[next]: https://github.com/rtakloo/formalization/blob/3fefff353bc69da535ed75040c9cb54f610d23f7/manin/docs/Next.md#L41
