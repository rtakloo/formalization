# Proposition 27.1 and the A81–A85 application gap

[Issue #14](https://github.com/rtakloo/formalization/issues/14) · [Manuscript v1](https://arxiv.org/pdf/2612.37749v1) · [Bootstrap source](https://github.com/rtakloo/formalization/tree/14a8e7a7e2c4cd6e4f3b175773f8fecbe19ac1ce/manin/Manin) at 14a8e7a7e2c4cd6e4f3b175773f8fecbe19ac1ce. Static comparison only. No Lean build or proof.

**Verdict.** The missing operation between the estimates is to fix the residual **contact cosets**, apply the two insertion bounds there, then average over those cosets. A residual ideal tuple alone does not determine the residual lattice. The arithmetic estimates are useful conditional reductions. None supplies a power saving for the actual cusp event by itself. I find no required correction to (27.2) or its exponent quantifier. The proposed clarifications below concern application and documentation.

I used [GeometryApplicabilityAudit.md](https://github.com/rtakloo/formalization/blob/14a8e7a7e2c4cd6e4f3b175773f8fecbe19ac1ce/manin/docs/GeometryApplicabilityAudit.md#L87) for the earlier inventory. The following maps the later declarations to [register lines 4036–4059](https://github.com/rtakloo/formalization/blob/14a8e7a7e2c4cd6e4f3b175773f8fecbe19ac1ce/manin/Dependencies.tsv#L4036). “Checked” describes the register at this pin. **cusp-initial** and **cusp-general** remain open.

## Which probability is being estimated?

V1 (20.1), p. 94, distinguishes the mass of a retained transverse type, $p^{-1}(1+O(p^{-1/2}))$, from the **probability** obtained by normalizing on that type and pushing to right cosets. The omitted configurations there cost $O(p^{-2})$ in the original local measure. A further fixed chart shrinking costs $O(1/p)$ relative to the retained type. These three numbers play different roles. The type need not be a union of cosets and the cosets need not be equiprobable.

Definition 21.1 and the following construction (p. 96) give equal mass to squarefree labelled ideal tuples in the prescribed narrow classes and intervals, then product probabilities over their contacts. Squarefreeness selects one labelled degree-one place for each rational prime. Fix final conductor data, exceptional cosets and level. The character identity (20.5) fixes the quotient fiber. Conditioning further on residual contacts below is an operation **inside** this fixed fiber. The target in Proposition 27.1 (pp. 106–107) is uniform in admissible scales for fixed margins and data, for every fixed positive gap threshold ε, with some positive saving allowed to depend on it.

### A81 · UnitaryActualCuspWeights.lean · rows 4036–4046

Lines 18–45 and 61–129 use fixed common prime support, interval data, narrow counts and residue positivity in higher degree. They give the arithmetic membership and normalization of (19.1)–(19.2), p. 91, and prime, logarithmic, strip and division estimates under their respective hypotheses. The support lemma treats a common integral modulus extended to the fields. Use the final enlargement on p. 96. This modulus is independent of the plane-dependent exceptional integer below. The prescription asymptotic (162–219) needs diverging divided scales and, for relative convergence, a vanishing reciprocal prime sum. A large deletion can exhaust one scale. Do not use that asymptotic for arbitrary deletions.

Instead use the enlarged bound and **unitary_actual_cusp_deletion** (222–251). For a reconstructed original tuple in the box, deletion leaves a squarefree residual tuple e off the deleted support, with norms at most $2X_i$. If P is the deleted prime product and N the original population, the conclusion includes

$$
N^{-1}\le C/\prod_i X_i
\le C\,2^{|J|}P^{-1}\prod_i {\rm N}(e_i)^{-1}.
$$

The lower scale margin suffices here. This counts tuples. It neither detects a gap nor assigns the conditional probability of any deletion.

## Geometry needed to construct witnesses

Fix a factor and rank $0<r<d$. Put $n_F=[F:\mathbb Q]$ and $g_r=n_F\log(\mu_{r+1}/\mu_r)$. The scale inequalities alone omit the slope margin. Step 1 of Theorem 18.1 and admissibility for (18.4) give (27.1), including $\ell_W\ge\zeta\log B$ for the minimum plane. The covolume comparison (25.1), §22 and (27.3) yields (27.4),

$$
\sum_p(\sigma_{j(p)}(W)-\sigma_p(W))\log p
\ge h(W)+\ell_W+\frac{r(d-r)}d g_r-O(1).
$$

For $g_r\ge\epsilon\log B$ the positive losses therefore suffice for deletion for large B, since height is bounded below and each loss is at most $m_{\max}\log p$. Use $m_{\max}=\max(1,\max_j m_j)$ and $2\delta m_{\max}<\min(\zeta/2,\epsilon/n_F)$. If a deficient prime reaches $B^\delta$, delete one such prime. Otherwise accumulate smaller deficient primes until first crossing, giving $B^\delta\le P<B^{2\delta}$. A singleton in the overlap of the numerical product ranges is assigned by the rule, not by a test of the upper bound alone. Bound the singleton by $p\le 2X_j$ from actual reconstruction before dropping the box. No A81–A85 declaration constructs this cover from the minors.

### A84 · UnitaryActualCuspSmall.lean · rows 4057–4058

Fix residual ideals e **and** residual contact choices ω. For the accumulated branch, $P^{m_{\max}}M'\subseteq M\subseteq M'$ gives

$$
\mu_r(M')\le\mu_r(M)<P^{-m_{\max}}\mu_{r+1}(M)\le\mu_{r+1}(M').
$$

The strict inequality uses the gap threshold divided by $n_F$. Thus the r independent short vectors for M span the same plane as for $M'=M'(e,\omega)$. If there is no possible witness, use zero cost. Otherwise the polynomial residual index bound from the residual norm windows bounds the Plücker height by $O(\log B)$ by wedging short vectors.

Apply Lemma 23.2 (p. 100) with height parameter B **to this fixed plane**. In (22.1)–(22.2), p. 98, and (23.2)–(23.3), p. 99, a generic minimizing minor has a nonzero leading coefficient. Clear denominators and retain a nonzero coordinate in a fixed function basis. Away from its exceptional divisors the coefficient stays nonzero as a function. Its vanishing stratum and the deleted chart have relative cost $O(1/p)$, with the normal parameter of order one and a saturated local basis. The local formulation of Lemma 23.2 even allows primes dividing the background index. Multiply the exceptional integers over the finite labels. One $1\le E\le B^D$ works for **all** small insertions at this rank and residual configuration. D and the local constants must be uniform. E may vary with ω. Choosing E separately for each insertion would invalidate the Euler bound.

The event requires simultaneous deficiencies for this fixed plane. Bound by the product of local costs using the product law of the reinserted contacts, allowing constant cost at $p\mid E$ and $C/p$ elsewhere. Lines 211–220, 252–260 **assume** this inequality and the product window. They count the labelled choices and bound the sum with $1/P$ by $B^{-\delta/2}\exp(A\sqrt{\log B})$, eventually $\le B^{-\delta/4}$. The gain comes from splitting off half the reciprocal product, bounding the exceptional sum of inverse square roots using $O(\log B)$ distinct divisors, and summing $p^{-3/2}$ off E. The upper product cutoff serves the plane argument even though the numerical saving only needs the lower cutoff.

### A85 · UnitaryActualCuspLarge.lean · row 4059

Here the plane may move with the inserted contact. For each label take the §22 chart, with smooth geometrically integral affine base and determinant $s^{m_j}$ times a unit at zero. Its normalized law is the product in the normal digit and smooth coordinates. Use Theorem 23.1 (23.4), p. 100, on the **joint gap and deficiency** event in the updated lattice, with $M_0=M'$. For $x=2^n$ in the enlarged range $B^\delta\le 2x$, $x\le2B^{1/\zeta}$, an index $\le B^A$ is eventually $\le x^{2A/\delta}$ and $\gamma_{\rm gap}=\epsilon\zeta/2$ suffices. The theorem allows probability laws dominated by a fixed multiple of smooth measure. Apply it on the normalized chart and charge its complement separately. The full labelled block (50–53) excludes residual norm divisors, possibly more than the index divisors. Restriction is safe by nonnegativity. Zero-extend irrelevant entries, including empty witness families.

Lines 185–199 require singleton scale bounds and, throughout every relevant full block, contact at most chart plus $D/p$, and for each label

$$
(\log x/x)\sum_{u\ {\rm of\ that\ label}}\operatorname{chart}(u)\le Cx^{-\epsilon_*}.
$$

This last premise carries essentially the needed specialization of (23.4). It does not follow from a pointwise estimate for a fixed W. The proof sums the reciprocal-weighted chart and complement contributions (104–116) and a geometric dyadic tail (70–73), obtaining $B^{-\delta\min(\epsilon_*,1)/2}$ eventually. Take a common positive exponent over the finitely many systems. The proof of Theorem 23.1 itself uses (V₀) through Lemma 26.2 and can be ineffective. No numerical rate is certified here.

## A83 · UnitaryActualCuspPartial.lean · rows 4055–4056

**How to supply the missing average.** Work rank by rank and factor by factor. Use the original tuple J's bad-event probability as weight, without the population divisor. Cover the event by the finite set of feasible deletions, allowing different choices for different cosets. Each witness (e,t) reconstructs J by multiplying e by the labelled prescription t. Multiple realizations of the same witness should be combined as an event, rather than counted as different elements of a finite set. The witness events need not be disjoint.

For fixed e let $\lambda_e$ be the product law of its residual contacts. This law is common to the eligible insertions because supports are disjoint and the local laws are fixed. For each ω bound the inserted-event probability by $c_\omega(t)$, using zero outside the applicable branch. Split the original local type into chart and complement **before** pushing forward to cosets. A chart need not be a union of cosets. Its mass is at most one, so its normalized probability bounds the unnormalized chart contribution. For A84 absorb the complementary cost at each prime before multiplying, taking $C\ge 1$. For A85 use the additive complement. Supply A83 with $\operatorname{contact}(e,t)=\int c_\omega(t)\,d\lambda_e$. The required order is

$$
\sum_{t\ {\rm eligible}}\frac{\operatorname{contact}(e,t)}{P(t)}
=\int\sum_{t\ {\rm eligible}}\frac{c_\omega(t)}{P(t)}\,d\lambda_e
\le B^{-\delta/4}+B^{-\delta\min(\epsilon_*,1)/2}.
$$

This is finite summation with the product probability, not a new independence assumption on the bad events. Apply A84 and A85 inside the integral. An averaged contact need not have a single exceptional integer of polynomial size. Take any $0<\eta<\min(\delta/4,\delta\min(\epsilon_*,1)/2)$ to absorb constants and the two branches. The enlarged insertion sets may be empty for residual tuples without witnesses.

Lines 68–72 bound the reciprocal residual sum by $H(1+\log B)^{|J|}$ using the upper scale bound. Lines 140–159 require coverage, reconstruction, nonnegative domination and the **entire uniform residual insertion saving** $B^{-\eta}$. They then reindex injectively, apply A81 and absorb logarithms to obtain $O(B^{-\eta/2})$. The uniform premise is stronger than an average bound for a given decomposition and contains the central insertion subproblem. It is not equivalent to the global tail. Supplying it by assuming the desired cusp estimate would leave the application unjustified. The conditioning construction above is a proposed bridge, absent from the five files.

Finally sum over ranks. Lemma 22.1 (22.3), pp. 98–99, gives $-\log\lambda_i\le(d-1)\max_r g_r/n_F+O(1)$ as used on p. 107. For a positive depth threshold take a strictly smaller corresponding gap threshold to absorb the additive constant, then sum over the finitely many factors. This gives the power tail and hence (21.2). Theorem 21.3, p. 97, needs only the latter. Sections 28–29 start a separate argument. The line-dependent pole exception (28.1), p. 108, and interpolation in Corollary 28.3, p. 111, concern later blocks. Proposition 29.1, p. 112, assumes (29.1) for probability measures modulo a fixed prime power and gives convolution control. None supplies the residual lattice or an insertion bound for §27.

## A82 · UnitaryActualVolume.lean · rows 4047–4054

This is a separate application of Lemma 3.3 (pp. 24–26). Lean's active J corresponds to the paper's $I'$. Lines 131–182 require finite local measures, positive reference masses with summable errors, nonnegative measurable good shifts vanishing on reference sets, and the full untwisted local estimate **he₀**. This gives the character-independent translated box bound, even with no active labels. For the twisted limit supply measurable unit phases trivial on the reference sets, bounded exceptional tests, and **ht** on the same measures and shifts. RowContacts.lean 24–28 bounds the local variation error from the zero atom and degree-one first contacts by $O(q_v^{-1-\epsilon})$. Neither local law follows merely from an ideal count.

**hc** (UnitaryActualNarrow.lean 29–46) already contains ordinary and twisted means, interval bounds, every one-dimensional compact-test translated limit and a valid arithmetic row. This includes the ideal-measure conclusion of Step 1, (3.4), rather than the full restricted-product limit. A unit-norm homomorphism by itself does not give a continuous Hecke character trivial on principal ideles and the positive diagonal, unramified off S. Check those properties, reciprocity, uniformizer convention, local phases and the measure identification separately.

Lines 183–214 assemble the limit. An inactive label contributes a point mass at zero with zero translated mean. An inactive label or a nontrivial character forces zero limit. With all labels active and trivial, restore full residues and divide local integrals by the product of label zeta factors once, including exceptional finite places. The conductor wrapper (221 onward) records positive exponents and removes each omitted prime factor once regardless of multiplicity. Its twisted conclusion still takes the local law for that presentation as an implication premise. This result supplies neither the geometric coset model nor (23.4).

## Edition checks and limits

- [Gun, Ramaré and Sivaraman, arXiv:2208.06602v2](https://arxiv.org/pdf/2208.06602v2#page=2), Theorem 1 and narrow convention, p. 2. For fixed field of degree n at least two and fixed integral modulus q the main term is $\alpha_K\varphi(q)x/(|H_q(K)|{\rm N}q)$ with error bounded by a constant times $(x/{\rm N}q)^{1-1/n}$ plus a constant for $x\ge1$. This matches NarrowCounts.lean 41–48 after identifying the residue and classes. V1 p. 91 uses progressions in degree one. No uniformity in a moving modulus is needed here.
- [Ghorpade–Lachaud, arXiv:0808.2169v1](https://arxiv.org/pdf/0808.2169v1), Theorem 11.1 p. 35 and Proposition 12.1 p. 38. A geometrically integral projective closure of dimension m with controlled presentation has main order $p^m$. A deleted projective set of dimension at most $m-1$ and bounded degree has $O(p^{m-1})$ points. Verify these hypotheses after spreading and shrinking, including uniform degree of the moving nonzero coefficient locus. In dimension zero a nonzero coefficient on the geometric point leaves no zero locus after exclusions. The estimates alone do not produce the exceptional integer.
- I checked these arXiv editions and manuscript v1, not the typeset [37] or original [32], [48] and [19] editions. I used the manuscript's lattice comparison and Theorem 23.1 as stated, without recertifying their proofs, the height inequality or its external dependencies. Three separate readings covered the overall comparison, the translated-volume assumptions and the deletion geometry. No register change requested. Integrate as an audit document only.
