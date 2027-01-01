# What a recorded prefix determines in Proposition 30.2

Issue 24 · [arXiv:2612.37749v1, pp. 114–117](https://arxiv.org/pdf/2612.37749v1#page=114)
· [bootstrap 18c39a3bfda15ebbec5defd7cdd2fe55aa624295](https://github.com/rtakloo/formalization/tree/18c39a3bfda15ebbec5defd7cdd2fe55aa624295/manin/Manin).
Use the raw product and occurrence labels of [issue 20](IpadEntropyAuxiliaryAudit.md).
The new entropy file since that pin is EntropyStageSlice.lean. The two
trace and swap modules are unchanged. This finite comparison is self-contained
given the insertion properties on p. 115. The reference to [78] on p. 114
credits an idea. No external theorem is used for reconstruction.

## The map required on the slice

Fix background data, test prime $q$, stage $b$, $L=b_{\max}$ and
$r_b=a<T$. Write $X=x_b$, $R=(r_c)_{c>b}$ and $\sigma_a$ for the exchange
of the actual later tail with current list $a+1$. The needed lemma on this
slice is
$$
 (P_{a+1},R)(s)=(P_{a+1},R)(s')
 \ \Longrightarrow\ F_b^+(\sigma_a s)=F_b^+(\sigma_a s').
$$
Here $F_b^+=(F_L,x_{b+1},\ldots,x_L)$ (p. 116). The implication concerns
the **exchanged** record. It neither recovers $X$ nor asserts that the
unexchanged fine record stays fixed.

$P_{a+1}$ contains $F_{b-1}$, the state and archimedean cell in $K_b$,
and the first $a+1$ lists with entries and base reductions. Thus one
recovers $F_b$ by keeping the first $a$ and adjoining the fixed integer.
The extra list supplies each actual future block and its nested auxiliary
lists after exchange. Keep the block data (including primes and cosets),
position, stage, copy identity and reduction of $H_b$ at **each**
occurrence. A set of distinct moduli loses this information. $P_T$ is
needed when $a=T-1$. At $b=L$ there are no future entries or residues.

## Replay and limits of the abstraction

For stage $c>b$ let $\rho_w$ denote reduction at the modulus belonging
to occurrence $w$. Just before inserting the direct block $w=W_c$, read
$$
 \rho_w(H_b)\rho_w(h_{b+1})\cdots\rho_w(h_{c-1}).
$$
Apply (30.1) with the current state, fixed background and deterministic
minimum-frame tie break. A collision within the block or with excluded
support gives $h_c=1$ and unchanged state. Keep its mark and identity
test residue. Otherwise the prescribed depth kernel fixes the inserted
cosets. The same inputs give the same rational increment and new state.
Emit $K_c$ and $x_c=h_c\bmod\mathfrak p_{v(q)}^e$. Multiply on the
**right** by the new increment at all still-needed moduli.

The first $r_c$ lists at $c$ contribute passive records. Their entries
refer to stages strictly after $c$ and read the product **through** $h_c$.
Never insert these entries. For example, a copy of $W_{b+2}$ in a list
at $b+1$ records $\rho(H_b)\rho(h_{b+1})$ even if its modulus equals
that of the next direct block. Retain both roles. Repeated moduli require
consistent reductions on realized inputs, no coprimality or statistical
independence. Disjoint stage ranges and integrality at future and test
places justify the live products. Drop a consumed modulus before trying
to reduce a possibly nonintegral increment there.

EntropyRecordDeterminacy.lean 19–48 implements base times accumulator
and accumulator times increment. Lines 53–96 use multiplicativity and
list induction, allowing repeats. The output is final state, accumulated
increment in the model group and the chosen emissions. Lines 100–117
specialize to a homogeneous list with initial accumulator one. The raw
dependent tail of issue 20 needs conversion. One implementation uses
stage-tagged direct blocks, projects the direct path for the trace and
replays passive reductions from the emitted increments. Use a product of
local residue groups with total projections, filling spent coordinates
with identity and proving agreement only on live ones. A global reduction
homomorphism on all rational matrices is unnecessary. Include the rational
increment, state, cell and test residue in the emission or prove they can
be read from it.

The rational final frame $Y_0H_L$ additionally needs $Y_0H_b$ and the
ordered rational increments. To recover its test reduction one needs the
starting reduction and the ordered product of later residues. The mark's
cell is insufficient. Proposition 30.2 only asks for the later increment
residues and final record. The fixed-data bound (30.3) counts marks and
recorded reductions as $W_b$ varies. Counting each occurrence using the
matrix bound on p. 115 and (30.2) gives $\kappa_b\exp(N^2T\Delta_b)$
even with repeats. This bound does not license adding the whole starting
frame to the record.
Section 32 p. 123 confirms this distinction. On records attained on the
restricted event it chooses one possible archimedean frame with relative
error $O(R^{-3})$ in that section’s scale. The test uses
$(\mathrm{red}_q(Y_0)x_1\cdots x_L)^{-1}c_q$ with all residues supplied separately.

## Minimal application lemmas still needed

1. **Transport and invariance (pp. 115–117).** Transport the recursive
   sample to the product of issue 20. Identify the swap in
   EntropyAuxiliarySample.lean 33–112. It preserves weight, stage and
   earlier prefix. Prove that $X,K_b,F_{b-1}$ and the recorded first $a$
   lists are unaffected, using their dependence on earlier data. Reindex
   both the fine cell mass and its joint mass with $X$. The extra list
   itself need not be invariant.
2. **Live reductions and replay (30.1).** Prove the invariant above by
   induction for direct and passive slots, including the collision branch,
   deterministic emissions, and equality of the actual and recorded traces
   on reachable data. Deduce the displayed implication by appending the
   selected prefixes and emissions in order.
3. **Attained fibers (pp. 116–117).** On positive support in the slice,
   take the finite image of $(P_{a+1},R)$. Choose one representative per
   attained label. Replay makes its swapped fine record independent of
   that choice, defining the projection for entropy_refinement_mono
   (EntropyRefinement.lean 227). Thus the fine excess after relabeling is
   at most the excess for $(P_{a+1},R)$. No consistent decoding on
   impossible residue tuples is required.
4. **Mass factorization and averaging (p. 117).** Both records reveal
   $r_b$. Split their excesses into averages of normalized slice excesses.
   EntropyStageSlice.lean 19ff applies to stage-independent real indicators
   of $P_j$ and $(P_j,X)$ for fixed $j=a,a+1$, giving the raw factor
   $1/T$. Its original-tail specialization at line 75 cannot discard
   observed copies. Separately factor the retained weight to show that on
   the slice $R$ is independent of the **pair** $(P_{a+1},X)$. For each
   value of $R$ its probability multiplies both masses. It cancels in
   the relative frequency and sums to one in excess. Null cells contribute
   zero. This independence is needed when removing the later integers,
   after using them to decode. It does not concern successive increments.

Consequently the required averaging premise is
$$
 E_u(F_b^+)-E_u(F_b)\le T^{-1}\sum_{a<T}
 (E_u(P_{a+1})-E_u(P_a)).
$$
This feeds the shifted telescope and grid comparison for (30.4) discussed
in issue 20. No manuscript correction found. An optional clarification on
p. 117 would name the exchanged record and passive reads explicitly.
Independent reviews covered replay and slice comparison separately. Source
inspection only, without Lean execution or verification of the arithmetic
insertion model.
