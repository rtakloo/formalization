# Section 30 auxiliary law and averaging (issue 20)

[arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1#page=114),
pp. 114–118, compared with [bootstrap f60f4497a30e4a8fbb1958ad7e92c9ddba03d1f2](https://github.com/rtakloo/formalization/tree/f60f4497a30e4a8fbb1958ad7e92c9ddba03d1f2/manin/Manin).
The published normalization settles two finite sums. The identification of
the paper's sample and the averaging inequality remain separate obligations.
No change to (30.4) indicated. A useful clarification on p. 116 is to
discard zero-weight atoms before taking relative weights, keeping the full
unrestricted law on its support. The finite entropy comparison is
self-contained. Page 114 credits [78, §3] for the idea only. No external
entropy theorem or edition of [78] is used here.

## A concrete indexing check

Fix scales, background, test prime $q$, $L=b_{\max}$ and integer $T\ge1$.
Write $W_c$ for the finite **choice space** at block $c$. At each position
$1\le k\le n(n^2+1)$ and label $j$ take the dependent pair of an eligible
prime in its dyadic interval and a right coset for the specified place.
Multiply the normalized nonnegative prime weight by the conditional coset
weight of p. 94. Summing cosets first gives the prime law. Multiplying over
slots gives block law $w_c$ of mass one (§28 p. 108). Keep collisions with
their original weights, using the identity increment and unchanged state
in (30.1). Conditioning on regularity here could destroy the argument.

One raw list at $b$ has space
$$
 A_b=\prod_{c>b}(W_c\times A_c^T),\qquad A_L=\{()\}.
$$
There are no stage integers inside this recursion. The global space is
$\prod_{c=1}^L(W_c\times A_c^T\times\mathrm{Fin}(T))$.
Each occurrence carries its own block law, even when two outcomes coincide.
Each integer independently costs $1/T$. Reductions and marks are computed,
never resampled.

For an occurrence of $W_c$ in $A_b$, choose an increasing path from $b$
to $c$. At each intermediate stage visited choose one of its $T$ lists.
End at the direct block entry. Conversely read the first destination and
either stop at its block or follow the indicated nested list recursively.
This gives the inverse indexing and explains p. 115,
$$
 n_{b,c}=1+T\sum_{b<a<c}n_{a,c}=(1+T)^{c-b-1}.
$$
Globally $W_c$ occurs $1+T\sum_{a<c}n_{a,c}=(1+T)^{c-1}$ times.
Thus (30.2) bounds the log product in **one** list by
$\Delta_b=\sum_{c>b}n_{b,c}U_c$. At fixed preceding data, integer and
list entries, each recorded modulus $m$ contributes at most $m^{N^2}$
matrix values. With the mark this gives (30.3),
$\kappa_b\exp(N^2 T\Delta_b)$, an upper bound even for repeated moduli.
It is not a bound on all unrestricted records.

## Matching EntropyAuxiliaryNormalization.lean

Enumerate the tagged occurrences of one list by Fin $d$,
$d=\sum_{c>b}n_{b,c}$ (the file's n). Set $B_i=W_{c(i)}$ with the
corresponding weight. The empty product at $b=L$ is a singleton.

* Tail zero packs the actual later blocks and **all** their auxiliary
  lists. Tail Fin.succ $j$ packs current list $j+1$, $0\le j<T$.
* Earlier packs actual blocks through $b$, lists at stages below $b$ and
  all integers except $r_b$, including the later integers $R$. Keep their
  product factors explicit. The separate stage coordinate is $r_b$.
* Read off each disjoint group and flatten by the path indexing above.
  Invert by putting these groups back into their labelled slots. The same
  factors occur exactly once in each direction. Lean still needs this
  equivalence, finiteness, equality of weights, and normalization of the
  actual block and retained factors.

Lines 13–19 merely repack the abstract sample. Lines 23–47 sum one tail,
the copies and the uniform integer. With finite types, $T>0$ and each
input sum one, entropy_auxiliary_weight_sum (51–80) gives total one and
entropy_auxiliary_stage_mass (84–120) gives $1/T$ for each integer.
Even signed real weights satisfy this algebra. Probability requires
nonnegativity. EntropyStageSlice.lean was absent at the checked bootstrap tip.

Write $v(z)=\prod_i w_{c(i)}(z_i)$ and $w_E$ for the retained law.
For fixed retained data $e$, original tail $z$ and stage $a$, sum over
the $T$ further copies. The joint mass is
$$
 \frac{w_E(e)v(z)}T\left(\sum_y v(y)\right)^T
 =\frac{w_E(e)v(z)}T.
$$
Summing $a$ restores $w_E(e)v(z)$, then summing all nuisance lists and
integers restores $\prod_c w_c(y_c)$ for original outcomes $y_c\in W_c$. This proves
the projection calculation on paper. Neither normalization identity alone
identifies those fibers. The product concerns raw choices, not increments
depending on the preceding frame.

## From slices to Proposition 30.2

Fix $X=x_b$ and $0<u\le1$. For a record $F$ with cell masses $p_f$
and joint masses $p_{fx}$, use
$E_u(F)=\sum_{f,x}(p_{fx}-up_f)_+$. This equals p. 116 on positive cells
and gives zero for null cells. EntropyPositiveSupport.lean 50–103 and
147ff transport relative weights on support, excess and the weighted event
for Lemma 30.1. This does not authorize conditioning on a good event.

1. Both $F_b$ and $F_b^+=(F_L,x_{b+1},\ldots,x_L)$ reveal $r_b$.
   Split each excess into normalized slice excesses times $1/T$ by
   homogeneity of the positive part. On $r_b=a$, $F_b$ has the fibers of
   $P_a=(F_{b-1},K_b,\text{first }a\text{ lists with reductions})$.
   The law of $(X,P_a)$ is unchanged on that slice by product independence.
   $P_T$ exists although $r_b=T$ is impossible.
2. EntropyAuxiliarySample.lean 33–114 exchanges zero with Fin.succ $a$,
   preserving weight, earlier data, stage and prefix. Identify $X$ and
   $K_b$ as unaffected. Reindex both cell and joint masses of the fine
   record composed with this swap. Its values may change pointwise.
3. On the slice the swapped fine record is a **function of**
   $(P_{a+1},R)$. The new list gives the later inputs and reductions of
   $H_b$ at all needed moduli. Starting with the state in $K_b$, run
   (30.1) in order, emitting marks and test residues. Right multiply
   remaining reductions by each determined increment. Read the later
   selected auxiliary prefixes with updated reductions without inserting
   their entries. Verify deterministic tie breaking, collisions and local
   integrality at each future slot and test prime. EntropyRecordDeterminacy.lean
   53–117 treats a homogeneous list trace with monoid maps. Applying it
   requires handling stage-dependent slots, domains of reduction and
   passive entries, and constructing the full record map on attained fibers.
4. Refinement monotonicity bounds the swapped excess by that for
   $(P_{a+1},R)$. On this slice $R$ is independent of the **pair**
   $(X,P_{a+1})$. Its mass multiplies both cell and joint weights, so it
   sums out. Removing the slice for this pair is valid for the same reason.
   A uniform stage marginal alone cannot do either job.

Thus the missing application premise of EntropyTelescoping.lean 15–31 is
$$
 E_u(F_b^+)-E_u(F_b)
 \le T^{-1}\sum_{a=0}^{T-1}[E_u(P_{a+1})-E_u(P_a)].
$$
Use the shifted sequence $E_u(P_a)-E_u(P_0)$ with initial zero.
Its endpoint is at most $1-E_u(P_0)\le\min(1,mu)$ for $m=|G_e(q)|$.
Raw excess can exceed this bound. The numerical telescope gives
$\min(1,mu)/T$ for the increase.

## Limits and later restrictions

EntropyRefinement.lean 171, 227, 234, 253 and the nonnegative version
above supply bounds, monotonicity, summability and the factor 4 in
Lemma 30.1. Instantiate the coarse projection from the fine record.
For $t>0$, $h=\min(t,1)/4$, first sum the bounds at $u_k=e^{-kh}$
over finite prefixes. Up to $K=\lceil\log(m)/h\rceil$ the first $K$
terms of the envelope cost at most $K$. From $K$ onward the geometric
tail costs at most $1/(1-e^{-h})\le1+1/h$. Pass to the limit by
summability. Using $m\le q^{eN^2}$ by the good matrix encoding on
p. 115 and $q<2Q$, a union bound gives (30.4) of order
$\log(2Q)/(Tt\min(t,1))$ for fixed group, depth and block count.
This requires no limit in $T$ or independence of bad events.

On pp. 117–118 the light-residue and retained-mass cutoffs use the original
fiber laws. On the good event the truncated subweights agree at each
observed value with the coarse probabilities. Within an attained final
record the reverse chain of fiber ratios gives the joint residue probability
as the product of fine conditionals. Comparison costs $e^{Lt}$ and extending
the resulting sum uses $\Phi\ge0$ (Cor. 30.3). In §32 pp. 122, 124 the
unrestricted factorization (LC) permits averaging over last contacts.
The smooth-test choice $t=(\log(2Q)/T)^{1/3}$ tends to zero under the
additional small-ratio hypothesis and then the entropy error equals $t$
up to constants. This downstream regime does not follow from normalization.

Separate reviewers checked the recursive indexing and the record/excess
argument respectively. This source audit does not verify a Lean build,
the arithmetic realization of insertion or the later convolution estimates.
