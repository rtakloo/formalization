# Attained fibers and arithmetic replay in §30

[Issue 31](https://github.com/rtakloo/formalization/issues/31) · [v1 pp. 114–117](https://arxiv.org/pdf/2612.37749v1#page=114) · [bootstrap 8247eca663041761570d7f9622bed5786162594b](https://github.com/rtakloo/formalization/tree/8247eca663041761570d7f9622bed5786162594b/manin/Manin).

**Verdict.** The exchanged fine record is constant on each attained enlarged fiber under the insertion conventions below. The proof uses the entire decorated list, including reductions for passive entries. Equality of the observed current test residues is unnecessary. Two separate readers challenged the fiber argument, including passive deadlines, collisions and the abstraction boundary. This is a mathematical argument conditional on the local and frame data of v1. No Lean build or external flattening result is used.

## Statement and sample equivalence

Fix the background, intervals, representatives, tie order, partition, test prime $q$, depth $e$, last stage $L$, $T\ge1$, stage $b$ and slice $r_b=a<T$. Work before restrictions (pp. 108, 114–116). Let $W_d$ be the finite space of raw slot tuples at $d$, including primes, places, labels and cosets with their original product law. Remove zero-weight choices identically in every copy if positive cells are needed. This removes only null atoms, preserves each total and leaves positive collisions untouched.

Write $A_L=1$ and $A_i=\prod_{c>i}(W_c\times A_c^T)$. One list has leaves
$$
 I_i=\coprod_{c>i}(\{\mathrm{direct}\}\sqcup([T]\times I_c)).
$$
A direct leaf has target $c$, a nested leaf inherits its inner target. List numbers in $[T]$ start at one. To flatten, read the direct tuple at each $c$ and prepend $(c,j)$ to every path of its $j$th list. Conversely split paths by the first destination, take the direct value and recursively pack each remaining subfamily. Induction down from $L$ makes both composites identities, even for repeated outcomes. Each leaf weight occurs exactly once on both sides. In particular there are $(1+T)^{d-i-1}$ leaves targeting $d>i$ by choosing the intermediate stages and their list numbers.

The full sample $\prod_i(W_i\times A_i^T\times\mathrm{Fin}(T))$ thus repacks as earlier raw coordinates (through $W_b$, including all lists and integers strictly before $b$), $r_b$, $T+1$ copies of $A_b$, and $R=(r_c)_{c>b}$. Pack actual later blocks and their lists into copy zero, leaving all later integers outside. Unpacking is the inverse above. Integers have independent weights $1/T$. Exchange copies zero and $a+1$ by $\sigma_a$, a weight-preserving involution. Recompute decorations from raw data. Earlier lists use their own copies. Thus $x_b$, $K_b$ and the first $a$ lists with their decorations are unchanged.

For $P_j$ of p. 117 put $C=(P_{a+1},R)$ and $D=F_b^+\circ\sigma_a$, where $F_b^+=(F_L,x_{b+1},\ldots,x_L)$ (p. 116). For any two samples on this slice,
$$
 C(s)=C(t)\quad\Longrightarrow\quad D(s)=D(t).
$$
Equivalently there is a map from the image of $C$ to fine values. Choose any witness in each attained fiber and use its $D$ value. The implication proves well-definedness. No arithmetic completion of fictitious records is required.

## Arithmetic inputs and exact reductions

Use (20.3) p. 95 and (30.1) p. 115. Write $H_i=h_1\cdots h_i$ with $H_0=1$. The frame is $Y_0H_i$. Only $H_i$ is recorded. Fix the excluded support of p. 108, including the background and denominator data. Different stages have disjoint prime ranges away from the test and state-representative places. Require the good integral embedding and the contact depth $e>2a_\iota$ of p. 90. Section 29 p. 112 fixes the test group $G_e(q)$ at the chosen split place. Its convolution estimates play no role here.

For a raw block $w$ use $\rho_w$ on elements integral at its slots, with values in the image of the product of local integral groups at the exact recorded modulus $n(w)$. Use the specified degree-one places and matrix embedding. At a repeated prime use the full recorded exponent (thus $em$ if the slot product counts $m$ copies). Projection to depth $e$ suffices for ordinary insertion. Repeated depth-$e$ readings cannot in general recover depth $2e$. Keep distinct paths even if projections agree. No Chinese remainder assertion for repeated factors is needed.

For a collision within $w$ or with fixed excluded support the rule keeps the state and sets $h_c=1$. Otherwise $Y_0$ is integral at the new slots and previous increments are integral there. Equal $\rho_w(H_{c-1})$ gives equal reductions of the frames there. The ratio of the two frames is in the normal depth kernel. Conjugating a kernel element by the contact costs at most $2a_\iota$ digits (p. 90), so the two inverse frames give the same translated local coset. Elsewhere only the common previous state enters. Thus (20.3) gives the same state and the same candidate set of rational frames. A fixed minimum rule with fixed tie order gives **the same rational increment**. This requires a choice depending only on those cosets, without any dependence on the unseen prefix. At later slots and the test place the unchanged local datum and trivial state representatives give $h_c\in K_v$ by (20.3). This also holds for the identity branch. Induction justifies the previous-integrality assertion, even if $Y_0$ itself is nonintegral at a skipped background prime.

## Indexed proof

Compare the exchanged runs. Their new actual tail is the common extra raw list $A_b$ read from $C$. The prefix $F_b$ is recovered by truncating to $a$ and restoring the fixed integer. In particular $K_b$ supplies the state. Give each path $o$ a last read time $\ell(o)$:

* Direct $W_d$ has $\ell=d-1$.
* Every path inside the outer list $(c,j)$ has $\ell=c$, regardless of nesting depth. Its target is strictly greater than $c$.

After stage $i\ge b$ maintain equality of the two $F_i$, of all emitted $x_{b+1},\ldots,x_i$, and of the following values for every path with $i\le\ell(o)$, writing $w_o$ for its common raw tuple:
$$
 B_o(i)=\rho_{w_o}(H_b)\prod_{k=b+1}^{i}\rho_{w_o}(h_k)
       =\rho_{w_o}(H_i).
$$
The product is in increasing order on the right. All factors exist since $i$ precedes the target. At $b$ this is precisely the extra decoration. For $c=i+1$ read the direct $c$ coordinate at $i$. The arithmetic argument gives equal $h_c$, states, marks (including the fixed archimedean cell) and test residues, including the identity residue on collision. Discard expired coordinates **before** updating. Multiply each survivor by $\rho_{w_o}(h_c)$ on the right. For $j\le r_c$ read all paths below $(c,j)$ from the updated values. These give the exact decorations through $H_c$ for the first $r_c$ lists. They are passive, so they cause no insertion. Appending these lists, $r_c$ and $K_c$ proves equality of $F_c$. Equality of $R$ synchronizes every such selection. This proves the invariant and hence the implication at $L$. The empty tail and $a=T-1$ use the same proof, with $P_T$ allowed.

## Interface and checks

At the pin, EntropyRecordDeterminacy.lean lines 19–117 implements trace reconstruction with a total group. Use a finite product indexed by all possible stage-tagged blocks with their local image groups. Project for each direct read. For an increment at $c$ put its actual reductions at targets $>c$ and identity at targets $\le c$. Use arbitrary defaults on unattained insertion inputs. The invariant proves that padding is never queried as a real reduction. Emit the rational increment or its future projections, the mark and test residue. Read passive lists separately using these emissions. The homogeneous copy theorem needs the path repacking and stage tags.

A minimal application lemma takes two slice members, equality of $P_{a+1}$ and equality of $R$, and returns equality of the exchanged $F_b^+$, using the local transition implication and live projection update above. Package it as a function on the range of $C$. EntropyAttainedFiber.lean was absent at the checked bootstrap tip. No signature is assumed for it.

EntropyStageIndependence.lean factors observables of earlier data and tail zero against a separate later variable. For the enlarged prefix retain all needed copies explicitly. For fixed $P_{a+1}$ and $x_b$ the joint slice mass with $R=z$ equals the corresponding slice mass times $T^{-(L-b)}$ by summing raw product coordinates, since neither observable reads $R$. This gives the same relative frequencies on positive fibers. The exchange, refinement comparison, averaging of excess increments, grid sum and stage union must still be assembled for (30.4). This report does not establish Proposition 30.2.

**Finite regression test.** Take $L=3,b=1,T=2,a=0$. Use constant marks and states, base $(0,u)$ in $C_2^2$, $u$ a bit, and $h_2=(0,1)$. Stage 2 reads the first projection. A stage-3 tuple bit $w$ selects the first projection for zero and second for one. Emit its updated reading as $x_3$, with $x_2$ fixed. Each tail consists of two passive bits then the direct bit. Enumerate all bits uniformly. This Python test ran locally. The reduced fine tuple suppresses constant fields.

~~~python
from itertools import product
D=list(product(range(2),repeat=3))
def run(drop):
 out={};bad=0
 for u,X,Y,Z,r,s in product(range(2),D,D,D,range(2),range(2)):
  obs=lambda w:u*w
  key=(Y,tuple(obs(w) for i,w in enumerate(Y) if not(drop and i==0)),r,s)
  fine=(r,s,((Y[0],obs(Y[0])^Y[0]),)[:r],obs(Y[2])^Y[2])
  bad+=out.setdefault(key,fine)!=fine
 return len(out),bad
print(run(False),run(True))
~~~

Here $X,Y,Z$ are original, exchanged-in and unused tails. Output was **(60, 0) (56, 128)** over 4096 samples per run, counting attained keys and disagreements with the first witness. For $Y=(1,0,0)$ and $r=1$, changing $u$ leaves the shortened key unchanged but changes the passive reading. This refutes a weakened interface only. The arithmetic proof above uses all decorations.
