# From dyadic cells to the mixing integral in §35

[Issue #17](https://github.com/rtakloo/formalization/issues/17) · Static audit of [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1), Proposition 35.1, printed pp. 130–131, and [arithmetic cc01a4201f5d80b65fdf83fa12271c93c24b4e8f](https://github.com/rtakloo/formalization/tree/cc01a4201f5d80b65fdf83fa12271c93c24b4e8f/manin/Manin). No Lean build or independent proof.

**Finding.** A89 and A91 control the cost of replacing a translated height test and reciprocal weights by constants on cells. A92 converts a supplied bound on the centered frame average of each relevant cell to a bound on a finite weighted sum. Its premise contains the dynamical cancellation for those cells. It does not assume the global adelic integral (35.1), and the three modules do not establish that integral's decay. I found no necessary manuscript correction. The main application issues are the probability law inside the cells, the uniformity of cancellation and the order of limits.

At [bootstrap f60f4497a30e4a8fbb1958ad7e92c9ddba03d1f2](https://github.com/rtakloo/formalization/tree/f60f4497a30e4a8fbb1958ad7e92c9ddba03d1f2/manin), the Mesh and Cover files match the arithmetic pin. Frames is absent. Dependencies.tsv 4064–4071 records the former estimates, while line 3607 leaves **frame-mixing-application** open. At the arithmetic pin, line 1856 records the conditional frame reduction. I followed the provisional names in ArithmeticProgress.md. This comparison focuses on the step left open in GeometryApplicabilityAudit.md, without extending it to the later counting criterion.

## The measure to be discretized

In case (G), v1 p. 130 assumes smooth metrics and (21.2). Fix a compactly supported continuous Φ on [G] of finite right level K, a continuous spatial test φ on the compactification adeles and a compactly supported continuous height test ψ. The center divided by log B ranges in a fixed compact subset of the interior of the admissible cone. The target is the integral of $\phi(g)\psi(u(g)-t)(\Phi-\operatorname{Av}_K\Phi)(g)$ against ν. The fiber mean uses the probability $dy=dg/\tau(G)$ of §20, p. 94. Each quotient class has mass $1/|Q|$. Thus $\operatorname{Av}_K\Phi(c)=\sum_{\chi\in\widehat Q}\chi(c)\int_{[G]}\Phi\overline\chi\,dy$ is already the normalized fiber mean. No further division by the group order is needed.

First approximate φ uniformly by finite sums of products using (3.1), p. 21. Put the finite support of the tests, bad and level primes and all primes below a cutoff in the exceptional set. Truncate there and at infinity by (3.6), pp. 26–27. Resolve the finite compact truncations into finitely many right cosets at a suitable level. Shrinking K preserves the mean of the old invariant test by the character observation on p. 130. For each fixed truncation the shift $u_*$ is bounded. The external spatial test and the exceptional-place integration still have to be restored after estimating the inner sum.

At good rational p, §20 (20.1), p. 94, gives the integral stratum mass $k_p=1+O(p^{-2})$ with zero shift and a labelled transverse type of mass $p^{-1}(1+O(p^{-1/2}))$ with shift $\log(p)e_j$. The discarded mass is $O(p^{-2})$. Replace each retained contact mass by $k_p/p$, **keeping its original normalized conditional law**. There are boundedly many labelled degree-one choices at p. Thus the total variation error per prime is $O(p^{-3/2})$. For finite sets of changes, insert the omitted integral strata with zero shift to bound the complementary box uniformly by (3.1). Products of their masses have a common positive lower bound since the errors in $k_p$ are summable. Expand over nonempty changed sets and pass to exhaustion as on p. 130. The error is bounded by a constant times

$$
\prod_{p\notin S_{\mathbb Q}}(1+c p^{-3/2})-1
\ll \sum_{p\notin S_{\mathbb Q}}p^{-3/2}.
$$

This argument must be realized for the actual restricted product. A91 only controls the already replaced sum.

For fixed truncated coordinates and one narrow ray-class tuple, put $n_i={\rm N}(J_i)$, $C=\prod_{p\notin S_{\mathbb Q}} k_p$ and $w_J=C/\prod_i n_i$. The shifted test argument is $u_*-t+(\log n_i)_i$. Squarefreeness leaves one degree-one choice at each occupied prime, with labels retained even for repeated fields. The ratio of the new contact mass to the integral mass is exactly $1/p$, which explains the common C and the absence of another sieve density. Match the fields, final conductor support, narrow classes and real places to §19 (19.1)–(19.2), p. 91, and §20, p. 96. The finite estimates allow arbitrary nonnegative C and do not identify this product.

## What the three modules actually give

### A91 · UnitaryActualMixCover.lean 19–161

Take a sup-norm support bound R for ψ and a bound U for $u_*$. Choose an integer $N>(R+U)/\log 2+1$. For offsets $d_i\in[-N,N]\cap\mathbb Z$ set

$$
D_i=2^{\lfloor t_i/\log 2\rfloor+d_i}.
$$

Parent membership means the prescribed classes, squarefree product and $D_i\le n_i<2D_i$. The floor identity and disjointness put an exact power of two in the parent beginning there. Lines 80–128 cover every supported tuple and give $|\log D_i-t_i|\le(N+1)\log 2$ for **every** offset. Application still needs the support bounds and reindexing of the original sum with zero contributions outside the cover.

Lines 133–161 use UnitaryTupleBound.lean 37–45 to bound the unfiltered parent cardinality by $A\prod_i D_i$. Each retained weight is at most $C/\prod_i D_i$. Hence the entire enlarged mass is bounded by $M=(2N+1)^n AC$ for n labels, uniformly in t, classes and subdivision. No lower population asymptotic or division by a possibly empty cell occurs.

**Arithmetic source.** NarrowCounts.lean 41–48 asks for a fixed-field narrow-ray estimate in degrees at least two. I checked [Gun, Ramaré and Sivaraman, arXiv:2208.06602v2](https://arxiv.org/pdf/2208.06602v2#page=2), Theorem 1 and the narrow convention, p. 2. For fixed integral modulus q, field degree r and cutoff $x\ge1$, the main term is $\alpha_K\varphi(q)x/(|H_q(K)|{\rm N}q)$ with error $O_{K,q}((x/{\rm N}q)^{1-1/r}+1)$. This gives the required linear bound with the residue and class identifications. Below norm one there are no ideals. V1 uses progressions in degree one. The theorem is an input through NarrowGRS, with no moving-modulus claim. I did not check the typeset 2023 [37] or independently recertify the earlier geometric and dynamical results used here as v1 inputs.

### A89 · UnitaryActualMixMesh.lean 29–39, 85–103, 158–165

UnitaryMarkMesh.lean 14–30 supplies the unique half-open partition convention and existence for positive δ. Use one finite partition of $[1,2)$ at every scale. Each interval $[a_i,b_i)$ has positive length at most δ. A shared endpoint belongs to the interval on its right, and 2 belongs to the next dyadic parent. This implements v1's partition without discarding boundary atoms.

Within a cell put $L_i=D_i a_i$, $R_\delta=(1+\delta)^n$. Then $1\le n_i/L_i\le1+\delta$, the log displacement in sup norm is at most δ, and the frozen weight $w'_J=C/\prod_i L_i$ equals $w_J\prod_i(n_i/L_i)$, between $w_J$ and $R_\delta w_J$ even when C vanishes. Retain the exact centered tuple value g(J). With $|\psi|\le P$, $|g|\le G$ and modulus of continuity ω at δ, the freezing error on a parent is at most

$$
((R_\delta-1)P+\omega)G\sum_{J\ {\rm in\ parent}} w_J .
$$

This is a relative weight estimate and an absolute test estimate. The decay lemma concerns this coefficient with fixed bounds and both δ and ω tending to zero. Compact support and continuity supply the modulus in the intended application.

### A92 · UnitaryActualMixFrames.lean 50–77, 103–137

For every offset and every cell T whose **frozen** value $\psi(u_*-t+\log L)$ is nonzero, the exact input is

$$
\left|\sum_{J\in T}g(J)\right|\le\epsilon\,\#T.
$$

The sum uses the whole cell, without reciprocal weights or a further restriction to the original test support. Empty cells are harmless. If only the original value is nonzero the freezing error covers it. If only the frozen value is nonzero the premise still applies. Lines 103–115 identify the finite fibers of the assignment with the specified cells. Factoring out the frozen weights and test gives the bound for the original sum over the enlarged parents

$$
\left[((R_\delta-1)P+\omega)G+R_\delta P\epsilon\right]M .
$$

There is no factor counting mesh cells. The displayed theorem fixes a mesh before existentially choosing A. Its proof at line 78 obtains A directly from the mesh-independent A91 mass lemma. For a formal limit, expose that common choice before varying meshes, or retain the estimate against the actual mass at lines 87–88 and apply A91 separately. An arbitrary family of existential witnesses need not stay bounded.

## Supplying cancellation without assuming (35.1)

1. **Admissibility.** Use Definition 21.1, p. 96, with scales D and the fixed interval shapes $[a_i,b_i)$, not the frozen endpoints L with the same shapes. The compact interior condition gives positive minima for every coordinate and each distinct nonzero form in (18.4), p. 86, and finite coordinate maxima. There are finitely many coefficient vectors since the minor lengths are bounded integers. The uniform offset bound changes these quantities after division by log B by $O_N(1/\log B)$. Thus one smaller positive ζ works for the lower and upper scale bounds and all slope margins for all sufficiently large B, even on the enlarged parents. No margin follows from the arithmetic mass estimate by itself.
2. **Same law on both sides.** Map each tuple to the product of its normalized contact-coset probabilities in Definition 21.1. The type need not be a union of cosets and the coset weights need not be equal. Only the outer tuple average within a cell is uniform. With exceptional cosets fixed, (20.5) fixes the quotient class c for the ray tuple. Distinguish this class from the Lean narrow class parameter and from the finite chart state s. By (20.2)–(20.3), p. 95, evaluate the frame test at $(z,s)$ as $\Phi(G(F)(z^{-1}g_\infty,c_s))$. Right translation transports the normalized fiber measure $m_c$ to that on $c[g_\infty]$. Subtract the mean on this translated fiber. Take g(J) to be the resulting conditional expectation, bounded by twice the sup norm of Φ. Extend by zero where unused if a global tuple bound is required.
3. **Uniformity.** From (21.2) for each fixed data set, Theorem 33.1 (p. 126) gives (33.1). Proposition 34.1 (pp. 129–130) then gives convergence for each bounded continuous frame test uniformly in admissible scales. For a fixed mesh and truncation there are finitely many interval shapes, ray tuples and exceptional cosets. On the compact archimedean truncation, right translation of a continuous compactly supported function is continuous in sup norm. A finite η-net therefore suffices. Approximation costs at most η in each probability average and η in the mean. Take the maximum of the finitely many thresholds and then make η arbitrarily small. This supplies the A92 premise with ε tending to zero for fixed mesh. The finite theorem itself has no B-limit quantifier.
4. **Order of limits.** Restore the finite sums and integrate over the truncated exceptional data with their bounded test factors and finite mass. First take the limsup as B tends to infinity at fixed cutoffs and fixed mesh. The frame term disappears. Next refine the mesh and use the common mass bound and uniform continuity to remove the freezing error. Finally remove the compact and prime cutoffs and the product approximation using the uniform errors above. N, A and the frame thresholds may depend on the fixed truncation. Neither a simultaneous moving mesh nor uniformity of A in the growing exceptional set follows from A92.

**Circularity check.** A92 assumes the central cellwise cancellation, essentially the specialization of Proposition 34.1 needed after conditioning. It is stronger in localization than a single global weighted cancellation, which can arise by cancellation between cells. It is not an equivalent restatement of (35.1). Supplying g by an arbitrary bounded function or inferring the premise from the desired vanishing integral would miss the frame argument. A89 and A91 assume no such cancellation. The common contact law, frame identification, margins, net, integration and cutoff passage remain application work. The subsequent bump comparison on p. 131 is separate.

Two independent reviewers checked the mesh and cover estimates and the frame and measure comparison in parallel. Request bootstrap integration of this audit only. Keep the global application open.
