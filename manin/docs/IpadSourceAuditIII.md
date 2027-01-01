# Source audit III · The Hecke estimate and its use in §§31–34

[Manuscript v1](https://arxiv.org/pdf/2612.37749v1), pp. 118–130, reviewed from branch tip `abcb7e3`. Numbers in brackets follow v1. This continues [the MC-11 comparison](IpadSourceAudit.md). I use its bound $\eta_w\ge q$ for the fixed root system as an input.

**Verdict.** Keep the exponent in (31.2)–(31.4). The first clause of [33, Thm. 3.22] gives the required quantitative input on the absolutely almost simple group over its own field. The proof needs two distinct square roots, one in the local rank-one estimate and one in recovering the operator norm. The stated derivative order suffices. Make the fixed level, the two slices and the passage to derivatives explicit. The applications in §§32–34 use this fixed-data uniformity correctly, conditional on their other inputs. There is no uniformity here as the finite level varies.

**Review process.** I checked the source statements, formulas and v1 applications below. A second reviewer with a fresh context independently read v1 pp. 118–121 against [33] and [64], including the exponents, compact types and rank-one issue. Two further readers checked the local and class calculations and the downstream uses separately. The reviewers used the same source files. The second reader also checked the quadratic-form example below. This report compares proofs and dependencies. It does not certify the underlying automorphic theorems or a Lean build.

## Editions actually consulted

| Label | Text inspected and pinpoint |
|---|---|
| [33] | Gorodnik–Maucourant–Oh, [Ann. Sci. Éc. Norm. Supér. (4) 41 (2008), 385–437, published PDF](https://www.numdam.org/item/ASENS_2008_4_41_3_385_0.pdf), DOI 10.24033/asens.2071. Printed pp. 391–392, 394–396, 398–399, 401–404. All mixing theorem numbers below use this edition. |
| [64] | Rapinchuk, [Strong approximation for algebraic groups, MSRI Publications 61, Thm. 2.3, p. 281](https://library.slmath.org/books/Book61/files/70rapi.pdf#page=13). The volume PDF says 2013. V1 lists Cambridge 2014. I checked the MSRI text only. |
| [57] | Orr, [Algebra & Number Theory 12 (2018), 455–478](https://msp.org/ant/2018/12-2/ant-v12-n2-p09-p.pdf), §2B, Lemma 2.1 and Thm. 2.2, pp. 459–461. Also [arXiv:1609.01315v6](https://arxiv.org/pdf/1609.01315v6), 19 July 2023, §§2.B–2.D, pp. 6–8. The relevant covering theorem agrees. The correction concerning Thm. 4.1 is outside this use. |
| [33]'s [40] | Oh, [Uniform pointwise bounds, author PDF](https://bpb-us-w2.wpmucdn.com/campuspress.yale.edu/dist/5/5177/files/2025/11/mat.pdf), Thm. 1.1 and local formula p. 2, remarks p. 3, §3.8 p. 21. I did not inspect the typeset Duke edition. |

## 1. What the representation acts on

### The probability space and the projections · v1 pp. 94–97, 118–119

**Claim.** On a class $M_c$ one may take inner products upstairs and compute $P_i$ by integration in $[H_i]$. The source normalization in [33, §§2.1–2.4, pp. 391–392] is local absolute value $|\varpi_w|_w=q_w^{-1}$, finite maximal compact volume one and automorphic quotient mass one. The passage from v1's class to that quotient is internal to Lemma 31.1.

**Bridge.** Work first on the preimage of $c$ in $[G]$ before quotienting by $K$. It is a single right $N_*K$ orbit by the definition of $Q$ on p. 95. The pushforward of product probability on $\prod_j[H_j]\times K$ by
$$
(z,k)\longmapsto G(F)\pi(z)g_c k
$$
is right invariant under $K$ and $N_*$, by Haar invariance and the lifted conjugation by $g_c k$. On this transitive space it equals normalized Haar restriction. At level $K$ the last variable disappears, giving the isometry $\phi\mapsto f(z)=\phi(\pi(z)g_c)$. This uses neither surjectivity on adelic points nor equal masses of the states in (20.2).

Before dropping $k$, the image of pullback is a closed reducing subspace for $N_i$. For fixed $k$ this group acts by right translation through the entire $i$th factor up to the central kernel. Invariance means independence of $z_i$ almost everywhere, using a countable dense subgroup before disintegrating. The orthogonal projection therefore restricts to integration in that variable. The projections commute, preserve level and class, are positive contractions on bounded functions and commute with archimedean differentiation. Their product is integration against $m_c$. Formula (21.1) on this pullback depends only on $z_i$ for the $i$th minimum, with the twists by $g_c$ fixed.

**Proposed insertion after Lemma 31.1.** “Choose once for each class a product compact open $\prod_j W_{j,f}\subset\pi^{-1}(g_{c,f}K g_{c,f}^{-1})$, equal to the model compacts outside a fixed finite set. Then $f$ is invariant under this product. All scalar products below use the probability isometry just described.” There are finitely many classes. Enlarge the bad set simultaneously. The changing modulus $q^e$ indexes a finite action and does not enter $W_{i,f}$.

### Size and cusp volume · v1 Lemma 31.1, pp. 118–119

**Claim and source.** For each state, the inverse image of its conjugated level contains a product compact open. Intersecting that open with the rational points gives arithmetic subgroups of the reductive groups $\operatorname{Res}_{k_i/\mathbf Q} H_i$. Orr [57, Thm. 2.2, p. 461] gives $G(\mathbf R)=\Gamma C\Omega A_t K_\infty$ with $C$ finite rational, compact $\Omega\subset UM^+$ and simple roots at least $t>0$ on $A_t$. This is a covering assertion. Both the frame bound and the power tail require further estimates.

**Bridge and proposed clarification.** Choose the split torus rational so that the highest relative root space used on p. 119 has a rational vector. In [57, Lemma 2.1] the compatible torus is initially only real. Conjugate the maximal compact by the inverse of the parabolic element carrying the rational split torus to that compatible torus. Invert the covering for the frame convention (20.2), commute the bounded centralizing factor past the torus and retain the finitely many rational translates. The archimedean covering image contains the identity component, so finitely many additional translates cost fixed constants.

With $s_\alpha=\log(t'/\alpha(a))\ge0$ after inversion and $S_i=\sum s_\alpha$, weights and inverse weights give $\lambda_i\gg e^{-C S_i}$. The highest relative root vector is fixed by the positive radical. After the rational translate and a fixed clearing of denominators it tests the lattice and gives $\lambda_i\ll e^{-S_i}$ by full support. This second inequality bounds the required frame size polynomially in the inverse minima. For the tail use the **first** inequality. The inverse-chamber Haar factor $\prod_{\alpha>0}\alpha(a)^{m_\alpha}$ decays exponentially in $S_i$. Integrating over $S_i\gg\log(1/r)-O(1)$ and decreasing the positive exponent to absorb polynomial factors gives $m_c(\lambda_i<r)\ll r^{a_0}$. Rank-zero factors are compact. No explicit value of $a_0$ is used.

## 2. From a contact to a matrix coefficient

### Prime, orbit and adjoint · v1 pp. 90, 92, 94–96, 112, 119–120

**Claim.** The uniform finite orbit average is the level compression (31.1), and it preserves the class. These are local and measure computations preceding [33].

1. Use a sufficiently large distinguished rational prime $q$ completely split in the final field of §19, outside the fixed excluded places, including those of the models, the central isogeny, representatives and levels. The selected prime for the label has trivial narrow ray class. By (20.5) every character of $Q$ kills the contact and hence its Cartan representative $a$ by $K$-triviality. Thus right translation by $a$ preserves the preimage of $c$.
2. Write $U_v=\widetilde G(\mathfrak o_v)$ and take the split torus containing $a_v$. The split root groups and torus generate modulo the residue field, and the reduction kernel lifts through the isogeny at good primes (§29, p. 112). Thus $K_v=\pi(U_v)T_v(\mathfrak o_v)$. The torus fixes $a_v K_v$, so $U_v$ is transitive on $R_{q,a}$. The depth kernel acts trivially by the pole bound $e>2a_\iota$ on p. 90. Smooth lifting identifies the acting image with $G_e^+$. Haar pushes forward to uniform counting on this orbit even if the original contact weights are unequal.
3. Let $E_K$ be averaging with probability Haar. On $K$-fixed vectors $T_{q,a}=E_K R(a)E_K$ and $T_{q,a}^*=T_{q,a^{-1}}$. Only the inserted place is nontrivial. In the frame chart, left rational reduction produces $g h_{s,c,\infty}$ as in (31.1). This proves mass preservation, including for convex mixtures.

**Proposed clarification of the norm identity.** In $k_1a^{-1}k_2a$ write $k_j=\pi(u_j)t_j$ using product probability. It pushes forward to Haar because the first image is normal and the two subgroups generate the compact. Move $t_1,t_2$ right using commutation with $a_v$ and invariance of $du_2$ under conjugation. Since $g_{c,v}=1$, the initial $U_v$ average drops out against the fixed vector and a final such average fixes it. Only the inner automorphism must lift. For each **individual** double coset,
$$
\|T_{q,a}\phi\|_2^2=\int_{U_v}\langle R(h(u))f,f\rangle\,du,
\qquad h(u)=\operatorname{Int}(a_v^{-1})u.
$$
Apply the triangle inequality to the final norm bounds for mixtures. Squaring the mixture as though it had this identity would omit cross terms.

### Active place and exceptional mass · v1 pp. 90, 119–121

For $m_{j,i}>0$ the primitive cleared adjoint matrix has a pole at a retained transverse contact. Integral compact factors cannot create that pole. Hence at least one $w\mid v$ of $H_i$ is moved by the contact cocharacter $\mu$, possibly a different $w$ for different representatives. Here $k_{i,w}=\mathbf Q_q$, $q_w=q$, and $U_w=H_i(\mathfrak o_w)$ is hyperspecial, as in [33, §2.2, p. 392]. Choose a root with $d=\langle\alpha,\mu\rangle>0$. The intersection of its integral root group with $\operatorname{Int}(a_v)U_w$ consists of parameters in $\varpi_w^d\mathfrak o_w$. The index of $U_w\cap\operatorname{Int}(a_v)U_w$ in $U_w$ is at least $q^d$. Thus $h(u)_w$ is integral on mass at most $q^{-1}$, where unitarity suffices.

**Proposed clarification.** “Fix $w$ for this $a$. Outside the exceptional set apply the Cartan bound to $h(u)_w$, whose Cartan parameter is nonzero.” The original $\mu$ selects the place and proves the index bound. The parameter used by [33] varies with $u$ and uses the absolute-value chamber of that paper.

## 3. The quantitative input and the exponent

### Which vectors qualify · v1 p. 121

Write $z=(x,y)$ with $x\in[H_i]$ and $y$ the remaining variables, and $f_y(x)=f(x,y)$. If $P_i\phi=0$, then $\int f_y=0$ for almost every $y$. In [33, §2.4, p. 392], $L^2_{00}$ removes **all** automorphic characters. For simply connected $H_i$ only the trivial one remains. Explicitly, at a split finite place the simply connected group is generated by root groups. On each, conjugating by a coroot value with $t^2\ne1$ realizes every parameter as a commutator, including in type $A_1$. [64, Thm. 2.3, p. 281] allows the singleton $S=\{w\}$ because $H_i$ is connected absolutely almost simple simply connected over a global field and $H_i(k_{i,w})$ is noncompact. Density away from $w$ and triviality on rational points kill the rest of the character by continuity. This works for globally anisotropic forms too. [33, Lemma 3.24, p. 402] also rules out local plus-invariants in $L^2_{00}$ at a noncompact place.

**Proposed insertion.** With $h=(h_i,h')$ the integrand above is
$$
\int \langle R_i(h_i) f_{yh'},f_y\rangle_{[H_i]}\,dy.
$$
For each fixed $h$ both slices are admissible almost everywhere by invariance of $dy$. They may differ. Both have the same fixed $W_{i,f}$-level. Retain the full $H_i$ translate in the global theorem, since transferring other places of $H_i$ into one vector could change its finite level.

### Statement actually used · [33], pp. 401–404

The first clause of Thm. 3.22 (p. 402) is for a connected absolutely almost simple group over a number field. Fix a compact open $W_f$ at the finite adeles. For **all** unit vectors $x,y\in L^2_{00}$ fixed by $W_f$ and finite under the archimedean maximal compact $U_\infty$ and **all** translates $h$ it gives
$$
|\langle x,R(h)y\rangle|
\le c_{W_f}\big(\dim\langle U_\infty x\rangle\dim\langle U_\infty y\rangle\big)^{(r+1)/2}\widetilde\xi(h).
$$
Here $r\ge1$ depends on the group. Keep the general $r$ even with complex symplectic factors. Thm. 3.27 (pp. 403–404) replaces these factors for smooth vectors by $\|D^l x\|_2\|D^l y\|_2$ for a suitable $l$ with finite norms, where (3.26) is $D=1-\sum X_j^2$ on the archimedean maximal compact. The theorem does not specify v1's particular $d_*$.

**Proposed citation change.** “Apply the first clause of [33, Thm. 3.22] to $H_i/k_i$ with the product level above, and pass to smooth vectors as in [33, Thm. 3.27] with the order justified below.” The restriction-of-scalars comparison (3.21) and the $1-\epsilon$ clause are unnecessary. The qualitative product mixing in Thm. 3.28 gives no such rate. Nor does a local estimate with unspecified place-dependent constants alone prove uniformity in $q$.

### Rank and source caveat · [33], pp. 395–396, 399, 401–403

On the nonintegral set, the prior MC-11 calculation gives $\eta_w(h_w)\ge q$. Lemma 3.3, (3.4)–(3.5) with $\epsilon=1/4$, gives $\xi_w\ll q^{-1/4}$ uniformly. One can apply the global inequality to an adele supported only at $w$. Directly, Oh §3.8 gives the local spherical function at valuation magnitude $n$ as $q^{-n/2}(1+n(q-1)/(q+1))$. The ratio to $q^{-n/4}$ is bounded uniformly in $n,q$ by $(1+n)2^{-n/4}$, and the number of roots is fixed. Definition 3.20 (p. 401) takes a square root exactly at local rank one. All other local factors are at most one, with compact places contributing one. Thus the worst bound is $\widetilde\xi(h_i)\ll q^{-1/8}$.

**A qualification to [33, p. 403].** Its proof says that global anisotropy and the existence of a local rank-one place force type A. Taken literally this is too broad. For example, the spin group of the positive definite form $\langle1,2,1,3,3\rangle$ over $\mathbf Q$ is anisotropic of type $B_2=C_2$. Over $\mathbf Q_3$, $-2$ is a square by Hensel lifting, so the first pair is hyperbolic. The residual $\langle1,3,3\rangle$ is anisotropic. A primitive integral zero would force $3\mid x$ and then $y^2+z^2=0\pmod3$, forcing $3\mid y,z$. Hence the local Witt index is one. This is a **nonsplit** place, outside v1's use.

**How to avoid that assertion.** At the selected split $w$, local rank equals absolute rank. For rank at least two apply [33, Thm. 3.13, p. 399] or Oh Thm. 1.1 directly to the restriction of $L^2_{00}$ to $H_i(k_{i,w})$. The field is noncomplex of characteristic zero, the group modulo center is almost simple, and Lemma 3.24 supplies the no-invariant-vector condition. The commuting other-place translate preserves $U_w$-fixity, all that this **local** argument needs. Both local orbit dimensions are one and the good split Cartan correction is the identity ($\Omega_w=\{1\}$). This gives $\xi_w$ directly. Only absolute type $A_1$ then needs the automorphic rank-one bound, including quaternionic inner forms. For this case retain [33, Thm. 3.22] with its global fixed-level constant. In particular the level is fixed on both original slices even when several places above the insertion prime move. The proof discussion around (3.25) by itself is not a uniform estimate for arbitrary unitary rank-one representations.

### Sobolev order and the two square roots · v1 pp. 120–121

**Source comparison.** In the proof of Thm. 3.27 on p. 404, the last displayed Cauchy–Schwarz bound uses $\dim(\nu)^{r+1}$. That power does not follow directly from the preceding orbit-dimension estimate for an arbitrary isotypic vector with multiplicity. Indeed in $V_\nu\otimes M_\nu$ such a vector uses up to $d_\nu=\dim V_\nu$ multiplicity directions, so its orbit spans at most $d_\nu^2$ dimensions. This upper bound can be attained, for example by the identity tensor in $V_\nu\otimes V_\nu^*$ under the first-factor action. V1 already uses the safe square. No change to its order is needed.

**Details to insert.** Fix $i$, put $m=\dim U_\infty$, $r_0\ge(r+1)/2$, $a'=1+\lceil r_0(m+1)\rceil$ and let $c_\nu$ be the eigenvalue of $D$ on type $\nu$. Homogeneity and Thm. 3.22 on finite type sums cost at most the following factor per vector:
$$
\sum_\nu d_\nu^{2r_0}\|x_\nu\|_2
\le \Big(\sum_\nu d_\nu^{4r_0}c_\nu^{-2a'}\Big)^{1/2}\|D^{a'}x\|_2.
$$
The compact-group eigenvalue count concerns the regular representation on the compact group, where the multiplicity is $d_\nu^2$ by Peter–Weyl. It does not count automorphic multiplicities. On $L\le c_\nu<2L$, the bound $\sum_{c_\nu<2L}d_\nu^2\ll L^{m/2}$ also gives $\max d_\nu^2\ll L^{m/2}$. Multiplying the sum by $(\max d_\nu^2)^{2r_0-1}L^{-2a'}$ gives $O(L^{mr_0-2a'})$, summable dyadically.

Only the upper eigenvalue count is needed. For instance, on the fixed compact manifold take a bounded-overlap covering by coordinate cubes of side $\epsilon L^{-1/2}$, numbering $O_\epsilon(L^{m/2})$. A function in the spectral space below $2L$ with zero averages on all cubes satisfies $\|f\|_2^2\le C\epsilon^2 L^{-1}\|\nabla f\|_2^2\le 2C\epsilon^2\|f\|_2^2$ by the scaled cube Poincaré inequality. For small fixed $\epsilon$ the average map is injective. A zero-dimensional compact group is finite.

Now pass to limits by orthogonal compact-type truncation in the graph norm. This uses only the displayed finite norm, and covers vectors with the required weak derivatives. The compact derivatives on the cover are combinations of the original right derivatives via $\operatorname{Ad}(g_{c,\infty}^{-1})d\pi$ with fixed coefficients. Thus, with $d_*=\max_i 2a'_i$,
$$
\int \|D_i^{a'_i} f_y\|_2^2\,dy\ll\|\phi\|_{d_*,2}^2 .
$$
Fubini gives finite slice norms almost everywhere. Cauchy–Schwarz in $y$ and right invariance give the same bound for the integral of the product at $yh'$ and $y$. On the exceptional part use unitarity and its mass bound. Consequently
$$
\|T_{q,a}\phi\|_2^2\ll (q^{-1}+q^{-1/8})\|\phi\|_{d_*,2}^2,
\qquad \|T_q\phi\|_2\ll q^{-1/16}\|\phi\|_{d_*,2}.
$$
The second square root is from the squared norm. Nonnegative weights summing to one preserve the estimate by the triangle inequality even when they vary with $q$. Finitely many factors and class representatives permit common constants.

## 4. Evaluation and cusp indicators · v1 p. 121

**(31.3).** The target for $|g|_\iota\le R$, $R\ge1$, is
$$
|T_q\phi(g,s)-T_q(P_i\phi)(g,s)|\ll R^c q^{-1/16}\|\phi\|_{C^\ell}.
$$
This is a local Sobolev argument after (31.2). The archimedean chart has real dimension $n_F\dim G$, counting complex places twice. Fix an integer $\ell_0>n_F\dim G/2$. On a small fixed identity chart in the covering image use a cutoff equal to one near the identity. Fourier inversion and Cauchy–Schwarz give bounded evaluation by derivatives through $\ell_0$ since $(1+|\xi|^2)^{-\ell_0}$ is integrable. Chart derivatives are controlled by the fixed translation fields. In (20.2) a right derivative is a left perturbation $g\mapsto\exp(-tA)g$.

For $|g|_\iota\le R$, both matrix norms are bounded by $R$ (p. 107). The multiplicity of $u\mapsto(ug,s)$ on $\Omega$ is at most the number of $\Gamma_s$ elements in $g^{-1}\Omega^{-1}\Omega g$. Matrix entries have fixed denominators by $c_sKc_s^{-1}$ and house $O(R^2)$. Counting in a fixed fractional-ideal lattice gives a polynomial bound. The square root in passing to local $L^2$ norms is absorbed into $R^c$. State and class normalization costs fixed factors only.

**Proposed insertion.** “Apply the evaluation inequality to $T_q(1-P_i)\phi$. The finite operator and $P_i$ commute with archimedean derivatives. Each derivative through $\ell_0$ still has zero $P_i$ projection, and its order-$d_*$ norm is controlled by $2\|\phi\|_{C^{d_*+\ell_0}}$ up to fixed basis constants, since $m_c$ is probability.” This gives $\ell=d_*+\ell_0$. Use the weak-derivative extension above, or smooth locally by convolution before passing to the continuous representative. No boundedness of all higher derivatives of the projection is required. The main term is $T_qP_i\phi$ and reduces to $\int\phi\,dm_c$ only if the projection is constant.

**(31.4).** For $0<r\le1$ the target is $T_q1_{\{\lambda_i<r\}}(g,s)\ll r^{a_0}+R^c q^{-1/16}$. Majorize the indicator by
$$
B_r(g,s)=\int\chi(u)\,1_{\{\lambda_i(ug,s)<c_3 r\}}\,du
$$
with fixed smooth nonnegative compactly supported $\chi$ of mass one in the chart and $c_3\ge1$ bounding the adjoint norm there. The minimum in (21.1) gives the majorization. Change variables in the integral to differentiate the bump, with uniform $C^\ell$ bounds independent of $r$. On the cover only the $i$th variable enters, hence $P_iB_r$ is constant. Its integral is $O(r^{a_0})$ by Haar invariance and Lemma 31.1. **Add** “If $c_3r>1$, use $1\le c_3^{a_0}r^{a_0}$.” Positivity and (31.3) give the stated bound without differentiating an indicator.

## 5. Where the estimates enter §§32–34

### §32 · Proposition 32.1 and Corollary 32.2, pp. 122–125

**From records to a Hecke average.** Keep (LC) before restriction, the size and maximum-weight conditions on the prime set, (32.1), fixed $e$, $b=b_{\max}=N_e$, and $\log\log B\le d_{\max}=o(\log Q)$. In particular $|\mathcal T|\gg (\log B)^{-1/4}Q/\log Q$, $\|\xi_*\|_\infty\ll1/|\mathcal T|$, and the outer weights have total mass one. On $F_0$ Lemma 31.1 and the finite induction (30.1) give $R=\exp(c_0d_{\max})$ and a final pre-contact bound $R^{b+1}$. The record grid costs $O(R^{-3})$ in the left perturbation, unchanged by the common right insertion. Thus one bounded derivative suffices for the smooth replacement. The cusp threshold enlarges from $r$ to $2r$ by (21.1).

The exceptional-record bound (32.4) uses Cor. 28.3 (p. 111) and §30 independently of mixing. Indeed the mark count has logarithm $O(d_{\max})$, so (30.3) and (32.1) give $R_{b,1}^{o(1)}$ possible records at each stage $b$. The exceptional reduction set has density $O(q^{-\delta})$ by its mass threshold, below the logarithmic cutoff of Cor. 28.3. The discarded small-mass fibers cost $O(Q^{-\delta'})$ over the fixed number of stages by p. 117. For each nonzero truncated measure the normalized reduction has maximum at most $q^{-n+\delta+\delta'}$, admissible in Prop. 29.1 (p. 112) since $\delta+\delta'<1/12$. Normalizing increases a nonnegative average. For a fixed contact the map $x\mapsto(Y_{0,v}x)^{-1}c_q$ pushes uniform measure on **each** coset of $G_e^+$ to the uniform orbit measure by normality and transitivity. The pointwise error $O(q^{-1/4}/|G_e|)$ therefore costs $O(q^{-1/4})$ times that same nonnegative average, by comparison with uniform measure on the full group. Summing $\xi_q$ groups the contacts into a convex mixture of double cosets. This proves the use of (31.1) in (32.5).

**Proposed clarification.** “The comparison is for the unnormalized restricted expectation. We drop restrictions by positivity via Prop. 30.2 and Cor. 30.3 (pp. 117–118). There is no division by $\mathrm{wt}(F)$.” In particular $F$ need not be record-measurable. The marginal condition alone fails as illustrated by Remark 32.3. Corollary 32.2 retains a supremum of Hecke averages for bounded first derivatives. It does not extend (31.3) to arbitrary $C^1$ data.

**Powers.** For $q\in[Q,2Q)$ and the full representative range in (32.5),
$$
(R^{b+1})^c q^{-1/16}\le \exp(O(d_{\max}))Q^{-1/16}\le Q^{-1/32}
$$
eventually for common rates. For $1\le d=d_{\rm cut}\le d_{\max}$ one has $2e^{-d}<1$. Equation (31.4) gives $O(e^{-c_4d})$ for some fixed $c_4>0$, since $d_{\max}=o(\log Q)$. With $t=c_4d/(2b)$ the factor $e^{bt}$ leaves exponential decay, bounded by $O(1/d)$, and $t\min(t,1)\gg d$. Together with (32.4) this gives (32.2), including $(1+\log(2Q)/T)/d$.

For (32.3) require nonnegative smooth tests of uniformly bounded $C^\ell$ norm with $P_{i_0}\phi$ constant. When $L=\log(2Q)/T=o(1)$ choose $t=L^{1/3}$. Then $e^{bt}=1+O(t)$ and $L/t^2=t$. Equation (31.3) supplies the integral plus a uniform vanishing error. The outcome is an upper bound for restricted mass.

### §33 · Lemma 33.2 and Theorem 33.1, pp. 126–129

Each factor gets its own active label. Here $b$ again denotes the total number of blocks. Put $D=d(s)=\log(B)e^{-s}$, $d_{\max}=2D$, $T=\lceil e^{6\gamma s}\rceil$. The windows give $De^{\gamma s}\ll\log Q\ll De^{2\gamma s}$. Thus $d_{\max}/\log Q\ll e^{-\gamma s}$. The gap estimate on p. 127 controls $\log Q+T\Delta_j$ from (30.2) and (32.1) by $(1+T^b)e^{-20(b+1)\gamma s}=o(1)$ after division by $\log R_{j,1}$ for each block $j$. Chebotarev and reciprocal-prime product weights supply the prime conditions before restriction. Here these are inputs from §§19 and 33.

**Check on (32.2).** With $d'=De^{-\gamma s}\ge(\log B)^{\beta_*}$ take $d_{\rm cut}=d'/2$. This is admissible for large $B$. The cutoff term is $O((\log B)^{-\beta_*}+e^{-3\gamma s})$ and $Q^{-\delta'}$ is smaller than $(\log B)^{-1/2}$. No assumption $\log(2Q)/T=o(1)$ is needed in these rounds.

**Bridge to iteration.** In $E_k\setminus E_{k+1}$ the later restoration costs $o(d_{k+1})$ by (33.2)–(33.4). The partial restorations for the selected factor satisfy the depth condition by $E_k$. Keep the product measure before deleting restrictions and use the bounded outer mass from the end of Lemma 19.2 (pp. 93–94). The number of choices of intervening deletion patterns is bounded since $h$ is fixed. For $s_k=(1+\gamma)^ks_0$ with $s_0\to\infty$, the exponential errors sum to $o(1)$, for instance by $s_k\ge s_0(1+k\gamma)$. The two log-power errors still sum to $o(1)$ over $O_\gamma(\log s_f)$ rounds. **Retain explicitly** the initial hypothesis (21.2) for each fixed choice including the reduced margin. Mixing alone does not give (33.3).

### §34 · Proposition 34.1, pp. 129–130

At $s_f=(1-\beta_*)\log\log B$, $\beta_*=2\gamma$, the terminal ratio has exponent $\beta_*-4\gamma(1-\beta_*)=-2\gamma+8\gamma^2<0$ on $\log B$. Thus (32.3) applies. Using (33.1) after the finitely many partial deletions and Lemma 19.2(1) gives omitted mass $O(\delta_{\rm mesh})+o(1)$ including collisions and the endpoint replacement. At fixed mesh the subinterval constants may depend on the mesh. First take $B\to\infty$, then let the mesh tend to zero. Apply the same bound to $\|\phi\|_\infty-\phi$ to obtain the lower bound.

For real smooth compactly supported $\psi$, the telescoping summands $P_1\cdots P_{i-1}(1-P_i)\psi$ have zero $P_i$ projection and $C^\ell$ norm at most $2\|\psi\|_{C^\ell}$. Add a constant to each and use that factor's windows. Compact support may be lost under projection and is unnecessary for (32.3). The projection product is the mean. Smooth compact cutoffs of integral arbitrarily near one then give uniform tightness of the probability averages. Approximate a fixed bounded continuous test on the resulting compact set with a cutoff. **Keep the quantifier** “for each fixed bounded continuous test, uniformly over admissible scales.” There is no claimed uniform rate over all bounded continuous tests.

## Remaining questions and limits

* The split-place argument bypasses the broad classification sentence on [33, p. 403]. The general nonsplit assertion is not needed. The type $A_1$ estimate still uses the published automorphic theorem, including for global inner forms. I did not independently rederive its transfer or spectral inputs, or establish a separate uniform constant from (3.25).
* The explicit order in v1 is supported by the larger multiplicity estimate above. The last inequality in [33, p. 404] would need additional justification if used with its printed power. That sharper power is unnecessary here.
* This checks how the stated reduction, interpolation, finite convolution, record and marking estimates feed into the analytic argument. It does not independently prove (21.2), the arithmetic estimates behind it, Cor. 28.3, Prop. 29.1 or the marking and record lemmas. No additional spectral assumption appeared in §§32–34. No assertion is made for varying levels, bad primes, arbitrary correlated final choices or general nonsplit insertions.
