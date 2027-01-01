# §42 arithmetic constant and flag fibers

[Issue 5](https://github.com/rtakloo/formalization/issues/5) · [v1, printed pp. 156–157][v1] · supplement to [the first audit](IpadSourceAudit.md). References [71], [73], [74] follow v1. Pages of [74] below are internal pages of the [NYU author PDF][long].

**MC-08.** For the anticanonical lift and compact subgroups specified below, the arithmetic factor in [74] agrees with v1 (2.2). The calculation below supplies the comparison. It is not a claim that [74, Theorem 5.6] states it. **MC-09 remains open.** The flag variety used as a base in this calculation gives no theorem about flag fibers.

## What the sources establish

* [73, journal text][short], Math. Res. Lett. 4 (1997), Theorems 1.4–1.5, pp. 274–275, asserts the identification, printing $\alpha(Y)\tau(K_Y)$ for the leading Laurent coefficient. The authors call the argument an outline on p. 275. Their closing discussion on pp. 281–282 does not perform the measure comparison.
* [74, author copy][long], §§5.5–5.6, pp. 34–36, gives the leading term via Theorems 5.3 and 5.5, then proves the pole and a positive asymptotic for a constructed metric in Theorem 5.6. Lemma 6.1 (20), p. 37, computes the arithmetic factor. Corollary 6.4, p. 41, proves positivity. Section 1.7, p. 10, expressly sets aside an invariant interpretation. Compare [alg-geom/9709010v1][early], §1.4, pp. 6–7, Theorem 5.6, p. 32 and Lemma 6.1, p. 34. I use the later author copy for formulas.

## Specializing the residue

Take a number field $F$, split semisimple simply connected $G$, standard parabolic $P$ with Levi $L$, $W=P\backslash G$, split torus $T$ of dimension $d$, and smooth projective toric $X$ with $n$ rays. Use $Y=X\times^P G$ of positive dimension and any $\eta:P\to T$. Put $k=\operatorname{rk}\operatorname{Pic}W$, $R=\operatorname{Res}_{s=1}\zeta_F(s)$ for the finite Euler product and $\kappa=h_F R_F/w_F$ (class number, regulator, roots of unity). Write $\lambda_v=(1-q_v^{-1})^{-1}$ at finite places and $1$ at infinity.

Use [74] §§2.1–2.3, pp. 11–12, §§3.2–3.5, pp. 14–20, Proposition 4.2 and §§4.3–4.4, pp. 22–26, with the Chevalley compacts of §§8.1–8.2, pp. 56–57. Take the actual lift $(\varphi_\Sigma,2\rho_P)$, with value one on every ray. The minimal face is zero. In §§5.4–6.1 this gives $\varphi_L=\lambda_L=0$, $P'=G$, $M'=0$, $d''=d$. A maximal smooth cone supplies a lattice basis among the rays. Triviality on every ray therefore forces the trivial torus character, regardless of the twist. In (20) the residual integral is zero-dimensional, $\mu_{T'}=1$ and the remaining Eisenstein series for $G$ is one. Thus

$$
g(0)=\frac{c_G}{c_P}\,\kappa^{-d}
\lim_{\varphi\to0^+}\left(\prod_e\varphi(e)\right)
\widehat H_\Sigma(1,\varphi_\Sigma+\varphi).
$$

There is no additional Fourier volume or finite character multiplicity. The rest of this section is a normalization calculation using the source formulas and v1 pp. 19–20, independent of the earlier cone calculation.

### Toric factor

Let $I_v=\int_{T(F_v)}H_{\Sigma,v}(t,\varphi_\Sigma)\,dt_{\rm ST,v}$. Here the integrand is the section norm, the inverse of the local height. Formula (7) and the log-coordinate definition on p. 15 fix the sign. The compact torus has probability measure and the archimedean logarithm uses lattice measure. By (10)–(12), extracting one finite zeta function per ray leaves an absolutely convergent product near the target. Thus the limit above is
$R^n\prod_v(\lambda_v^{-n} I_v)$.
In particular the finite powers are $q_v^{-\varphi(e)}$ as in (11) and §8, using the convergent Euler convention.

For each coordinate the ratio of the self-dual multiplicative density $dx_v/|x|_v$ to the measure of §3.3 is

| Place | Ratio |
|---|---|
| finite | $N(\mathfrak d_v)^{-1/2}(1-q_v^{-1})$ by the mass of the units |
| real | $2$ from the two signs |
| complex | $2\pi$ since $dx_v=2r\,dr\,d\theta$ and the log coordinate has differential $2\,dr/r$ in absolute value |

The invariant top logarithmic frame on the torus has anticanonical norm $H_{\Sigma,v}$. Write $J_{X,v}$ for v1's raw local mass. The table therefore gives $J_{X,v}=I_v(a_v/\lambda_v)^d$ with $a_v$ the different or archimedean factor in the table. The analytic class number formula gives
$\prod_v a_v=2^{r_1}(2\pi)^{r_2}/\sqrt{|D_F|}=R/\kappa$
using the standard regulator with doubled complex logarithms. Consequently

$$
\kappa^{-d}R^n\prod_v(\lambda_v^{-n} I_v)
=R^{n-d}\prod_v(\lambda_v^{-(n-d)}J_{X,v}).
$$

### Flag base

Use [74] §8, pp. 58–62, (21), (23)–(26), definition of $c_P$ and Proposition 8.4. Write $\rho_0$ for the half sum of all positive roots, $w_0,w_L$ for the longest elements and $S$ for the positive roots outside the Levi. For $\alpha\in S$ put $h_\alpha=\langle\rho_0,\alpha^\vee\rangle$. Let $\Lambda_F(s)=|D_F|^{s/2}\prod_v Z_v(s)$ with the finite zeta factors and the real and complex gamma factors on p. 60. Constants independent of $s$ cancel in the ratios.

For $c_G$ the inversion set in (26) is all positive roots. For $c_P$ it is the Levi positives. Cancel their common factors before specializing. Precisely the $k$ omitted simple roots have height one among $S$. The residue multipliers in §8.4 are their individual simple-coroot coordinates, so

$$
\frac{c_G}{c_P}=
\left(\frac{\operatorname{Res}_{s=1}\Lambda_F(s)}{\Lambda_F(2)}\right)^k
\prod_{\alpha\in S,\ h_\alpha>1}
\frac{\Lambda_F(h_\alpha)}{\Lambda_F(h_\alpha+1)}.
$$

To compare with the metric, on the opposite cell $U_P^-$ the raw mass $J_{W,v}$ integrates $\exp\langle 2\rho_P,H_{P,v}(u)\rangle$ against the product of the self-dual root measures. Indeed the wedge of the translated negative root vectors is the anticanonical frame of §2.1, and §2.2 takes its norm with **positive** exponent. Root multiplication coordinates give triangular translation Jacobian one. The complement has measure zero.

Here is the local integral comparison implicit in this use of (21)–(24). Take $w=w_0w_L$ and minimal-parabolic parameter $w_L\rho_0$. The shift in the minimal series is $\rho_0$, so the exponent is $w_L\rho_0+\rho_0=2\rho_P$. In (21) the quotient by $U_0\cap wU_0w^{-1}$ leaves the positive root groups taken negative by $w^{-1}$. Conjugate by a Chevalley lift of $w^{-1}$ to identify them with $U_P^-$. The remaining right Weyl factor lies in the chosen compact. This avoids assuming the original quotient is $U_P$.

For clarity, factor the local integral along a reduced word as in (23). The ordered inversion groups give coordinates on the quotient. At each step the simple-root integral is right compact invariant and transforms under the Borel by the reflected parameter with the same half-sum shift (change the root variable by the torus character). Hence its scalar is its value at the identity. The rank-one matrix on p. 59 gives the integrands
$\max(1,|x|_v)^{-1-h}$ at finite places, $(1+x^2)^{-(1+h)/2}$ over the reals and $(1+|z|^2)^{-1-h}$ over the complex numbers with ordinary modulus. Summing shells, the real beta integral and complex polar integration respectively give

$$
N(\mathfrak d_v)^{-1/2}\frac{1-q_v^{-1-h}}{1-q_v^{-h}},\qquad
\sqrt{\pi}\frac{\Gamma(h/2)}{\Gamma((h+1)/2)},\qquad
\frac{2\pi}{h}.
$$

The parameters are positive since $w_L$ permutes $S$, so the multiset of pairings is exactly the $h_\alpha$. The local integrals converge even at height one. Thus $J_{W,v}$ is the product of $Z_v(h_\alpha)/Z_v(h_\alpha+1)$ with an additional $N(\mathfrak d_v)^{-\dim W/2}$ at finite places. Globally one must first remove the $k$ zeta poles. The different contributes $|D_F|^{-\dim W/2}$, exactly the net discriminant power in the completed ratios. This proves the conversion

$$
c_G/c_P=R^k\prod_v(\lambda_v^{-k}J_{W,v}).
$$

### Reassembly

For $g=pk$, §4.3 gives the vertical norm $H_{\Sigma,v}(x\eta(p),\varphi_\Sigma)$. The vertical frame is logarithmic, so Haar translation removes $\eta(p)$ from its integral. The tangent determinant sequence and the tensor metric give $J_{Y,v}=J_{X,v}J_{W,v}$ by fiber integration. An overall rational scalar in an identification of frames cancels by the product formula. Proposition 4.2 gives split Picard rank $b=n-d+k$. The base big cell trivializes the bundle, so $Y$ contains a dense open isomorphic to affine space times a split torus. It is locally dense by smoothness and has weak approximation by coordinate approximation. Properness then gives $\overline{Y(F)}=Y(\mathbb A_F)$. Hence

$$
g(0)=R^b\prod_v(\lambda_v^{-b}J_{Y,v})=\tau_{v1}(-K_Y).
$$

**Proposed MC-08 change.** Retain the distinction between the announcement and the long proof. Cite [74, (20), §§3 and 8] with the above comparison for the specified tensor metric. Together with the split Picard and cone results in the first audit this supports v1's last sentence for that choice. No arbitrary-metric assertion or independent verification of the entire analytic continuation argument follows. A separate reader independently checked the specialization, local measure factors, Weyl quotient, regularization and recombination. No Lean build or formal proof was attempted.

## MC-09 · What can actually be cited

* [73, p. 275][short] expressly restricts the twist. Its [11], p. 282, is *Rational points of bounded height on twisted products of generalized flag varieties*, listed as in preparation. It is unsafe to identify its statement with the dissertation.
* [74, NYU §1.7, internal p. 9][remark] mentions flag fibers and the predicted behavior. Its [44], internal p. 78, describes a Bonn thesis dated 1998, then forthcoming in Bonner Mathematische Schriften. The [1997 arXiv version][early] ends the introduction at §1.4 without that flag-fiber passage. The [Selecta article record][springer] gives 5 (1999), 325–396. The publisher PDF request returned an HTML access page, so I cannot certify its typeset section numbering.
* [71] is *Höhentheoretische Zetafunktionen von Faserbündeln über verallgemeinerten Fahnenvarietäten*. The [Bonn catalogue][bonn] has no download in row 309. The [library record][catalog] distinguishes the 1997 dissertation from the series issue cited by v1 as 1998. I could not inspect the thesis theorem or proof.

**Proposed MC-09 change.** Pin §1.7 to the author copy. Retain the warning on p. 157 that (42.1) is v1's comparison criterion. Until [71] is inspected, attribute only a report of predicted behavior for restricted twists to the two remarks. Leave open the exact groups and field, allowed homomorphism and action conventions, choice of anticanonical metric, exceptional set, exponent and strict positivity. Neither remark supplies that list. No conclusion about necessity or sufficiency of (42.1) is justified here.

[v1]: https://arxiv.org/pdf/2612.37749v1
[long]: https://math.nyu.edu/~tschinke/papers/yuri/99selecta/selecta.pdf
[remark]: https://math.nyu.edu/~tschinke/papers/yuri/99selecta/selecta.pdf#page=10
[early]: https://arxiv.org/pdf/alg-geom/9709010v1
[short]: https://archive.intlpress.com/site/pub/files/_fulltext/journals/mrl/1997/0004/0002/MRL-1997-0004-0002-a008.pdf
[springer]: https://doi.org/10.1007/s000290050051
[bonn]: https://www.math.uni-bonn.de/people/biblio/pages/katalog_bms.html#bibBMS-309
[catalog]: https://ci.nii.ac.jp/ncid/BB24733040
