# Numbered result coverage against the dependency register

This is a source-tag crosswalk for all 103 entries in [Inventory.tsv](../Inventory.tsv), using the current [Dependencies.tsv](../Dependencies.tsv). It is not a proof-status certificate. Every paper-level application cited below is **open**. A checked row only establishes its Lean declaration with its actual hypotheses; neither a same-source checked count nor a partial paper row proves the complete numbered result. The register does not give one row per numbered item.

The “checked same-source” column counts checked `lemma` and `reduction` rows whose source field explicitly contains that number. It gives at most two IDs as navigation examples. Zero means no checked row carries that exact number as a source tag; it does not mean no related work exists under a section, equation, or other tag. Source tags do not establish statement equivalence.

| Item | Inventory topic | Open paper-level row(s) | Checked same-source rows |
|---|---|---|---|
| Theorem 1 | Anticanonical point count with Peyre’s constant in (S), (H) and (G) | Open [`theorem1`](../Dependencies.tsv#L231), derived from the still-open case-specific Theorem 2 applications | 1 shared source-tagged reduction (`common`; conditional) |
| Theorem 2 | Translated height boxes and joint distribution on the normalized slice | Open [`theorem2`](../Dependencies.tsv#L230), with separate [`S`](../Dependencies.tsv#L3603), [`H`](../Dependencies.tsv#L3606) and [`G`](../Dependencies.tsv#L3610) applications | 1 shared source-tagged reduction (`common`; conditional) |
| Proposition 1.1 | Picard exact sequence, Galois invariants and linearizations | No dedicated application row | 0 |
| Lemma 1.2 | Bigness of −K and lower bounds on boundary coefficients | [`big`](../Dependencies.tsv#L3) (line 3; Lemma 1.2) | 0 |
| Lemma 1.3 | Lower bounds for effective heights and support in a translated dual cone | [`height-lower`](../Dependencies.tsv#L14) (line 14; Lemma 1.3) | 1 (e.g. `metric-lower`) |
| Remark 1.4 | Why the boundary coordinates can miss height directions | No dedicated application row | 0 |
| Lemma 2.1 | Brauer character sum and the cohomological factor β | [`brauer-id`](../Dependencies.tsv#L142) (line 142; Lemma 2.1) | 3 (e.g. `brauer-order`, `brauer-sum`) |
| Proposition 3.1 | Uniform box masses and translated adelic volume limits | [`volume-bound`](../Dependencies.tsv#L147) (line 147; Proposition 3.1); [`volume-zero`](../Dependencies.tsv#L148) (line 148; Proposition 3.1); [`volume-ramified`](../Dependencies.tsv#L149) (line 149; Proposition 3.1) | 57 (e.g. `volume-unramified`, `density-span`) |
| Lemma 3.2 | Good-place integral mass, first contacts and local errors | [`first-contacts`](../Dependencies.tsv#L322) (line 322; Lemma 3.2) | 57 (e.g. `branch-square`, `branch-root`) |
| Lemma 3.3 | Twisted box volumes via ideal sums and regularization | [`twisted-volume`](../Dependencies.tsv#L326) (line 326; Lemma 3.3) | 358 (e.g. `power-saving`, `ideal-count`) |
| Corollary 3.4 | Uniform box estimate with one local restriction | [`place-errors`](../Dependencies.tsv#L870) (line 870; Corollary 3.4) | 29 (e.g. `place-delete`, `place-integrate`) |
| Lemma 4.1 | Uniform variation of transported heights under small translations | No dedicated application row | 12 (e.g. `fixed-ray`, `displacement`) |
| Lemma 4.2 | From smoothed bounds to unit box bounds and an upper count in (G) | [`smooth`](../Dependencies.tsv#L80) (line 80; Lemma 4.2) | 12 (e.g. `uniform`, `upper-tail`) |
| Proposition 4.3 | Smoothing criterion for both main theorems in (H) and (G) | [`period-comparison`](../Dependencies.tsv#L270) (line 270; Proposition 4.3) | 30 (e.g. `direction-pos`, `direction-uniform`) |
| Lemma 5.1 | Contraction estimates from central characters and additive homomorphisms | [`unipotent-contraction`](../Dependencies.tsv#L972) (line 972; Lemma 5.1) | 52 (e.g. `layer-next`, `layer-derived`) |
| Proposition 6.1 | Averaging criterion on a compact unipotent quotient | [`avg-integral`](../Dependencies.tsv#L974) (line 974; Proposition 6.1); [`avg-induction`](../Dependencies.tsv#L975) (line 975; Proposition 6.1); [`avg-all`](../Dependencies.tsv#L976) (line 976; Proposition 6.1); [`avg-span`](../Dependencies.tsv#L1012) (line 1012; Proposition 6.1) | 124 (e.g. `avg-squared`, `avg-first`) |
| Lemma 6.2 | Local contact tubes, invariance, height and mass | [`tube-application`](../Dependencies.tsv#L1099) (line 1099; Lemma 6.2) | 232 (e.g. `tube-clopen`, `tube-stable`) |
| Lemma 6.3 | Distribution on contact tubes for a function with a boundary pole | [`shell-application`](../Dependencies.tsv#L1101) (line 1101; Lemma 6.3) | 169 (e.g. `shell-affine`, `shell-inverse`) |
| Corollary 6.4 | Unipotent mean and uniform translated counting limit | [`nil-pole`](../Dependencies.tsv#L1170) (line 1170; Corollary 6.4); [`nil-conclusion`](../Dependencies.tsv#L1174) (line 1174; Corollary 6.4) | 230 (e.g. `nil-integrable`, `nil-finite`) |
| Lemma 7.1 | Compactness and measure of the norm-one torus quotient | No dedicated application row | 10 (e.g. `tor-sigma`, `tor-interval`) |
| Lemma 8.1 | Cancellation of nontrivial Hecke characters in ideal sums | [`hecke-analytic`](../Dependencies.tsv#L318) (line 318; Lemma 8.1) | 319 (e.g. `ray-cancel`, `hecke-positive`) |
| Lemma 8.2 | Detection of the Brauer set by torus characters | [`tor-application`](../Dependencies.tsv#L2394) (line 2394; Lemma 8.2) | 34 (e.g. `tor-range`, `tor-detect`) |
| Lemma 8.3 | Torus character integrals on translated boxes | [`tex-box`](../Dependencies.tsv#L2731) (line 2731; Lemma 8.3) | 43 (e.g. `unitary-row`, `unitary-row-full`) |
| Proposition 8.4 | Partial rational sum over the torus with adelic unipotent integration | [`tex-partial`](../Dependencies.tsv#L2733) (line 2733; Proposition 8.4) | 84 (e.g. `tor-orthogonality`, `tor-orthogonal-integrable`) |
| Corollary 8.5 | Both main theorems for toric compactifications | [`toric-application`](../Dependencies.tsv#L2829) (line 2829; Corollary 8.5) | 5 (e.g. `toric-translated`, `toric-upper`) |
| Lemma 9.1 | Boundary poles and leading forms for additive homomorphisms | [`rel-leading-form`](../Dependencies.tsv#L2932) (line 2932; Lemma 9.1) | 59 (e.g. `rel-degree`, `rel-fiber-fst`) |
| Proposition 9.2 | Contact conditions for averaging at fixed torus coordinate | [`rel-tubes`](../Dependencies.tsv#L3010) (line 3010; Proposition 9.2) | 55 (e.g. `rel-preimage`, `rel-compact`) |
| Example 9.3 | Biquadratic norm torus and its Brauer condition | No dedicated application row | 221 (e.g. `biquad-square-hensel`, `biquad-zero-residue`) |
| Example 9.4 | Quasi-split unitary Borel subgroup and its constants | [`unitary-example-application`](../Dependencies.tsv#L2951) (line 2951; Example 9.4) | 90 (e.g. `unitary-example-diag`, `unitary-example-bracket`) |
| Theorem 10.1 | Counting on open subsets of a unipotent group for big line bundles | [`big-theorem`](../Dependencies.tsv#L3415) (line 3415; Theorem 10.1) | 131 (e.g. `big-threshold`, `big-local-comparison`; conditional) |
| Proposition 11.1 | Fiber volume asymptotic and normalized local measures | [`big-fibervolume-application`](../Dependencies.tsv#L3402) (line 3402; Proposition 11.1) | 141 (e.g. `big-volume-simplex`, `big-volume-law`; conditional) |
| Proposition 11.2 | Rational fiber count and removal of proper closed subsets | [`big-fiberrational-application`](../Dependencies.tsv#L3412) (line 3412; Proposition 11.2) | 41 (e.g. `big-ball-phase-of-tubes`, `big-rational-of-blocks`; conditional) |
| Corollary 12.1 | Schubert cell counts and boundary coefficients on a Bott–Samelson resolution | No dedicated application row | 0 |
| Corollary 12.2 | Counting on relative cells for big line bundles | No dedicated application row | 0 |
| Proposition 13.1 | Unfolding rational orbits into adelic periods | `hom-unfold-application` open; conditional period reductions checked | 18 |
| Remark 13.2 | Homogeneous spaces and equivariant étale covers in the measure calculation | No dedicated application row | 0 |
| Lemma 13.3 | Brauer sum for rational orbits with connected stabilizer | No dedicated application row | 0 |
| Lemma 14.1 | Invariant lines and associated nonzero effective classes | No dedicated application row | 0 |
| Lemma 14.2 | Comparison of period heights with linear coordinates and uniform error control | No dedicated application row | 0 |
| Lemma 14.3 | Quantitative alternatives for translates at fixed level | No dedicated application row | 0 |
| Theorem 14.4 | Equidistribution of translated measures and stabilizer periods | No dedicated application row | 0 |
| Remark 14.5 | Why sphericity of the stabilizer alone does not suffice | No dedicated application row | 0 |
| Corollary 14.6 | Mean convergence of periods in translated boxes | No dedicated application row | 0 |
| Proposition 15.1 | Uniform smoothed bounds and comparison in (H) | No dedicated application row | 0 |
| Theorem 16.1 | Height upper bounds on spherical orbits | No dedicated application row | 0 |
| Proposition 17.1 | Exceptional set and contributions of boundary orbits | No dedicated application row | 0 |
| Corollary 17.2 | Saturation criterion for the exceptional-set estimate on weak Fano varieties | No dedicated application row | 0 |
| Theorem V0 | Relative canonical height inequality outside a proper closed set | [`v0`](../Dependencies.tsv#L233) (line 233; Lemma A.1 and (18.1)) | 0 |
| Theorem 18.1 | Description and rational polyhedrality of the effective cone in (G) | [`generators`](../Dependencies.tsv#L13) (line 13; §1, Thm 18.1) | 0 |
| Corollary 18.2 | Boundary generation for two-sided compactifications | No dedicated application row | 0 |
| Remark 18.3 | Computing the cone from Plücker orbits and Galois descent | No dedicated application row | 0 |
| Corollary 18.4 | Effective cone criterion using standard matrices in the projective linear case | No dedicated application row | 0 |
| Lemma 19.1 | Squarefree products of ideal norms in ray classes and intervals | No dedicated application row | 0 |
| Lemma 19.2 | Marked prime windows and insertion measures | No dedicated application row | 0 |
| Lemma 20.1 | Local character values at retained contacts and detection of principal characters | No dedicated application row | 0 |
| Definition 21.1 | Admissible box data and squarefree norm condition | No dedicated application row | 0 |
| Definition 21.2 | Depth of a frame in the cusp | No dedicated application row | 0 |
| Theorem 21.3 | Counting in (G) conditional on sublinear cusp depth | Open [`frame-criterion-application`](../Dependencies.tsv#L3609); its separate general-case premise is [`cusp-general`](../Dependencies.tsv#L234) | 0 |
| Corollary 21.4 | Anisotropic case without V₀ and the simplex formula for α | No dedicated application row | 0 |
| Lemma 22.1 | Frame minima versus successive minima of the boundary lattice | Open [`cusp-frame-lattice`](../Dependencies.tsv#L3590) | 0 |
| Theorem 23.1 | Averaged large-gap estimate over one prime | Open [`cusp-avg`](../Dependencies.tsv#L3599) | 0 |
| Lemma 23.2 | Plane height bounds and the contribution of fixed planes | Open [`cusp-fixed-planes`](../Dependencies.tsv#L3591) | 0 |
| Lemma 24.1 | One-position and two-position measure comparisons | Open [`cusp-two-position`](../Dependencies.tsv#L3592) | 0 |
| Lemma 24.2 | Product measure bounds on low-dimensional subvarieties | Open [`cusp-progression`](../Dependencies.tsv#L3593) | 0 |
| Lemma 25.1 | Lower norm bound on tangent vectors across a large gap | Open [`cusp-tangent-gap`](../Dependencies.tsv#L3594) | 0 |
| Proposition 25.2 | Comparison of tangent lattice data and heights on a resolution | Open [`cusp-tangent-compare`](../Dependencies.tsv#L3595) | 0 |
| Lemma 26.1 | Simultaneous resolution for the tangent comparison | Open [`cusp-sim-resolution`](../Dependencies.tsv#L3596) | 0 |
| Lemma 26.2 | Dimension bound under the height inequality | Open [`cusp-dim-bound`](../Dependencies.tsv#L3597) | 0 |
| Proposition 26.3 | Common low-dimensional support for product measures | Open [`cusp-lowdim`](../Dependencies.tsv#L3598) | 0 |
| Proposition 27.1 | Power saving for large cusp depth on admissible boxes | Open [`cusp-initial`](../Dependencies.tsv#L3602) | 0 |
| Definition 28.1 | Regular blocks of primes and bounded frames | No dedicated application row | 0 |
| Theorem 28.2 | Escape of full frames from families of proper subvarieties | No dedicated application row | 0 |
| Corollary 28.3 | Averaged block escape estimate | No dedicated application row | 0 |
| Proposition 29.1 | Convolution at fixed prime power from bounds on reductions | No dedicated application row | 0 |
| Lemma 30.1 | Weight growth under partition refinement | Checked [`entropy-refinement`](../Dependencies.tsv#L3885), in the finite weighted-record formulation with an explicit constant 4 | 13 checked source-tagged declarations |
| Proposition 30.2 | Probability bound for changes of residue weights | Open [`entropy-record-application`](../Dependencies.tsv#L3888); its generic telescope is checked | 2 checked source-tagged reductions |
| Corollary 30.3 | Domination after restricting to controlled residue weights | No dedicated application row | 0 |
| Lemma 31.1 | Representatives and factorwise minima on the adelic quotient | No dedicated application row | 0 |
| Lemma 31.2 | Transitivity and the Hecke estimate at a split prime | No dedicated application row | 0 |
| Proposition 32.1 | Hecke comparison under the last-coset and cost hypotheses | No dedicated application row | 0 |
| Corollary 32.2 | Cutoff estimate for cusp indicators and smooth tests | No dedicated application row | 0 |
| Remark 32.3 | Why uniform marginal weights on the last cosets are insufficient | No dedicated application row | 0 |
| Theorem 33.1 | Improving sublinear cusp control to a power of log B | No dedicated application row | 0 |
| Lemma 33.2 | Joint depth bound in the successive improvement argument | No dedicated application row | 0 |
| Proposition 34.1 | Equidistribution of frames from improved cusp estimates | No dedicated application row | 0 |
| Proposition 35.1 | Decay of the mean-zero test contribution in the semisimple count | No dedicated application row | 0 |
| Remark 35.2 | Adelic volume calculation independent of the cusp estimate | No dedicated application row | 0 |
| Example 36.1 | Blowup of the standard PGL₂ compactification and contributing simplex | No dedicated application row | 0 |
| Proposition 36.2 | Direct cusp bound and counting for the PGL₂ blowup | No dedicated application row | 0 |
| Corollary 37.1 | Boundary and counting formulas for the block embedding | No dedicated application row | 0 |
| Example 37.2 | Smooth quadric and its leading coefficient | No dedicated application row | 0 |
| Example 37.3 | Incidence variety and a uniform height coordinate | No dedicated application row | 0 |
| Example 37.4 | Two blowups of the quadric and the wall cut out by a color | No dedicated application row | 0 |
| Lemma 38.1 | Boundary orbit criterion for membership in the exceptional set | No dedicated application row | 0 |
| Corollary 38.2 | Fano fivefold of symmetric ternary forms and its asymptotic | No dedicated application row | 0 |
| Corollary 39.1 | Counts and exceptional sets for two compactifications of complementary planes | No dedicated application row | 0 |
| Remark 39.2 | Sign lattice and ramification for unordered planes | No dedicated application row | 0 |
| Corollary 40.1 | Upper triangular action and the maximum-norm height count | No dedicated application row | 0 |
| Corollary 41.1 | Summing the maximizing Schubert cells | No dedicated application row | 0 |
| Theorem 42.1 | Strauch–Tschinkel asymptotic for a suitable metrization on a toric bundle | No dedicated application row | 0 |
| Proposition 42.2 | Two Grassmannian bundles with an extra logarithm in the lower bound | No dedicated application row | 0 |
| Proposition 42.3 | Ordered covers, their invariants and the exceptional set | No dedicated application row | 0 |
| Lemma A.1 | From the bounded-degree inequality to relative heights over the ground field | No dedicated application row; related open [`v0`](../Dependencies.tsv#L233) (line 233; Lemma A.1 and (18.1)) | 0 |

## Coverage notes

- The rows for Lemmas 1.2, 1.3, 2.1, 3.2, 3.3, 3.4, 4.2, 5.1, 6.2, 6.3, 8.1–8.4, 9.1 and 9.2 address named inputs or applications. Their source tags match the numbered item, but their descriptions do not by themselves assert every clause of the manuscript statement. Proposition 3.1 has three distinct open rows, including the ramified vanishing clause; Proposition 6.1 has four open application rows.
- `generators` is tagged “§1, Thm 18.1” and supplies finite effective generators and positivity. It does not cover all of Theorem 18.1. `frame-criterion-application` tracks the conditional Theorem 21.3; `cusp-general` tracks its separate (21.2) premise through §§22–27. `v0` specializes an external theorem using Lemma A.1 and (18.1); it is not a dedicated proof of Lemma A.1.
- Section-level open rows such as `nil-main`, `nil-translates`, `rel-averaging`, and `rel-solvable` are not silently assigned to a numbered item. They must be compared with exact manuscript statements and elaborated Lean types before claiming coverage.
- Theorem 2’s moving-direction conclusion is stated for (S) and (H); the fixed compact-interior conclusion covers the stated cases. The general (G) route invokes V₀, while the compact quotient and the PGL₂ blowup have separate routes.

## Unresolved coverage work

Match each inventory statement, including subsidiary conclusions and examples, to a final application declaration. For every paper-level row, discharge its arithmetic or geometric premises and inspect the elaborated declaration type. In particular, Parts III–VI contain many items with no dedicated source-tagged application row.
