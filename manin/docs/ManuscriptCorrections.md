# Manuscript corrections and source questions

This register concerns [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1). TeX line numbers refer to the pinned v1 source identified in [InventoryNotes](InventoryNotes.md). It records proposed manuscript changes, not completed proofs. “Independently checked” means the point was checked against v1 for this project; “audit reported” means it comes from the [independent semantic audit](IndependentSemanticAudit.md) or [literature applicability audit](LiteratureApplicabilityAudit.md) and still needs the stated verification. Lean and register status is tracked separately in [Dependencies.tsv](../Dependencies.tsv).

## Confirmed correction

### MC-01 · Exclude a zero-dimensional open orbit from Theorem 1

- **Location:** v1 TeX lines 241–256 (cases), 269–290 (Picard rank and slice), 313–331 (count and Theorem 1); [Theorem 1](https://arxiv.org/pdf/2612.37749v1#page=8).
- **Evidence and status:** Independently checked, also A-6/F-5 in the semantic audit. In case (H), take a nontrivial simply connected semisimple group and (H=G). The stated hypotheses admit (U=H\backslash G=\operatorname{Spec}F), with (H) connected reductive and ([H,H]=G) spherical on a point. Then (X) is a point, (b=\operatorname{rk}\operatorname{Pic}(X)=0), the slice (\kappa(t)=1) is empty, while (N(B)=1) for sufficiently large (B). The right side of the claimed asymptotic has zero leading coefficient. The trivial group gives analogous edge cases in (S) and, if the trivial group is admitted as semisimple, (G).
- **Proposed manuscript action:** Add “\(\dim U>0\)” to the common hypotheses before Theorem 1 and carry it into Theorem 2. Equivalently, require positive Picard rank here; the dimension formulation states the intended scope directly.
- **Formalization:** Yes. The open `geometry` row already requires rank at least one, so the manuscript should state the restriction used by the formalization.

## Citation and applicability gaps requiring verification

These entries do **not** assert that the mathematical conclusions are false. The proposed wording makes the cited hypothesis or missing comparison explicit.

### MC-02 · Brion's Bott–Samelson results need the split-group passage

- **Location:** v1 TeX lines 3653–3665 and 3684–3700, [Corollary 12.1](https://arxiv.org/pdf/2612.37749v1#page=60).
- **Evidence and status:** Audit reported (12.1-e); the [literature applicability audit, §41](LiteratureApplicabilityAudit.md#geometric-inputs-to-corollary-121) records the precise source scope. [Brion, Propositions 2.2.6–2.2.7](https://arxiv.org/pdf/math/0410240v1#page=26) treat the complex flag model. V1 applies the boundary and canonical formulas to a split semisimple group over (F), including partial flags.
- **Proposed manuscript action:** Add the construction of the (\mathbf P^1)-bundle tower and its boundary over (F), the adjunction induction for the log-canonical identity, and the full-to-partial-flag comparison, or cite a source that states those versions.
- **Formalization:** Yes; `schubert-geometry` and `schubert-coefficient-model` remain open.

### MC-03 · Explain equivariance of the relative-cell resolution

- **Location:** v1 TeX lines 3733–3748, [Corollary 12.2](https://arxiv.org/pdf/2612.37749v1#page=61).
- **Evidence and status:** Audit reported (12.2-d). The cited [Bierstone–Milman resolution](https://ems.press/content/serial-article-files/41043#page=3) is described in the semantic audit as functorial for smooth maps and unchanged off the singular locus; equivariance is an application, rather than a verbatim clause of the cited theorem. Its precise version and hypotheses still need a source check.
- **Proposed manuscript action:** Explain that functoriality applied to the smooth action and projection maps lifts the action, and identify the open cell over which the resolution is unchanged. State separately what boundary control the common refinement requires.
- **Formalization:** Yes; `schubert-relative-geometry` is open.

### MC-04 · Supply uniform presentation data for the point-count bound

- **Location:** v1 TeX lines 1424–1437, [Lemma 3.2](https://arxiv.org/pdf/2612.37749v1#page=24).
- **Evidence and status:** Audit reported (B-8); primary-source comparison remains to be independently repeated. The audit says [Ghorpade–Lachaud, Theorem 11.1](https://arxiv.org/pdf/0808.2169v1) controls its error using bounded presentation type, including the number and degrees of equations, beyond the degrees of the closures and deleted loci mentioned in v1.
- **Proposed manuscript action:** Add a sentence showing that the spread-out family has uniformly bounded presentation type and hence a common constant, including under the twists used in this passage.
- **Formalization:** Yes; the uniform local estimate is an open application input.

### MC-05 · Cite the closed-subgroup/Lie-subalgebra correspondence at its full scope

- **Location:** v1 TeX lines 1967–1970, [§5](https://arxiv.org/pdf/2612.37749v1#page=33).
- **Evidence and status:** Audit reported (C-7). The audit read [Shalika–Tschinkel §2.11](https://arxiv.org/pdf/1501.02399v1) as covering exponential coordinates for a connected unipotent group, without stating that every closed subgroup is connected and corresponds to a Lie subalgebra. Check the published edition or another primary statement before changing the citation.
- **Proposed manuscript action:** Cite a characteristic-zero theorem for *all* closed subgroups of a unipotent group, or include the short exponential/logarithm argument that yields the assertion used here.
- **Formalization:** Yes; the subgroup identification is needed in the §5 application.

### MC-06 · Specify the normalization used with Kaletha in §13

- **Location:** v1 TeX lines 1157–1169 (self-dual measures), 1191–1210 (\(\nu\)), 3975–4045 (Proposition 13.1 and quotient density); [§2](https://arxiv.org/pdf/2612.37749v1#page=20) and [Proposition 13.1](https://arxiv.org/pdf/2612.37749v1#page=66).
- **Evidence and status:** Independently checked as a **literal-convention concern in the cited notes**, not a refutation of their Tamagawa mass theorems. [Kaletha Appendix B](https://www.math.uni-bonn.de/people/kaletha/stfclg.pdf#page=133) constructs local chart measures from self-dual additive measures; [Definition B.0.7 and Example B.0.8](https://www.math.uni-bonn.de/people/kaletha/stfclg.pdf#page=136) also display an explicit discriminant factor and assert unit mass for finite integer rings with the trace character. At a ramified place, the trace-self-dual mass of \(\mathcal O_v\) is instead \(N(\mathfrak d_v)^{-1/2}\). V1 states this latter convention and says the discriminant factor is already included. The [literature audit](LiteratureApplicabilityAudit.md#proposition-131-and-remark-132) gives the conversion to check.
- **Proposed manuscript action:** In §13, say explicitly that the local quotient calculation uses the §2 trace-self-dual measures and hence inserts the global discriminant factor only once. Give the conversion from any unit-volume local convention before invoking Tamagawa masses; keep the character-lattice Lebesgue normalization and the right Haar choice visible.
- **Formalization:** Yes; `hom-measure-normalization` and `hom-right-haar-data` are open. The formalization must establish the actual quotient disintegration rather than assume it.

### MC-07 · Separate the general (G) dependence on \((V_0)\) at the theorem statement

- **Location:** v1 TeX lines 313–331 (disclosure and Theorem 1), 398–445 (Theorem 2), 6337–6368 (use in Lemma 26.2), 7989–8000 (case (G) conclusion); [Theorem 1](https://arxiv.org/pdf/2612.37749v1#page=8).
- **Evidence and status:** The dependence in the introduction and the use in Lemma 26.2 are independently checked in v1. The semantic audit's G-3 comparison with the external [formal source](https://github.com/openai/math) was based on fetched digests, so its statement fidelity and publication assessment remain audit reported. V1 itself says (S), (H), compact (G), and the specified rank-one example avoid \((V_0)\).
- **Proposed manuscript action:** Repeat the conditional status in or immediately after Theorems 1–2: the general case (G) uses the external Theorem A through \((V_0)\), while the listed cases do not. Keep the exact external statement and its specialization to rational points documented near Lemma A.1.
- **Formalization:** Yes; `v0` is open. The case-specific dependency graph must not make (S) or (H) depend on it.

### MC-08 · Distinguish the two constant claims in Theorem 42.1

- **Location:** v1 TeX lines 9542–9563, [Theorem 42.1](https://arxiv.org/pdf/2612.37749v1#page=156).
- **Evidence and status:** Audit reported (J-5), with source comparison still to verify independently. The audit reads [Strauch–Tschinkel, *Height zeta functions of twisted products*, Theorem 1.5](https://math.nyu.edu/~tschinke/papers/yuri/96dec/dec96.pdf) as stating the Peyre-constant identification, but presenting only an outline of proof. It reads [Strauch–Tschinkel, *Height zeta functions of toric bundles over flag varieties*, Theorem 5.6](https://arxiv.org/pdf/alg-geom/9709010v1) as proving an asymptotic with a positive coefficient without that identification. The cited papers and the normalizations of \(\alpha\) must be checked against their exact editions before changing the claim.
- **Proposed manuscript action:** Give separate citations for the asymptotic and for the anticanonical coefficient, state the factorial relation between the source's \(\alpha\) and v1's slice volume, and include or cite the residue computation identifying the coefficient.
- **Formalization:** Yes if Theorem 42.1 is formalized; no current Lean statement of it is recorded in the semantic audit.

### MC-09 · Pin the edition behind “StrTor, §1.7”

- **Location:** v1 TeX line 9600, [flag-fiber discussion](https://arxiv.org/pdf/2612.37749v1#page=158).
- **Evidence and status:** Audit reported (J-6). The audit found only §§1.1–1.4 in the introduction of [arXiv:alg-geom/9709010v1](https://arxiv.org/pdf/alg-geom/9709010v1); the published edition has not been checked.
- **Proposed manuscript action:** Verify §1.7 in the cited edition and name that edition, or replace the section reference with the correct location.
- **Formalization:** No direct dependency; it affects source traceability.

### MC-10 · Scope of the §4 height-variation lemma

- **Location:** v1 TeX lines 1662–1680 (Lemma on variation), 2352 and 2358 (unipotent use).
- **Evidence and status:** Audit reported (C-8), not independently resolved. The lemma appears after a sentence restricting attention to (H) and (G), then is invoked in (S). Its proof may apply verbatim to the unipotent action, but the stated scope is ambiguous.
- **Proposed manuscript action:** Clarify that the same norm-ratio argument applies to right translation by the unipotent group and state the almost-everywhere integral-model condition used there.
- **Formalization:** Yes; the group-height ratio remains an application hypothesis.

## Open mathematical questions

### MC-11 · Highest root in the strongly orthogonal system

- **Location:** v1 TeX lines 7312–7320, [Lemma 31.2](https://arxiv.org/pdf/2612.37749v1#page=120).
- **Evidence and status:** Audit-reported question (I-7), unresolved here. V1 says the highest root “can be used in the strongly orthogonal system” to obtain the product bound. The semantic audit did not verify this against Oh's construction as used by [Gorodnik–Maucourant–Oh §3.1](https://arxiv.org/abs/math/0601127).
- **Proposed manuscript action:** Cite a statement showing the required choice of system, or prove directly that the product associated with the actual system is at least \(q\) for every nonzero dominant Cartan parameter. Preserve the quantifiers needed for the uniform mixing estimate.
- **Formalization:** Yes; Lemma 31.2 and its source input are not yet formalized.

## Maintenance

Move an entry to “resolved” only after the manuscript wording or citation is changed and the supporting source has been checked at the cited edition. A register or Lean change alone does not resolve a manuscript issue. Record a new v1 line or numbered result, a concrete counterexample or source passage, and the effect on the formalization for every added entry.
