# PGL₂ blowup direct cusp reduction — issue #54

Source: [arXiv:2612.37749v1, Proposition 36.2, pp. 136–139](https://arxiv.org/pdf/2612.37749v1#page=136), source TeX 8270–8409. This note records the independently checked scope of `Manin/PGL2BlowupCusp.lean` on `manin/2612-37749-slow-geometry`. It builds on the explicit model in `PGL2BlowupSlice.lean` (issue #53). The [dependency register](../Dependencies.tsv) still marks the general cusp and frame applications open; no shared register file is changed here.

## Verified Lean reductions

* `pgl2CuspColumnLattice a₁ a₂ t` is the **explicit model**
  `a₂ ∣ x` and `a₁ ∣ y − tx`. Its triangular basis has determinant
  `a₁a₂`; the basis range is exactly this model, and its quotient has
  cardinality `a₁a₂` for positive norms. This realizes the CRT lattice
  after the actual local line choices have been identified with a residue
  `t mod a₁`. For squarefree `a₁,a₂` and a **fixed global** `t`, the
  checked primewise-to-global equivalence says this lattice consists
  exactly of vectors satisfying `y=t x` in `ZMod p` at every `p∣a₁`
  and `x=0` in `ZMod p` at every `p∣a₂`. A new finite CRT theorem now
  constructs `t` and the same lattice equivalence from **supplied
  arithmetic slope residues** at the primes of `a₁`. The bounded CRT
  representative is now unique: two natural numbers below `a₁` with
  identical residues at every prime factor are equal, including `a₁=1`.
  Identifying those
  residues with the actual geometric contact lines remains open.
  The column module of any `2×2` matrix over a commutative ring is unchanged
  by right multiplication with a matrix invertible **over that ring**. This
  remains true after any ring-homomorphic reduction, and is now instantiated
  for `ℤ_p → ZMod p`: the reduced column range is well defined on right
  `GL₂(ℤ_p)` cosets. A unit factor in a determinant `π·u` can be removed by
  an explicit right unit over any commutative ring. For an actual `ℤ_p` matrix
  with **supplied** determinant factorization `p·u`, the reduction is now
  nonzero, singular and has one-dimensional column image. For exact
  determinant `p`, the full `ℤ_p` column module is the inverse image of this
  line, and two matrices have the same reduced line exactly when they differ
  by a right `GL₂(ℤ_p)` matrix. Every exact determinant-`p` `ℤ_p` matrix
  is now right equivalent to an explicit vertical or affine p-adic chart.
  Explicit p-adic shears and a Weyl swap then show that the left/right
  `GL₂(ℤ_p)` double orbit of `diag(p,1)` consists exactly of matrices with
  determinant `p·u` for a unit `u`. For nonzero determinants this is now
  equivalent in Lean to `PadicInt.valuation (det g)=1`. The realized
  reduced-line image of exact determinant-`p` matrices is now proved to be
  precisely the displayed `p+1` lines, which label the induced right
  equivalence classes among exact determinant-`p` matrices. For
  the explicit nonvertical chart matrices `[[1,0],[t,a₁]]`, the full integral
  column ranges and right `GL₂(ℤ)` cosets agree exactly when the slopes
  agree modulo `a₁`. Entrywise reduction modulo `p` identifies this
  explicit chart's image with `y=t x`; equality of those reduced lines is
  equivalent to right `GL₂(ℤ)` equivalence of the integral chart lifts.
  At prime `p` this is the proposed `[1:t]` residue line. The matrix
  double-orbit result above does not identify PGL₂ scalar representatives
  or normalize their Haar weights. The explicit vertical lift `diag(p,1)`
  has integral column condition `p∣x`, reduces to the line `[0:1]`, and is
  distinct from every nonvertical chart line and integral right coset
  when `p` is prime. The resulting displayed family has exactly `p`
  affine reduced lines and one vertical reduced line, hence `p+1` in all.
  Every nonzero vector over the prime residue field spans one of these
  displayed lines. For an arbitrary integral `2×2` matrix of determinant
  exactly `p`, its entrywise reduction has determinant zero but is nonzero.
  Its reduced column image has dimension one over `ZMod p` and equals
  one of the displayed `p+1` chart lines. For every integral matrix
  of determinant exactly `+p`, its **full integer column lattice** is now
  the inverse image of that reduced line under coordinatewise reduction.
  Two such integer matrices have the same reduced image line exactly when
  they differ by a right `GL₂(ℤ)` matrix. Every exact determinant-`+p`
  integral matrix is now right equivalent to a displayed vertical or
  nonvertical chart. The left/right `GL₂(ℤ)` double orbit of
  `diag(p,1)` now has an exact integral characterization: its elements are
  precisely the matrices with determinant `+p` or `−p`. Extending this to the actual local PGL₂ double
  coset remains open. Integral lower shears act
  transitively on the displayed affine charts from the left; a Weyl swap
  carries the vertical chart to the zero-slope chart with a right unit
  correction.
* A nonzero vertical vector in the model has `a₁ ∣ y`, hence cannot have
  integer absolute value below any radius `R<a₁`. The new
  `pgl2_cusp_no_short_vertical_real` proves the same exclusion directly for
  the manuscript's real radius and `|(y:ℝ)|≤R`; the argument includes
  `a₂=1`. `pgl2_cusp_radius_below_a₁` shows `u√(a₁a₂)<a₁` for positive
  `a₁`, `a₂<a₁` and `u≤1`. The admissible-box comparison that eventually
  supplies `a₂<a₁` remains open. These results do not substitute the
  separate `ℙ³` line law.
* The uniform `p`-line model has total mass one and one selected line has
  mass `1/p`. The new finite-field incidence model
  `pgl2CuspAffineMatches x y` proves that a residue vector with `x≠0`
  lies on at most one affine line `[1:t]`, so its uniform slope mass is
  at most `1/q` for a field of size `q`; a vector with `x=0,y≠0` lies
  on none. The exact trichotomy is now checked: for `x≠0`, the unique
  slope is `y/x` and the mass is exactly `1/q`; the zero vector has
  mass one. `pgl2_cusp_contact_product_bound` combines per-prime
  `w_i≤1/q_i` with `a₁=e∏q_i` to get `contact≤e/a₁`, but explicitly
  assumes `contact≤∏w_i`. These are finite-field and product-law
  reductions, not a proof that geometric contact cosets have the
  uniform distribution or that their events multiply over primes.
  `pgl2_cusp_contact_primefactor_bound` now proves the integer product
  factorization from squarefree `a₁` and `e∣a₁`, with the index set
  fixed to the prime factors of `a₁/e`; local weights and their product
  bound remain explicit premises. The surviving-prime lemmas further
  show, for `e=gcd(x,y,a₁)`, that a prime of `a₁/e` cannot divide
  both coordinates, so the reduction in `ZMod p` is nonzero and its
  **uniform affine-slope model** mass is at most `1/p`.
* `pgl2_cusp_model_candidate_count` bounds the number of **actual integer
  columns in the explicit model** with `x≠0`, `gcd(x,y,a₁)=e`, and both
  coordinates in `[-R,R]` by `6R²/(e²a₂)`. The proof combines `e∣x,y`
  with `a₂∣x` using coprimality of `a₁,a₂`, injects the resulting pairs
  into a quotient rectangle, and proves its exact cardinality. It includes
  `y=0`, `a₂=1`, and `R<ea₂`, where the candidate set is empty. A Euclidean
  disk is contained in this square. `pgl2_cusp_disk_mem_candidates` proves
  this inclusion at the integer floor of any nonnegative real disk radius;
  `pgl2_cusp_model_candidate_count_real` retains the same constant 6.
  Identification of the model with actual contact cosets remains open.
* `pgl2_cusp_divisor_union_bound` proves the exact algebraic aggregation
  from the two per-divisor hypotheses
  `count(e) ≤ 6R²/(e²a₂)` and `contact(e) ≤ e/a₁`, with
  `R²=u²a₁a₂`, to `6u²∑_{e∣a₁}1/e`. Its finite divisor set is abstract;
  the positive-divisor specialization is proved below. The two per-divisor
  bounds still require the actual contact law.
* `pgl2_cusp_divisor_reciprocal_le` proves the explicit finite bound
  `∑_{e∣a₁}1/e ≤ 1+log a₁`, including `a₁=1`. The specialized
  `pgl2_cusp_divisor_sum_log_bound` applies this to the positive-divisor
  union and gives `6u²(1+log a₁)` from the same two per-divisor premises.
  `pgl2_cusp_counted_divisor_sum_log_bound` now discharges the count premise
  using the explicit divisibility superset and real-radius floor. It still
  assumes the normalized contact-probability bound `contact(e)≤e/a₁` and
  bounds a weighted superset count, not the actual short-vector event mass. It
  does not prove the uniform polynomial bound on `a₁` needed over admissible
  boxes. Once that bound has the form `a₁≤C B^N` with fixed `C>0,N≥0`, the new
  `pgl2_cusp_log_loss_uniform` proves `1+log a₁≤B^η` for every fixed `η>0`
  after one threshold independent of `a₁`. The composed
  `pgl2_cusp_counted_divisor_uniform` now gives the explicit
  `6u²B^η` bound for the weighted divisibility-square superset, uniformly
  over all norm pairs, radii and contact functions satisfying its stated
  radius, polynomial-box and per-divisor contact premises.
* `pgl2_cusp_depth_tail_of_short_tail` transfers a short-vector mass bound
  to the depth event on a finite contact fiber when a uniform frame
  comparison gives `D≤2log(1/u)+C` off the short event.
  `pgl2_cusp_threshold` checks the final threshold arithmetic. Both
  arguments keep their geometric and probability premises visible.

The source contains no `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe` proof shortcut. None of its declarations identifies the model with the actual adelic frame or claims Proposition 36.2.

## Exact outstanding proof obligations

1. **Box and norm data.** For every fixed admissible datum of Definition 21.1 (margin `ζ>0`, interval shapes, ray classes, exceptional places, level and fixed cosets), and every sufficiently large `B`, produce the actual pairs of coprime squarefree norms `a₁,a₂` in the prescribed intervals. Prove `a₁/a₂ ≥ c B^ζ` and `a₁a₂ ≤ C B^{2/ζ}` with fixed positive `c,C`, uniformly over the box. Derive `a₂<a₁` for large `B`; the checked radius lemma then gives `u√(a₁a₂)<a₁` for all `0<u≤1`.
2. **Contact cosets.** At each moving `p∣a₁`, classify primitive determinant-valuation-one matrices in `K_p diag(p,1) K_p` modulo right `K_p` by the reduced column line. Right-invariance of the full column module and of the actual `ℤ_p → ZMod p` reduced column range is checked; a determinant `p·u` with supplied unit `u` can be right-normalized to determinant `p`. Injective matrices with equal full column modules now differ by an invertible right matrix. The explicit nonvertical chart is now classified by its slope modulo `a₁`, and equality of its reduced column lines has the same criterion. The vertical chart is now checked separately, and the displayed lines exhaust spans of nonzero residue vectors. Arbitrary integral matrices with determinant exactly `+p` now reduce to one of these lines. For integral matrices with determinant exactly `+p`, the full integer column lattice and right `GL₂(ℤ)` equivalence are now determined by the reduced line. Every exact determinant-`+p` integral matrix is now right equivalent to one of the displayed charts. The left/right `GL₂(ℤ)` double orbit of `diag(p,1)` is now equivalent to exact determinant `+p` or `−p`, using an integral sign-correction unit for the latter. For actual `ℤ_p` matrices with an explicitly supplied `det g=p·u` factorization, reduction now has a nonzero rank-one column image. For exact determinant `p` over `ℤ_p`, full column-module membership is now the inverse image of the reduced line, and equality of reduced lines is equivalent to right `GL₂(ℤ_p)` equivalence. Every exact determinant-`p` `ℤ_p` matrix is now right equivalent to one of the actual p-adic vertical or affine charts. The actual `GL₂(ℤ_p)` matrix double orbit of `diag(p,1)` is now characterized exactly by determinant `p·u` with `u` a unit, using explicit p-adic shear/swap units. The nonzero determinant valuation-one condition is now equivalent to the `p·u` factorization and to membership in this matrix double orbit. The induced right equivalence classes among exact-`p` matrices have exactly `p+1` reduced-line labels. The missing bridge is passing to `PGL₂(ℚ_p)` scalar classes and `K_p` cosets, and identifying the blowup labels and equal Haar masses. Identify the normalized label-1 coset law with the `p` nonvertical lines `[1:t]`, each of mass `1/p`. The finite-field incidence lemmas handle one line once this identification is made. At each `p∣a₂`, identify label 2 with the vertical line `[0:1]` of mass one. Prove independence over distinct primes and identify the actual local slopes with a finite arithmetic residue assignment; the checked CRT theorem then selects one global `t mod a₁` and identifies the resulting congruence lattice with `pgl2CuspColumnLattice`. Supply the manuscript's coprimality of `a₁,a₂` when matching the disjoint label supports. For any fixed-open restriction, prove one event-wide domination by `∏_{p∣a₁a₂}(1+C/p)`, with `∀η>0, ∃B₀, ∀B≥B₀` and all admissible pairs, this factor at most `B^η`. The local chart and normalized measure, rather than only the abstract finite-field calculation, must supply this law.
3. **Short-vector event.** The explicit model now proves the nonvertical candidate count, divisibilities, absent-candidate case, real-disk-to-integer-square bridge, and surviving-prime nonzero residue, including `y=0`. Identify the actual local coset lattice with this model and prove the event probability `e/a₁` using the normalized, independent local contact law. Combine these with vertical exclusion. Prove the admissible-box polynomial norm bound and apply `pgl2_cusp_counted_divisor_uniform` to get the `B^{o(1)}` factor **uniformly** for the weighted candidate superset. The whole actual short event must then have mass `O(u²B^{o(1)})`, uniformly in the allowed norms, including `a₂=1`.
4. **Adjoint frame.** For every chosen column lattice of index `A`, construct a reduced integral basis with `∥L∥≪A/m`, `∥L⁻¹∥≪1/m`, and first minimum of `L sl₂(ℤ)L⁻¹` at least `c m²/A`. Identify it with the actual `Ad(Y₀)Λ_s` in (21.1) at moving primes. At fixed places prove bounded-denominator comparison in both directions, uniform in `a₁,a₂` and all line choices. This yields the explicit `D≤2log(1/u)+C` premise used by the Lean tail transfer.
5. **Uniform box tail and manuscript application.** For each fixed `ε>0`, choose `u=B^(−ε/4)` and prove the previous estimates on **every** admissible box: the exceptional mass is `O(B^(−ε/2+o(1)))` and the complement has `D≤ε log B` for sufficiently large `B`. Average using the manuscript's equal tuple weights and normalized contact product, then prove (21.2) in the exact form of Definition 21.1. Only then invoke the conditional Theorem 21.3 for frame convergence, counting, joint equidistribution, and the metric-specific constant. The constant `1/ζ(3)` requires the separate actual height and adelic volume comparison.

The existing [iPad cusp audit](IpadPGL2CuspApplicabilityAudit.md) supplies the paper-level derivation and checks the cited metric. This file records the Lean boundary: Proposition 36.2 and the conditional manuscript applications remain **open** until obligations 1–5 are discharged in the actual geometric data.

## Logarithmic divisor checkpoint

Direct Lean 4.19.0 `lake env lean Manin/PGL2BlowupCusp.lean` and `lake env lean -o /private/tmp/manin-geometry-olean/Manin/PGL2BlowupCusp.olean Manin/PGL2BlowupCusp.lean` passed serially with `LEAN_NUM_THREADS=1` and the prebuilt unchanged-import overlay. An import-based `#print axioms` probe on both new theorem names reported only `propext`, `Classical.choice`, and `Quot.sound`. A forbidden-token scan of the owned Lean file and `git diff --check` passed. Separate read-only mathematical and proof/type reviews checked the logarithmic divisor estimate and its specialization, including the `a₁=0,1` edge cases. These checks do not include a full Lake build or the central `Audit.lean` collector, which has no registration for this worker addition.

## Integer candidate-count checkpoint

Direct Lean 4.19.0 `lake env lean -o /private/tmp/manin-geometry-olean/Manin/PGL2BlowupCusp.olean Manin/PGL2BlowupCusp.lean` passed serially with `LEAN_NUM_THREADS=1` after the new count lemmas were added, with no diagnostics. An import-based `#print axioms` probe on all eight new named theorems passed; each uses only `propext`, `Classical.choice`, and `Quot.sound`. A forbidden-token scan and `git diff --check` passed. Separate read-only mathematical and Lean statement reviews checked the constant 6, coprimality, the `y=0` and `R<ea₂` endpoints, and confirmed that the result counts finite model vectors without assuming the desired bound. They identified the same remaining real-radius, local-coset and contact-weight bridges above. Full Lake build and central `Audit.lean` were not run because this worker module is not in the root import or dependency register.

## Real-radius and counted-superset checkpoint

Direct Lean 4.19.0 `lake env lean -o /private/tmp/manin-geometry-olean/Manin/PGL2BlowupCusp.olean Manin/PGL2BlowupCusp.lean` passed serially with `LEAN_NUM_THREADS=1` after the five real-radius and counted-superset theorems were added, with no diagnostics. Import-based `#print axioms` on all five reported only `propext`, `Classical.choice`, and `Quot.sound`. The forbidden-token scan and `git diff --check` passed. Separate read-only mathematical and Lean statement reviews checked the floor-radius inclusion, constant 6, and the exact remaining contact-probability premises. They confirmed that the summed expression is a weighted divisibility-superset count, not an identified geometric event mass. Full Lake build and central `Audit.lean` were not run because this worker module is not in the root import or dependency register.

## Real-radius vertical exclusion checkpoint

`pgl2_cusp_no_short_vertical_real` removes the integer-radius restriction from the model's vertical exclusion. It assumes only `R<a₁`, a nonzero vertical coordinate, its real absolute-value bound and membership in the explicit column lattice. The model still needs identification with the actual contact-coset lattice, and the admissible-box proof of eventual `a₂<a₁` remains external. Direct serial Lean 4.19.0 on the owned module with `LEAN_NUM_THREADS=1` and a temporary `.olean` passed without diagnostics. The axiom, forbidden-token, diff and independent review results for this checkpoint are recorded with its publication.

## Radius comparison checkpoint

`pgl2_cusp_radius_below_a₁` proves the elementary square-root inequality under `0<a₁`, `a₂<a₁` and `u≤1`, including `a₂=1`. The remaining box input is precisely the uniform eventual strict norm ordering. Direct serial Lean 4.19.0 on the owned module with `LEAN_NUM_THREADS=1` and temporary output passed without diagnostics. Axiom, token, diff and independent review results are recorded with publication.

## Finite-field line incidence checkpoint

The three results in this earlier checkpoint formalized the local calculation after replacing a geometric label-1 contact coset by a uniformly selected slope: at most one slope when the horizontal coordinate is nonzero, no slope for a nonzero vertical residue, and a mass bound `1/|k|`. They did not identify the actual local Haar law or assemble the primewise events into the bound `e/a₁`; the later conditional product reduction is recorded below. Direct serial Lean on the owned module with `LEAN_NUM_THREADS=1` and temporary output passed without diagnostics. Axiom, token, diff and independent review results are recorded with publication.

## Exact local mass and conditional contact product checkpoint

The new singleton theorem records the exact slope `t=y/x` when `x≠0`, hence exact model mass `1/|k|`. The zero vector lies on every affine line and has mass one; `x=0,y≠0` still has mass zero. For a finite index set, `pgl2_cusp_contact_product_bound` turns nonnegative local weights `w_i≤1/q_i`, the factorization `a₁=e∏q_i`, and the explicit **product-law premise** `contact≤∏w_i` into `contact≤e/a₁`. The empty index set gives `a₁=e` and `contact≤1`. The type does not require `q_i` to be distinct primes or identify the index set with the surviving prime support; those identifications and actual local uniformity, CRT and Haar independence remain open. Direct serial Lean 4.19.0 with `LEAN_NUM_THREADS=1`, the unchanged-import overlay, and a temporary `.olean` passed with no diagnostics. The first attempt without the overlay failed at import resolution before checking the source; rerunning with the pinned import overlay passed. Import-based `#print axioms` on all four new declarations found only `propext`, `Classical.choice`, and `Quot.sound`. A forbidden-token scan and `git diff --check` passed. Two independent read-only reviewers checked the slope orientation, zero-residue and empty-product edges, and the explicit product-law premise; neither edited files nor ran Lean. No full Lake build or central `Audit.lean` ran for this worker-only module.

## Squarefree surviving-prime checkpoint

`pgl2_cusp_contact_primefactor_bound` removes the abstract factorization hypothesis from the preceding product theorem: if `a₁` is squarefree and `0<e∣a₁`, then the product over `primeFactors(a₁/e)` is exactly `a₁/e`. This includes `a₁=e=1`, where the prime set is empty and the bound is `contact≤1`. To apply the result to a vector, the next checkpoint identifies `e=gcd(x,y,a₁)` and proves the surviving residues are nonzero. Identifying the actual geometric contact cosets with the uniform affine slopes and establishing local Haar weights and CRT/Haar product law remain open. Direct serial Lean 4.19.0 with the pinned import overlay, `LEAN_NUM_THREADS=1`, and temporary `.olean` passed without diagnostics after a one-line simplification of `id`; an earlier attempt stopped at that rewrite and was corrected. Import-based `#print axioms` on the new theorem reported only `propext`, `Classical.choice`, and `Quot.sound`. Forbidden-token and `git diff --check` scans passed. Two independent read-only reviews verified the factorization, empty-product edge and exact remaining premises; neither edited files nor ran Lean. No full project build or central audit ran for this worker-only module.

## Surviving-prime residue checkpoint

For the **actual integer gcd** `e=gcd(x,y,a₁)` and squarefree `a₁`, `pgl2_cusp_surviving_prime_nonzero` proves that any `p∈primeFactors(a₁/e)` cannot divide both coordinates. `pgl2_cusp_surviving_residue_nonzero` translates this into a nonzero vector in `ZMod p`. With the prime-field instance, `pgl2_cusp_surviving_affine_mass_le` bounds the uniform affine-slope incidence mass by `1/p`: the nonzero horizontal case has one slope and the nonzero vertical case has none. The latter theorem carries `[Fact p.Prime]`, which follows from its prime-factor membership hypothesis at application sites. These results connect the gcd classification to the finite-field model; they do not identify that model with the actual blowup contact cosets or prove the CRT/Haar product law. Direct serial Lean 4.19.0 with the pinned import overlay, `LEAN_NUM_THREADS=1`, and temporary `.olean` passed with no diagnostics after adding the explicit `Mathlib.Algebra.Field.ZMod` import; an earlier attempt without that import failed to synthesize the prime-field instance. Import-based `#print axioms` on all three new theorems reported only `propext`, `Classical.choice`, and `Quot.sound`. Forbidden-token scan and `git diff --check` passed. Two independent read-only reviews verified the gcd, residue and line-orientation arguments and the exact application gap; neither edited files nor ran Lean. No full project build or central audit ran for this worker-only module.

## Squarefree primewise lattice checkpoint

For any squarefree `n`, `pgl2_cusp_squarefree_dvd_of_prime_dvd` proves that divisibility of an integer by every prime factor of `n` implies divisibility by `n`. Applying it separately to `a₁` and `a₂`, `pgl2_cusp_local_lines_iff_lattice` identifies the explicit column lattice with the full set of primewise divisibility conditions. `pgl2_cusp_zmod_lines_iff_lattice` expresses these conditions as `y=t*x` in `ZMod p` for each `p∣a₁` and `x=0` for each `p∣a₂`, with one **already chosen global** slope `t`. Modulus one gives a vacuous local condition. The types do not assume `a₁.Coprime a₂`; the manuscript's disjoint label supports must be supplied at application time. This is the CRT target lattice, not the selection of `t` from geometric line labels or a proof of the contact-coset law. Direct serial Lean 4.19.0 with `LEAN_NUM_THREADS=1`, the pinned import overlay and temporary `.olean` passed without diagnostics after a tactic annotation fix; the first attempt stopped at two ambiguous `by` terms and was corrected. Import-based `#print axioms` on all three new theorems reported only `propext`, `Classical.choice`, and `Quot.sound`. Forbidden-token scan and `git diff --check` passed. Two independent read-only reviews checked the orientations, modulus-one and common-prime cases, and exact remaining CRT/geometry premises; neither edited files nor ran Lean. No full project build or central audit ran for this worker-only module.

## Finite CRT slope checkpoint

For squarefree `a₁` and **any supplied arithmetic slope assignment** `slope(p):ℕ` at its prime factors, `pgl2_cusp_squarefree_crt_slopes` produces an integer `0≤t<a₁` with the prescribed residue in every `ZMod p`. `pgl2_cusp_crt_lines_lattice` combines this with the squarefree `a₂` vertical conditions, uniformly for **all integer vectors** `(x,y)`. The modulus-one case has empty prime support and yields `t=0`. The theorem neither constructs the geometric blowup contact cosets nor proves that their actual normalized lines have these residues or independent Haar weights. It does not assume `a₁.Coprime a₂`, which the manuscript's disjoint labels require separately. Direct serial Lean 4.19.0 with `LEAN_NUM_THREADS=1`, pinned import overlay and temporary `.olean` passed without diagnostics after replacing an unavailable `on` notation with an explicit pairwise function; the first attempt stopped at that notation. Import-based `#print axioms` on both new theorems found only `propext`, `Classical.choice`, and `Quot.sound`. The first forbidden-token scan matched an ordinary word in a source comment; that word was removed, and the final scan and `git diff --check` passed. Two independent read-only reviews checked the CRT construction, quantifier order, line orientation and modulus-one/common-prime edges; neither edited files nor ran Lean. No full project build or central audit ran for this worker-only module.

## Bounded CRT uniqueness checkpoint

`pgl2_cusp_squarefree_slopes_injective` proves that the residues at every prime factor of squarefree `a₁` determine **at most one** natural representative in `[0,a₁)`. Combined with the preceding CRT existence theorem, the arithmetic slope representative is unique, even for `a₁=1`. The statement does not identify the actual geometric cosets with these slopes, or establish their normalized Haar law and independence. Direct serial Lean 4.19.0 on the owned module with `LEAN_NUM_THREADS=1`, pinned import overlay and temporary `.olean` passed with no diagnostics. An import-based `#print axioms` on the new theorem reported only `propext`, `Classical.choice`, and `Quot.sound`; the exact forbidden-token scan and `git diff --check` passed. Two independent read-only reviewers checked the proof, modulus-one edge and exact premise scope; neither edited files nor ran Lean. Full Lake build and central `Audit.lean` were not run for this worker-only module.

## Uniform logarithmic loss checkpoint

`pgl2_cusp_log_loss_uniform` takes fixed real constants `C>0`, `N≥0`, `η>0` and produces one sufficiently-large-`B` threshold such that **every** positive integer `a₁≤C B^N` satisfies `1+log a₁≤B^η`. This converts the explicit divisor-sum logarithm into the manuscript's subpower loss once the actual admissible-box geometry proves its polynomial norm bound. The theorem does not prove that box bound, identify the geometric contact law or establish the short-event/cusp tail. Direct serial Lean 4.19.0 on the owned module with `LEAN_NUM_THREADS=1`, pinned import overlay and temporary `.olean` passed without diagnostics. The first attempt used incorrect namespaces for two Mathlib asymptotic lemmas; the second had a redundant tactic after `field_simp`; both were corrected before the passing check. An import-based `#print axioms` reported only `propext`, `Classical.choice`, and `Quot.sound`. The forbidden-token scan and `git diff --check` passed. Two independent read-only reviews verified the uniform quantifiers, endpoint and premise scope; neither edited files nor ran Lean. Full Lake build and central `Audit.lean` were not run for this worker-only module.

## Uniform counted-superset checkpoint

`pgl2_cusp_counted_divisor_uniform` combines the exact finite candidate count, positive-divisor sum and uniform logarithmic estimate. For fixed `C>0`, `N≥0`, `η>0`, one sufficiently-large-`B` threshold works for **every** positive norm pair `a₁,a₂`, real `R≥0,u`, and contact function satisfying `R²=u²a₁a₂`, `a₁≤CB^N`, `0≤contact(e)≤e/a₁` for every positive divisor `e∣a₁`. The weighted count of the divisibility-square superset is then at most `6u²B^η`. The theorem does not assert that this superset equals the actual short-vector event or prove the geometric contact law, admissible-box bound, fixed-open loss or adjoint-frame comparison. Direct serial Lean 4.19.0 on the owned module with `LEAN_NUM_THREADS=1`, pinned import overlay and temporary `.olean` passed without diagnostics. An import-based `#print axioms` reported only `propext`, `Classical.choice`, and `Quot.sound`; the forbidden-token scan and `git diff --check` passed. Two independent read-only reviewers verified the coefficient, uniform quantifier order and exact remaining premises; neither edited files nor ran Lean. Full Lake build and central `Audit.lean` were not run for this worker-only module.

## Right-coset column invariant checkpoint

`pgl2_cusp_column_range_right` proves `range(toLin' (g*h)) = range(toLin' g)` for any `2×2` matrices over a commutative ring when `h` is invertible **over that ring**. Thus an integral or residue right `GL₂` operation preserves the column module; after reduction, its image line is a candidate invariant of the local right coset. No converse classification, primitive determinant-one-valuation condition, PGL₂ scalar choice, left-compact transitivity or Haar normalization is proved. Direct serial Lean 4.19.0 on the owned module with `LEAN_NUM_THREADS=1`, pinned import overlay and temporary `.olean` passed without diagnostics. An import-based `#print axioms` reported only `propext`, `Classical.choice`, and `Quot.sound`; the forbidden-token scan and `git diff --check` passed. Two independent read-only reviewers checked the multiplication orientation and exact remaining local geometry; neither edited files nor ran Lean. Full Lake build and central `Audit.lean` were not run for this worker-only module.


## Full-column-module converse checkpoint

`pgl2_cusp_column_range_converse` says that injective `2×2` column maps over any commutative ring with **equal full column ranges** differ by right multiplication by a unit matrix over that ring. It constructs a linear equivalence through the common range and converts the equivalence and its inverse to matrices. This does not turn equality of reduced mod-`p` lines into equality of full local lattices; that requires the primitive determinant-valuation-one hypothesis and a local lattice classification. PGL₂ scalars, left action, Haar masses and the blowup contact law remain open. Direct serial Lean 4.19.0 with `LEAN_NUM_THREADS=1`, pinned unchanged-import overlay and a temporary `.olean` passed without diagnostics. An import-based `#print axioms` reported only `propext`, `Classical.choice`, and `Quot.sound`. Two independent read-only reviews confirmed the arbitrary-ring statement, multiplication orientation and remaining geometric gap; neither edited files nor ran Lean. The forbidden-token scan and `git diff --check` passed. No full Lake build or central `Audit.lean` ran for this worker-only module.


## Explicit nonvertical chart right-coset checkpoint

For `pgl2CuspBasis a₁ 1 t = [[1,0],[t,a₁]]`, `pgl2_cusp_chart_slope_right` constructs the unipotent integral right matrix `[[1,0],[q,1]]` when `u−t=a₁q`. `pgl2_cusp_chart_range_iff` shows equality of the **full integral column ranges** exactly when `a₁∣u−t`, and `pgl2_cusp_chart_right_iff` gives the same criterion for equality modulo right `GL₂(ℤ)`. These statements include `a₁=0` and `a₁=1`; the intended local chart uses a prime `a₁=p>0`. They do not classify arbitrary `K_p diag(p,1) K_p` representatives, prove a PGL₂ scalar normalization, or establish the Haar law. Direct serial Lean 4.19.0 with `LEAN_NUM_THREADS=1`, pinned unchanged-import overlay and a temporary `.olean` passed without diagnostics. Import-based `#print axioms` on all three results reported only `propext`, `Classical.choice`, and `Quot.sound`. Two independent read-only reviews confirmed the chart algebra, the `a₁=0,1` endpoints and the remaining local geometry; neither edited files nor ran Lean. The forbidden-token scan and `git diff --check` passed. No full Lake build or central `Audit.lean` ran for this worker-only module.


## Reduced chart line checkpoint

`pgl2CuspReducedChart p t` is the entrywise `ZMod p` reduction of the integral chart `[[1,0],[t,p]]`. Its matrix is `[[1,0],[t,0]]`; `pgl2_cusp_reduced_chart_mem` proves that its column image is exactly the module `y=t x`. The image modules for `t,u` agree exactly when their residues agree in `ZMod p`. `pgl2_cusp_reduced_line_right_iff` combines this with the integral chart classification: equality of the **reduced chart column lines** is equivalent to a right `GL₂(ℤ)` change of basis between these two explicit lifts. The statements hold for every modulus `p`; at prime `p` the image is a one-dimensional line over the residue field. This does not show that every representative of the actual local double coset is one of these integral charts or the vertical chart, or prove PGL₂ normalization, transitivity, Haar weighting and the blowup contact law. Direct serial Lean 4.19.0 with `LEAN_NUM_THREADS=1`, pinned unchanged-import overlay and a temporary `.olean` passed without diagnostics. Import-based `#print axioms` on all four new theorems reported only `propext`, `Classical.choice`, and `Quot.sound`. Two independent read-only reviewers checked matrix reduction, line orientation, `p=0,1` and the chart-only scope; neither edited files nor ran Lean. The forbidden-token scan and `git diff --check` passed. No full Lake build or central `Audit.lean` ran for this worker-only module.


## Vertical chart separation checkpoint

`pgl2CuspVerticalChart p=diag(p,1)` is the integral vertical lift, equal to `pgl2CuspBasis 1 p 0`; its full column lattice is exactly `p∣x`. Entrywise reduction gives `diag(0,1)` over `ZMod p`, with column module `x=0`. For prime `p`, `pgl2_cusp_reduced_chart_ne_vertical` proves this reduced line is distinct from every nonvertical `[1:t]` chart; `pgl2_cusp_chart_ne_vertical_right` separately proves the integral vertical lift is not a right `GL₂(ℤ)` translate of any such nonvertical lift. This establishes separation among the displayed charts only. Exhausting arbitrary `K_p diag(p,1) K_p` representatives, PGL₂ scalar normalization, left compact transitivity, contact labels and equal normalized Haar masses remain open. Direct serial Lean 4.19.0 with `LEAN_NUM_THREADS=1`, pinned unchanged-import overlay and a temporary `.olean` passed without diagnostics. Import-based `#print axioms` on all six new theorems reported only `propext`, `Classical.choice`, and `Quot.sound`. Two independent read-only reviews confirmed the integral and reduced orientations, prime disjointness and `p=0,1` scope; neither edited files nor ran Lean. The forbidden-token scan and `git diff --check` passed. No full Lake build or central `Audit.lean` ran for this worker-only module.


## Finite displayed-chart line count checkpoint

At a prime `p`, `pgl2CuspAffineChartLines p` is the set of reduced column modules from one explicit nonvertical integral chart representative for each `s:ZMod p`. `pgl2_cusp_affine_chart_line_count` proves that this family has exactly `p` distinct members. `pgl2_cusp_vertical_not_affine_chart_lines` excludes the displayed vertical module; `pgl2_cusp_all_chart_line_count` therefore gives `p+1` distinct **displayed chart** lines. This count alone is not an exhaustion theorem for the actual `K_p diag(p,1) K_p / K_p`, and it proves no left-compact transitivity, normalized Haar mass, blowup contact restriction or primewise independence. Direct serial Lean 4.19.0 with `LEAN_NUM_THREADS=1`, pinned unchanged-import overlay and a temporary `.olean` passed without diagnostics. Import-based `#print axioms` on the three new theorems reported only `propext`, `Classical.choice`, and `Quot.sound`. Two independent read-only reviews checked the canonical residue representatives, injectivity, `p=2` and the precise scope; neither edited files nor ran Lean. The forbidden-token scan and `git diff --check` passed. No full Lake build or central `Audit.lean` ran for this worker-only module.


## Projective residue-line exhaustion checkpoint

`pgl2_cusp_reduced_chart_range_span` and `pgl2_cusp_reduced_vertical_range_span` identify the displayed reduced column modules with spans of `(1,t)` and `(0,1)`. For prime `p`, `pgl2_cusp_nonzero_span_in_chart_lines` proves that **every nonzero vector** in `(ZMod p)^2` spans a member of the `p+1` displayed-line family: if its first coordinate vanishes it is vertical; otherwise its normalized slope is `v₁/v₀`. This completes the elementary projective-line classification over the residue field. It does not show that arbitrary determinant-valuation-one local matrices reduce to a nonzero rank-one image, identify their full `ℤ_p` lattices or PGL₂ right cosets, or prove Haar/contact measures. Direct serial Lean 4.19.0 with `LEAN_NUM_THREADS=1`, pinned unchanged-import overlay and a temporary `.olean` passed without diagnostics. Import-based `#print axioms` on all three new theorems reported only `propext`, `Classical.choice`, and `Quot.sound`. Two independent read-only reviews checked the affine and vertical normalization, prime and `p=2` scope, and remaining local geometry; neither edited files nor ran Lean. The first full-file Lean attempts on a draft stalled in `ext`; they were interrupted, the proof was narrowed to `Submodule.ext`, and the final direct check passed. The forbidden-token scan and `git diff --check` passed. No full Lake build or central `Audit.lean` ran for this worker-only module.


## Determinant-prime reduction checkpoint

`pgl2CuspReduceMatrix p g` reduces an arbitrary integral `2×2` matrix entrywise to `ZMod p`. `pgl2_cusp_reduce_det` checks that determinant commutes with this reduction. For prime `p` and the exact integral equality `det g=p`, `pgl2_cusp_reduce_det_prime` proves that the reduction has determinant zero **and is not the zero matrix**. If every entry reduced to zero, each entry would be divisible by `p`, forcing `p²∣det g=p` and then `p∣1`, a contradiction. The statement does not itself prove that the image is rank one, identify which displayed line it is, or handle arbitrary `ℤ_p` representatives and PGL₂ scalar choices. It carries no Haar or blowup-contact conclusion. Direct serial Lean 4.19.0 with `LEAN_NUM_THREADS=1`, pinned unchanged-import overlay and a temporary `.olean` passed without diagnostics after correcting a draft rewrite and divisibility witness. Import-based `#print axioms` on both new theorems reported only `propext`, `Classical.choice`, and `Quot.sound`. Two independent read-only reviews checked the exact `+p` determinant hypothesis, `p=2`, and the remaining valuation-one gap; neither edited files nor ran Lean. The forbidden-token scan and `git diff --check` passed. No full Lake build or central `Audit.lean` ran for this worker-only module.


## Integral determinant-prime image-line checkpoint

For prime `p`, `pgl2_cusp_singular_range_finrank` proves that any **nonzero singular** matrix over `ZMod p` has a one-dimensional column range. The preceding determinant-prime theorem supplies both hypotheses for an arbitrary integral `g` with the exact equality `det g=+p`, so `pgl2_cusp_reduce_prime_range_finrank` gives dimension one for its reduction. `pgl2_cusp_reduce_prime_range_in_chart_lines` chooses a nonzero image vector, identifies its range with that vector's span by equal finite dimensions, and uses projective residue-line exhaustion to show the range is one of the displayed `p+1` lines. The exact hypothesis is narrower than determinant valuation one over `ℤ_p`; no claim is made about the full integral/p-adic column lattice, PGL₂ scalar normalization, local right-coset bijection, left compact transitivity or Haar/contact masses. Direct serial Lean 4.19.0 with `LEAN_NUM_THREADS=1`, pinned unchanged-import overlay and a temporary `.olean` passed without diagnostics. Import-based `#print axioms` on all three new theorems reported only `propext`, `Classical.choice`, and `Quot.sound`. Two independent read-only reviews checked rank one, the `p=2` case, the exact `+p` quantifier and remaining local application gap; neither edited files nor ran Lean. The forbidden-token scan and `git diff --check` passed. No full Lake build or central `Audit.lean` ran for this worker-only module.


## Full integral lattice from reduction checkpoint

`pgl2_cusp_reduce_mulVec` proves that an integral matrix action commutes with coordinatewise reduction to `ZMod p`. For **any** natural `p` and integral `2×2` matrix `g` with exact `det g=+p`, `pgl2_cusp_range_iff_reduced_range` proves, for every integral vector `v`, that `v` belongs to the full column lattice of `g` exactly when its reduction belongs to the reduced column range. The backward proof lifts a residue preimage, divides the coordinatewise difference by `p`, and applies Cramer's identity `g·cramer(g,z)=det(g)·z`. This is a genuine integral-lattice bridge; combined with the previous prime result, every exact determinant-`+p` matrix has the preimage lattice of one of the displayed residue lines. The next checkpoint identifies right `GL₂(ℤ)` equivalence for two such matrices; extension to arbitrary `ℤ_p` matrices of determinant valuation one, PGL₂ scalar normalization, left transitivity and Haar/contact masses remain open. Direct serial Lean 4.19.0 with `LEAN_NUM_THREADS=1`, pinned unchanged-import overlay and a temporary `.olean` passed without diagnostics after replacing unavailable vector notation and correcting two reduction equalities in a draft. Import-based `#print axioms` on both new theorems reported only `propext`, `Classical.choice`, and `Quot.sound`. Two independent read-only reviews checked the Cramer lift, `p=0,1` endpoints and exact local gap; neither edited files nor ran Lean. The forbidden-token scan and `git diff --check` passed. No full Lake build or central `Audit.lean` ran for this worker-only module.


## Integral right-coset classification checkpoint

For prime `p` and arbitrary integral `2×2` matrices `g,h` with **both** determinants exactly `+p`, `pgl2_cusp_det_prime_right_iff_reduced_range` proves that an invertible integral right factor `k` with `g*k=h` exists exactly when their reduced column ranges in `(ZMod p)^2` are equal. The forward direction preserves the full range under a right unit and reduces it; the reverse uses the preceding inverse-image theorem to recover equal full integer lattices, proves injectivity of each column map by the adjugate identity and `p≠0`, then applies the checked full-column-module converse. This is a complete right `GL₂(ℤ)` classification within the exact determinant-`+p` integer family, combined with the prior `p+1` projective residue lines. It does not exhaust or normalize the actual `K_p diag(p,1) K_p` in PGL₂ over the local field, identify blowup labels, or prove local Haar masses, product independence or fixed-open losses. Direct serial Lean 4.19.0 with `LEAN_NUM_THREADS=1`, pinned unchanged-import overlay and a temporary `.olean` passed without diagnostics after correcting one draft vector-reduction rewrite. Import-based `#print axioms` on all three new theorems reported only `propext`, `Classical.choice`, and `Quot.sound`. Two independent read-only reviews checked right orientation, both determinant hypotheses, prime `p=2` and the exact local gap; neither edited files nor ran Lean. The forbidden-token scan and `git diff --check` passed. No full Lake build or central `Audit.lean` ran for this worker-only module.


## Integral chart left-transitivity checkpoint

`pgl2CuspShear q=[[1,0],[q,1]]` and `pgl2CuspSwap=[[0,1],[1,0]]` are units in `GL₂(ℤ)`. `pgl2_cusp_chart_left_shear` gives `Shear(u−t)·Chart(t)=Chart(u)` exactly for every integer slope pair. `pgl2_cusp_vertical_left_swap` gives `Swap·Vertical·Swap=Chart(0)`, and `pgl2_cusp_vertical_to_chart` composes these identities into left and right integral units carrying the vertical chart to any affine chart. Thus the **displayed exact determinant-`+p` chart classes** are left-transitive under integral units. This does not identify every element of the actual local PGL₂ double coset with these charts, prove left `K_p` transitivity on that quotient, normalize scalar representatives, or establish the invariant Haar/contact masses. Direct serial Lean 4.19.0 with `LEAN_NUM_THREADS=1`, pinned unchanged-import overlay and a temporary `.olean` passed without diagnostics after removing an unused draft `ring` tactic. Import-based `#print axioms` on all five new theorems reported only `propext`, `Classical.choice`, and `Quot.sound`. Two independent read-only reviews checked the left/right multiplication orientation, unit inverses, `p=2` and the local Haar gap; neither edited files nor ran Lean. The forbidden-token scan and `git diff --check` passed. No full Lake build or central `Audit.lean` ran for this worker-only module.


## Exact determinant-prime integral chart exhaustion checkpoint

`pgl2_cusp_vertical_chart_det` and `pgl2_cusp_affine_chart_det` check determinant `+p` for the two displayed integral chart types. For prime `p`, `pgl2_cusp_det_prime_right_chart` proves that **every** integral `2×2` matrix `g` with exact `det g=+p` has an invertible integral right factor `k` such that `g*k` is either the vertical chart `diag(p,1)` or an affine chart `[[1,0],[t,p]]` for an integer slope `t`. The proof uses the preceding arbitrary-matrix reduced image-line exhaustion and the right-coset iff, so it does not assume the desired chart conclusion. This is a complete chart exhaustion for exact determinant-`+p` integer matrices, not for all primitive valuation-one `ℤ_p` matrices or PGL₂ scalar classes. Local `K_p` double-coset coverage, its Haar law, the blowup label restriction and primewise independence remain open. Direct serial Lean 4.19.0 with `LEAN_NUM_THREADS=1`, pinned unchanged-import overlay and a temporary `.olean` passed without diagnostics after adding the local decidable equality instance and fixing the vertical equality orientation in a draft. Import-based `#print axioms` on all three new theorems reported only `propext`, `Classical.choice`, and `Quot.sound`. Two independent read-only reviews checked the right orientation, `p=2`, chart determinant and exact local gap; neither edited files nor ran Lean. The forbidden-token scan and `git diff --check` passed. No full Lake build or central `Audit.lean` ran for this worker-only module.

## Integral determinant-prime double-orbit inclusion checkpoint

`pgl2_cusp_det_prime_integral_double_orbit` proves that every integral `2×2` matrix with determinant exactly `+p` lies in the left/right `GL₂(ℤ)` double orbit of `diag(p,1)`. It composes the checked right-chart exhaustion with the explicit integral shear/swap unit factors, then cancels the right-chart unit. The theorem does not assert equality with the unrestricted orbit, which also contains determinant `−p` matrices. It does not classify arbitrary determinant-valuation-one `ℤ_p` matrices or PGL₂ scalar classes, and supplies no Haar or contact weights. Direct serial Lean 4.19.0 with `LEAN_NUM_THREADS=1`, pinned unchanged-import overlay and temporary `.olean` passed without diagnostics. Import-based axiom and forbidden-token scans, `git diff --check`, and independent reviews are recorded with publication. No full Lake build or central `Audit.lean` ran for this worker-only module.

## Signed determinant-prime integral double-orbit checkpoint

`pgl2CuspSign=diag(−1,1)` is an explicit integral unit of determinant `−1` and square one. `pgl2_cusp_det_neg_prime_integral_double_orbit` uses it to put every matrix of determinant exactly `−p` in the same left/right orbit as `diag(p,1)`. Conversely, determinant multiplicativity and the two possible integer unit determinants show that any matrix in that orbit has determinant `+p` or `−p`. `pgl2_cusp_integral_double_orbit_iff_det_signed` packages the equivalence. This completes the **integral** double-orbit classification for determinant of absolute value `p`; it neither extends to all determinant-valuation-one matrices over `ℤ_p` nor identifies local PGL₂ scalar classes or Haar/contact laws. Direct serial Lean 4.19.0, import-based axiom probes, forbidden-token and diff scans, and independent reviews are recorded with publication. No full Lake build or central `Audit.lean` ran for this worker-only module.

## Actual p-adic right-coset well-definedness checkpoint

`pgl2_cusp_reduced_column_range_right` proves that reducing any matrix through a ring homomorphism preserves right-unit invariance of its column range. `pgl2_cusp_padic_reduced_column_range_right` instantiates this to the actual residue map `ℤ_p → ZMod p`: the reduced column range is constant on right `GL₂(ℤ_p)` cosets. `pgl2_cusp_det_unit_factor_normalize` gives an explicit right unit `diag(u⁻¹,1)` when a determinant factorization `det g=πu` with a supplied unit `u` is available, leaving determinant exactly `π`. These are genuine local-ring well-definedness and normalization steps. A subsequent checkpoint proves the reduced image is a line under the supplied factorization. A later checkpoint proves the converse for exact determinant `p` over `ℤ_p`. These results do not prove that every valuation-one matrix has the factorization or that all local double-coset representatives and Haar weights match the displayed integral charts. Direct serial Lean 4.19.0, import-based axiom probes, forbidden-token and diff scans, and independent reviews are recorded with publication. No full Lake build or central `Audit.lean` ran for this worker-only module.

## Actual p-adic reduced-line checkpoint

For `g` over `ℤ_p` and a **supplied unit** `u` with `det g=p·u`, `pgl2_cusp_padic_reduced_det_zero` proves the determinant of its image in `Mat₂(ZMod p)` is zero. `pgl2_cusp_padic_reduced_ne_zero` proves the reduced matrix is nonzero: if all four entries were in the kernel of `PadicInt.toZMod`, they would all be divisible by `p`, forcing `u` to be divisible by the nonunit `p`. The existing singular-matrix lemma then gives `pgl2_cusp_padic_reduced_range_finrank`, a one-dimensional reduced column image. Together with the previous right-invariance theorem, this provides a well-defined residue line on the right `GL₂(ℤ_p)` cosets of matrices with the displayed determinant factorization. A subsequent checkpoint proves the converse for exact determinant `p` matrices over `ℤ_p`. Proving that the valuation-one definition yields `det g=p·u`, full `K_p diag(p,1) K_p` coverage, PGL₂ scalar normalization, label restrictions and normalized Haar masses remains open. Direct serial Lean 4.19.0, import-based axiom probes, forbidden-token and diff scans, and independent reviews are recorded with publication. No full Lake build or central `Audit.lean` ran for this worker-only module.

## Exact-determinant p-adic right-coset checkpoint

For an actual `ℤ_p` matrix `g` with `det g=p`, `pgl2_cusp_padic_range_iff_reduced_range` proves that its **full** column module is the inverse image of the reduced column range. The backward direction lifts a residue preimage through the surjective ring homomorphism `PadicInt.toZMod`, divides the coordinatewise discrepancy by `p` using its kernel `(p)`, and applies the Cramer identity. `pgl2_cusp_padic_det_prime_injective` proves the column map is injective by the adjugate identity and nonzero `p`. Consequently, `pgl2_cusp_padic_det_prime_right_iff_reduced_range` identifies equality of reduced column lines with right `GL₂(ℤ_p)` equivalence for **two exact determinant-`p` matrices**. This is an actual local right-coset classification at that normalization. A subsequent checkpoint proves chart exhaustion at this exact-p normalization. The valuation-one-to-`p·u` factorization, PGL₂ scalar representatives, left-double-coset identification, blowup contact labels, and Haar/product weights remain open. Direct serial Lean 4.19.0, import-based axiom probes, forbidden-token and diff scans, and independent reviews are recorded with publication. No full Lake build or central `Audit.lean` ran for this worker-only module.

## Exact-determinant p-adic chart exhaustion checkpoint

`pgl2_cusp_padic_reduced_range_in_chart_lines` applies the nonzero one-dimensional residue image theorem to show that every actual `ℤ_p` matrix of determinant exactly `p` reduces to one of the displayed `p+1` lines. The new vertical and affine chart matrices are defined directly over `ℤ_p`; their determinants and reductions to the displayed `ZMod p` charts are checked. `pgl2_cusp_padic_det_prime_right_chart` combines this line exhaustion with the preceding p-adic right-coset equivalence: every exact determinant-`p` `ℤ_p` matrix becomes either `diag(p,1)` or `[[1,0],[t,p]]` after a right `GL₂(ℤ_p)` unit, for some **integer** slope `t`. This is a complete chart exhaustion of that normalized matrix stratum. A subsequent checkpoint proves the `GL₂(ℤ_p)` matrix double-orbit characterization for the `p·unit` determinant stratum. This chart result itself does not identify PGL₂ scalar representatives or `K_p` cosets, or establish the blowup labels, Haar weights and primewise product law. Direct serial Lean 4.19.0, import-based axiom probes, forbidden-token and diff scans, and independent reviews are recorded with publication. No full Lake build or central `Audit.lean` ran for this worker-only module.

## P-adic matrix double-orbit checkpoint

`pgl2CuspPadicShear` and `pgl2CuspPadicSwap` are explicit units in `GL₂(ℤ_p)`; `pgl2_cusp_padic_vertical_to_chart` carries the vertical chart to each affine chart by left and right units. Combined with exact-`p` right-chart exhaustion, `pgl2_cusp_padic_det_prime_double_orbit` puts every matrix of determinant exactly `p` in the double orbit of `diag(p,1)`. `pgl2_cusp_padic_det_unit_double_orbit` first removes a supplied determinant unit by a right unit, giving the same inclusion for determinant `p·u`. Conversely, the determinant of an orbit representative is `p` times the product of the two unit determinants. `pgl2_cusp_padic_double_orbit_iff_det_unit` therefore characterizes the **actual `GL₂(ℤ_p)` matrix double orbit** by `∃u∈ℤ_pˣ, det g=p·u`. A subsequent checkpoint identifies valuation one of a nonzero determinant with the `p·unit` factorization. The matrix double-orbit equivalence does not account for nonunit PGL₂ scalar rescaling and the quotient `K_p`, or establish blowup label restrictions, normalized Haar masses or primewise independence. Direct serial Lean 4.19.0, import-based axiom probes, forbidden-token and diff scans, and independent reviews are recorded with publication. No full Lake build or central `Audit.lean` ran for this worker-only module.

## Determinant-valuation-one p-adic matrix checkpoint

`pgl2_cusp_padic_unit_valuation_zero` checks that every `ℤ_p` unit has valuation zero by multiplying it by its inverse. For a matrix with **nonzero** determinant, `pgl2_cusp_padic_det_valuation_one_iff_unit_factor` proves that determinant valuation one is equivalent to `det g=p·u` for a p-adic unit `u`: the forward direction uses Mathlib's `PadicInt.unitCoeff_spec`, and the converse uses valuation additivity. Combining this with the preceding double-orbit theorem, `pgl2_cusp_padic_double_orbit_iff_det_valuation_one` characterizes the actual `GL₂(ℤ_p)` matrix double orbit of `diag(p,1)` by the nonzero determinant's valuation being one. This does not yet identify `PGL₂(ℚ_p)` scalar classes or the compact subgroup `K_p`, nor the geometric label-1 and label-2 subsets, the conditional `1/p` and `1` contact laws, fixed-open loss or primewise product measure. Direct serial Lean 4.19.0, import-based axiom probes, forbidden-token and diff scans, and independent reviews are recorded with publication. No full Lake build or central `Audit.lean` ran for this worker-only module.

## P-adic realized right-line count checkpoint

`pgl2_cusp_padic_exact_prime_line_image` proves equality between the set of reduced column ranges **actually attained** by `ℤ_p` matrices of exact determinant `p` and the displayed finite family of `p+1` residue lines. One inclusion uses the rank-one exhaustion; the reverse supplies actual vertical and affine p-adic chart matrices with the required determinant and reduction. `pgl2_cusp_padic_exact_prime_line_count` gives cardinality `p+1`. With the earlier right-coset iff, these classify the induced right-equivalence relation among exact determinant-`p` matrices. The Lean theorem counts image lines, not a quotient type or Haar mass; passage to `PGL₂(ℚ_p)` and `K_p`, the blowup label restriction, conditional `1/p` and `1` weights and primewise product law remain open. Direct serial Lean 4.19.0, import-based axiom probes, forbidden-token and diff scans, and independent reviews are recorded with publication. No full Lake build or central `Audit.lean` ran for this worker-only module.

## Unit-factor p-adic right-coset checkpoint

`pgl2_cusp_padic_det_unit_right_iff_reduced_range` extends the exact-determinant-`p` classification to two actual `ℤ_p` matrices with supplied factorizations `det g=p·u` and `det h=p·v`, where `u,v` are independently chosen units. It proves that their reduced column lines agree **if and only if** `h=g·k` for a right `GL₂(ℤ_p)` unit `k`; the determinant-unit ratio is absorbed by that right factor. Thus the result applies to nonzero determinant-valuation-one matrices after the separately checked valuation/factorization theorem. It remains a matrix statement and does not identify scalar classes in `PGL₂(ℚ_p)`, compact `K_p` cosets, geometric blowup labels, conditional `1/p` and `1` Haar weights, fixed-open loss or primewise independence.

Direct serial Lean 4.19.0 on `Manin/PGL2BlowupCusp.lean` with `LEAN_NUM_THREADS=1`, pinned unchanged-import overlay and temporary `.olean` passed with exit 0 and no diagnostics. An import-based direct `#print axioms` and `#check` of the new theorem passed; its only axioms are `propext`, `Classical.choice`, `Quot.sound`. The exact forbidden-token scan and `git diff --check` passed. Two independent read-only reviewers checked the normalization on the right, unit-ratio cancellation, quantifiers and remaining PGL₂/Haar premises; neither edited files nor ran Lean. No full Lake build or central `Audit.lean` ran for this unregistered worker module.

## Valuation-one p-adic right-coset checkpoint

`pgl2_cusp_padic_valuation_one_right_iff_reduced_range` removes the separately supplied unit factors. For **both** `ℤ_p` matrices with nonzero determinant and determinant valuation exactly one, it proves right `GL₂(ℤ_p)` equivalence if and only if their reduced column ranges agree. The proof extracts each determinant's possibly different `p·unit` factor from the earlier valuation theorem and applies the preceding unit-factor right-coset classification. This is the matrix-level classification used in v1 Proposition 36.2; descent to `PGL₂(ℚ_p)` scalar classes and `K_p` cosets, the blowup label restriction, normalized Haar weights, fixed-open loss and primewise product law remain open.

Direct serial Lean 4.19.0 on `Manin/PGL2BlowupCusp.lean` with `LEAN_NUM_THREADS=1`, pinned unchanged-import overlay and temporary `.olean` passed with exit 0 and no diagnostics. Import-based direct `#print axioms` and `#check` passed and reported only `propext`, `Classical.choice`, `Quot.sound`. Exact forbidden-token and `git diff --check` scans passed. Two independent read-only reviewers checked the quantifiers, explicit nonzero determinant hypotheses and absence of circularity or PGL₂/Haar overclaim; neither edited files nor ran Lean. No full Lake build or central `Audit.lean` ran for this unregistered worker module.

## P-adic left-transitivity on realized line labels

`pgl2_cusp_padic_left_reaches_chart_line` shows that every displayed line in the finite `p+1` family is the reduced column range of `l·diag(p,1)` for some unit matrix `l∈GL₂(ℤ_p)`. The proof obtains an **exact-determinant-`p`** realizing matrix from the image theorem, writes it in the previously proved left/right matrix double orbit, and removes the right factor using range invariance. The resulting left translate may have determinant `p` times a unit rather than exactly `p`. This is the matrix line-transitivity input for equal coset masses. It does not construct the PGL₂/K_p quotient, Haar measure, normalized `1/(p+1)` law, blowup label restriction, conditional `1/p` and `1` weights, fixed-open loss or primewise independence.

Direct serial Lean 4.19.0 on the owned module with `LEAN_NUM_THREADS=1`, pinned unchanged-import overlay and temporary `.olean` passed with exit 0 and no diagnostics. Import-based direct `#print axioms` and `#check` passed; only `propext`, `Classical.choice`, `Quot.sound` appeared. The forbidden-token scan and `git diff --check` passed. Independent read-only math and proof/type reviews checked the left/right orientation, the determinant-unit nuance and absence of a Haar overclaim; neither edited files nor ran Lean. No full Lake build or central `Audit.lean` ran for this unregistered worker module.

## Valuation-one realized line family checkpoint

`pgl2_cusp_padic_valuation_one_line_image` identifies the reduced-line set **actually realized** by `ℤ_p` matrices with nonzero determinant valuation one with the same displayed finite family as the exact-determinant-`p` stratum. The forward proof removes a determinant unit on the right, preserving the reduced column range; the reverse uses actual p-adic vertical and affine chart matrices. `pgl2_cusp_padic_valuation_one_line_count` gives exactly `p+1` realized lines. Together with the separate valuation-one right-coset iff, the lines label the mathematical right matrix classes, but the theorem counts line labels rather than a formal quotient type. It does not descend to `PGL₂(ℚ_p)`/`K_p`, identify blowup contact labels, assign Haar weights, prove fixed-open loss or primewise independence.

Direct serial Lean 4.19.0 on the owned module with `LEAN_NUM_THREADS=1`, pinned unchanged-import overlay and temporary `.olean` passed with exit 0 and no diagnostics. Import-based direct `#print axioms` and `#check` for both new theorems passed, with only `propext`, `Classical.choice`, `Quot.sound`. The forbidden-token scan and `git diff --check` passed. Independent read-only math and proof/type reviews checked both inclusions, the `p+1` count, quantifier scope and absence of a Haar/PGL₂ overclaim; neither edited files nor ran Lean. No full Lake build or central `Audit.lean` ran for this unregistered worker module.

## Conditional finite line-mass checkpoint

`pgl2_cusp_padic_invariant_line_mass` proves that an arbitrary real weight on the actual finite family of p-adic matrix line labels has value `1/(p+1)` on every displayed line **provided** it is invariant on all left `GL₂(ℤ_p)` translates of the vertical chart line and its total over the displayed lines is one. The preceding transitivity theorem supplies every line as such a translate, and the proved line count supplies the denominator. No positivity assumption is needed for this algebraic consequence. The theorem does **not** construct the `PGL₂(ℚ_p)/K_p` coset space, push Haar measure to its line labels, or prove that the actual weight satisfies either premise. The blowup label restriction must still yield the conditional affine `1/p` and vertical `1` laws, and primewise independence and fixed-open loss remain separate.

Direct serial Lean 4.19.0 with `LEAN_NUM_THREADS=1`, pinned unchanged-import overlay and temporary `.olean` passed with exit 0 and no diagnostics on the final source. A first draft failed on the natural-to-real cast of `p+1`; a second passed with a tactic-style warning; both were corrected before the final clean check. Import-based `#print axioms` and `#check` passed, reporting only `propext`, `Classical.choice`, `Quot.sound`. Exact forbidden-token and `git diff --check` scans passed. Independent read-only math and proof/type reviewers checked the exact invariance/normalization premises, denominator and Haar gap; neither edited files nor ran Lean. No full Lake build or central `Audit.lean` ran for this unregistered worker module.

## Conditional affine-label normalization checkpoint

`pgl2_cusp_padic_affine_conditioned_mass` starts with a **supplied** uniform weight `1/(p+1)` on all displayed p-adic matrix lines. The actual finite affine subfamily has `p` distinct lines and therefore total weight `p/(p+1)`; dividing one affine line's weight by that total gives `1/p`, including `p=2`. This is the normalization calculation behind the v1 label-1 contact weight, conditional on the geometric assertion that label 1 selects precisely these affine lines and on the quotient Haar identification producing the supplied uniform weight. The label-2 vertical restriction, fixed-open correction and primewise product law remain open.

Direct serial Lean 4.19.0 on the owned module with `LEAN_NUM_THREADS=1`, pinned unchanged-import overlay and temporary `.olean` passed with exit 0 and no diagnostics. Import-based `#print axioms` and `#check` passed with only `propext`, `Classical.choice`, `Quot.sound`. Exact forbidden-token scan and `git diff --check` passed. Independent read-only math and proof/type reviews confirmed the denominator, `p=2` and precise geometric/Haar premises; neither edited files nor ran Lean. No full Lake build or central `Audit.lean` ran for this unregistered worker module.

## Left residue-line compatibility checkpoint

`pgl2_cusp_reduced_column_range_left` proves over any pair of commutative rings and ring homomorphism that the reduced column range of `l·g` is the image of the reduced column range of `g` under the reduced left matrix. `pgl2_cusp_padic_reduced_column_range_left` specializes this identity to the actual residue map `ℤ_p→ZMod p`. This is the precise left-action map needed to transfer local compact translation to finite line labels. No unit hypothesis is needed for the formula; proving that a unit left factor induces a permutation of the line family and pushes a normalized quotient Haar measure to an invariant weight is still a separate task. PGL₂ scalar classes, blowup labels and product law remain open.

Direct serial Lean 4.19.0 on the owned module with `LEAN_NUM_THREADS=1`, pinned unchanged-import overlay and temporary `.olean` passed with exit 0 and no diagnostics. Import-based `#print axioms` and `#check` of both new theorems passed with only `propext`, `Classical.choice`, `Quot.sound`. Exact forbidden-token scan and `git diff --check` passed. Independent read-only math and proof/type reviews checked left/right orientation and the absence of a Haar claim; neither edited files nor ran Lean. No full Lake build or central `Audit.lean` ran for this unregistered worker module.

## Left-unit closure of the finite line family

`pgl2_cusp_padic_left_unit_preserves_lines` proves that every left `GL₂(ℤ_p)` matrix unit acts through its residue linear map **within** the displayed finite `p+1` line family. For a line realized by an exact-determinant-`p` matrix, the left unit changes the determinant to `p` times a unit; right normalization restores exact `p` without changing the reduced range, and the preceding left-range formula identifies the resulting line. This is a closure/endofunction theorem. A formal permutation or group action and its identification with left translation on actual `PGL₂(ℚ_p)/K_p` cosets remain to be built. The normalized Haar pushforward, label restrictions, fixed-open loss and product law are still open.

Direct serial Lean 4.19.0 on the owned module with `LEAN_NUM_THREADS=1`, pinned unchanged-import overlay and temporary `.olean` passed with exit 0 and no diagnostics. Import-based `#print axioms` and `#check` passed, reporting only `propext`, `Classical.choice`, `Quot.sound`. Exact forbidden-token scan and `git diff --check` passed. Independent read-only math and proof/type reviewers checked determinant normalization, orientation, closure and absence of a Haar overclaim; neither edited files nor ran Lean. No full Lake build or central `Audit.lean` ran for this unregistered worker module.
