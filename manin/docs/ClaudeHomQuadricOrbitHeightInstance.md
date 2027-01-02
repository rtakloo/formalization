# Rational orbits and heights on one number-field example, U = T\SL₂

Issue: [rtakloo/formalization#46](https://github.com/rtakloo/formalization/issues/46). Lean file: [HomQuadricOrbitHeightInstance.lean](../Manin/HomQuadricOrbitHeightInstance.lean). Source: [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1). TeX lines refer to `Manin-tori.tex`. Base: `c6f9390`.

**Result.** The two interfaces of §13, `HomRationalOrbits` and `HomHeightMatch` (defined in `HomSmoothedUnfolding.lean`, derived in #40 and #42), are constructed for the same data. U is the quadric of #42: 2 × 2 matrices M of trace one and determinant zero, with the right action M·g = g⁻¹Mg. The points U(F) and U(𝔸), the groups SL₂(F) and SL₂(𝔸), the diagonal embeddings, the bundles and their metrics are those of `HomOrbitHeightCompatibility.lean`. No new model is introduced.

The statements hold for every field F with a nonempty system of places `HomOhcPlaces` (absolute values with the product formula). For a number field these places are `homOhcNumberField F`, constructed in #42. Apart from the choice of the basis isomorphism b of V and of the map ξ on U(𝔸), which are free parameters, no hypothesis remains.

## Orbit and stabilizer

| Declaration | Statement |
|---|---|
| `hom_qoh_transitive` | For every field k and every M in U(k) there is g in SL₂(k) with z₀·g = M, where z₀ = (1, 0; 0, 0) |
| `hom_qoh_stabilizer`, `hom_qoh_stabilizer_torus` | z₀·g = z₀ exactly when g is diagonal, that is g = diag(t, t⁻¹) |
| `hom_qoh_orbit` | U(F) is one orbit of SL₂(F) |
| `hom_qoh_stab` | The stabilizer of z₀ in SL₂(F), as a subgroup of SL₂(𝔸), is T(F) |
| `hom_qoh_stab_adelic`, `hom_qoh_full` | T(F) is SL₂(F) ∩ T(𝔸), and T(𝔸), the stabilizer of z₀ in SL₂(𝔸), is the group of adelic diagonal matrices |
| `hom_qoh_diag_injective`, `hom_qoh_equivariant` | U(F) → U(𝔸) is injective, and equivariant for SL₂(F) |
| `hom_qoh_orbits` | **`HomRationalOrbits`** with index set one point, representative z₀ and stabilizer T(F) |
| `homQohPoints`, `hom_qoh_points` | **T(F)\SL₂(F) ≃ U(F)**, T(F)γ ↦ z₀·γ |

Transitivity holds over F itself, so there is no orbit decomposition to correct. The proof is explicit. If M₀₀ ≠ 0, take g with rows (M₀₀, M₀₁) and (−M₁₀/M₀₀, 1). If M₀₀ = 0, take the rows (M₁₀, 1) and (−1, M₀₁). This agrees with H¹(F, T) = 0 for the split torus, which is not used.

## Heights

| Declaration | Statement |
|---|---|
| `hom_qoh_match` | **`HomHeightMatch`** for the same points op γ • z₀ as in `hom_qoh_orbits` |
| `hom_qoh_package` | **Both interfaces in one statement, and the sum.** For f ≥ 0, ∑_{x ∈ U(F)} f(𝐡_k(x), ξ(x·k)) = ∑_{T(F)γ} f(λ(γk), ξ(z₀·γk)) |
| `hom_qoh_summand` | 𝐡_k(z₀·γ) = λ(γk) and (z₀·γ)·k = z₀·(γk), for every γ in the coset |
| `hom_qoh_coord_invariant` | λ(δg) = λ(g) for δ in T(F) |
| `hom_qoh_weight`, `hom_qoh_weight_sum` | The summand of the smoothed sum, `transportedWeight`, at z₀·γ is `homUnfoldTest` at γk, and the two sums agree |

Here λ(g) = (u(z₀·g), a(g)) is `homQohCoord`, with u(y) = ∑_v log max |(y_v)_{ij}|_v and a(g) = −∑_v log max |first row of g_v|_v. In the sums γ is the representative `c.out` of the coset c. By `hom_qoh_coord_invariant` the coordinate does not depend on this choice, and by `hom_qoh_summand` neither does the adelic point z₀·γk. The sums over v have finite support at every adelic point (`hom_ohc_quadric_boundary_finite`, `hom_ohc_max_almost`), so they are genuine sums. The sum of complex terms in `hom_qoh_weight_sum` is Lean's `tsum`, which is 0 if the series does not converge absolutely. Both sides are then 0, since the index sets correspond. Convergence is not proved.

## Test point

`hom_qoh_point_test`, over every number field F: the point x₁ = (2, 2; −1, −1) is z₀·γ₁ with γ₁ = (1, 1; 1, 2). It is not z₀, and T(F)γ₁ ≠ T(F). Its height has coordinates (u, a) = (H, 0) with H = ∑_v log max(1, |2|_v) > 0, and z₀ has coordinates (0, 0).

## Source

| Source | Here |
|---|---|
| The orbit of z under G(F) is G_z(F)\G(F) (TeX 3756) | `homQohPoints`, for this U |
| 𝐡_k(z·γ) = λ_z(γk) (TeX 3930, 3943, 4612) | `hom_qoh_match`, `hom_qoh_summand` |
| The sum of the smoothed terms over z and γ (TeX 4610–4618) | `hom_qoh_weight_sum`, before integration over k. The unfolded integral (TeX 4620–4624) is not derived |

## Limits

- U is called T\SL₂ because of the transitive action and the stabilizer over every field. No quotient of schemes is formed.
- That the compactification is ℙ¹ × ℙ¹ and that the two bundles form a basis of its Picard group is not formalized. b is an arbitrary linear isomorphism V ≃ ℝ².
- The metrics are the maximum norms of #42. At the archimedean places they are not smooth.
- SL₂(𝔸) and U(𝔸) are families that are integral at almost all places, without a topology or a measure. No Haar measure, no disintegration (13.5), no convergence and no part of Proposition 13.1 is claimed.
- The general groups of the manuscript are not treated.

## The main theorem

With `F` a field, `Pl : HomOhcPlaces F K`, `[Nonempty I]`, `b : V ≃L[ℝ] (Unit ⊕ Unit → ℝ)` and `ξ : HomOhcAdelicQuadric Pl → A`:

```lean
theorem hom_qoh_package :
    HomRationalOrbits (homQohGroup Pl) (fun _ : Unit => homQohStab Pl)
      (fun _ γ => op γ • (homOhcBase F).pt) ∧
    HomHeightMatch (W := Unit → ℝ) (Z := Unit → ℝ) (homOhcSplit b) ξ
      (homOhcQuadricBoundary Pl) (fun (_ : Unit) g => homQohDiag Pl (homOhcBase F).pt <• g)
      (homOhcQuadricCharacter Pl fun _ : Unit => homOhcBase F)
      (fun _ (γ : homQohGroup Pl) => op γ • (homOhcBase F).pt)
      (homQohHeight Pl b) (fun k x => ξ (homQohDiag Pl x <• k)) ∧
    ∀ (f : V → A → ℝ≥0∞) (k : homOhcAdelicGroup Pl),
      ∑' x : HomOhcQuadric F, f (homQohHeight Pl b k x) (ξ (homQohDiag Pl x <• k)) =
        ∑' c : HomRobCosets (homQohGroup Pl) (homQohStab Pl),
          f (homQohCoord Pl b (c.out * k))
            (ξ (homQohDiag Pl (homOhcBase F).pt <• ((c.out : homOhcAdelicGroup Pl) * k)))
```

## Checks

- Lean 4.19.0, from `manin/`: `lake env lean -j1 Manin/HomQuadricOrbitHeightInstance.lean`, on the compiled imports. Exit 0, no errors or warnings.
- `#print axioms` on all 32 named declarations: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `admit`, `axiom` or `native_decide`.
- Not run: `lake build`, `check.py`, `Audit.lean`.

## Review

A separate agent that did not write the proofs derived the expected statements from the TeX and the definitions of #42 first. It then compared the theorem types, repeated the Lean check, and tested the results over ℚ. It confirmed that the action and the match are those of #42, by `rfl`. It found no error in a statement or proof. Its corrections to the comments and to this report are included.

## Proposed register rows

Import line: `import Manin.HomQuadricOrbitHeightInstance`. All 21 public theorems are listed, and no row is added to `Dependencies.tsv` here. Columns: id, kind, status, source, lean, requires, description.

```
hom-qoh-transitive	lemma	checked	§13	Manin.hom_qoh_transitive	-	SL2(k) is transitive on the quadric, for every field k
hom-qoh-stabilizer	lemma	checked	§13	Manin.hom_qoh_stabilizer	-	Quadric T\SL2 instance: hom_qoh_stabilizer
hom-qoh-torus-injective	lemma	checked	§13	Manin.hom_qoh_torus_injective	-	Quadric T\SL2 instance: hom_qoh_torus_injective
hom-qoh-stabilizer-torus	lemma	checked	§13	Manin.hom_qoh_stabilizer_torus	hom-qoh-stabilizer	Quadric T\SL2 instance: hom_qoh_stabilizer_torus
hom-qoh-diag-injective	lemma	checked	§13	Manin.hom_qoh_diag_injective	-	Quadric T\SL2 instance: hom_qoh_diag_injective
hom-qoh-act	lemma	checked	§13	Manin.hom_qoh_act	-	Quadric T\SL2 instance: hom_qoh_act
hom-qoh-equivariant	lemma	checked	§13	Manin.hom_qoh_equivariant	-	Quadric T\SL2 instance: hom_qoh_equivariant
hom-qoh-orbit	lemma	checked	§13	Manin.hom_qoh_orbit	hom-qoh-transitive,hom-qoh-act	Quadric T\SL2 instance: hom_qoh_orbit
hom-qoh-stab	lemma	checked	§13	Manin.hom_qoh_stab	hom-qoh-stabilizer-torus,hom-qoh-act	Quadric T\SL2 instance: hom_qoh_stab
hom-qoh-stab-adelic	lemma	checked	§13	Manin.hom_qoh_stab_adelic	hom-qoh-stab,hom-qoh-diag-injective,hom-qoh-equivariant	Quadric T\SL2 instance: hom_qoh_stab_adelic
hom-qoh-full	lemma	checked	§13	Manin.hom_qoh_full	hom-qoh-stabilizer	Quadric T\SL2 instance: hom_qoh_full
hom-qoh-orbits	lemma	checked	§13	Manin.hom_qoh_orbits	hom-qoh-orbit,hom-qoh-stab	HomRationalOrbits for the quadric: one orbit, stabilizer T(F)
hom-qoh-points	lemma	checked	§13	Manin.hom_qoh_points	hom-qoh-orbits	Quadric T\SL2 instance: hom_qoh_points
hom-qoh-match	lemma	checked	§13	Manin.hom_qoh_match	hom-ohc-quadric-match	HomHeightMatch for the same rational points
hom-qoh-package	lemma	checked	§13	Manin.hom_qoh_package	hom-qoh-orbits,hom-qoh-match	Both interfaces for the same quadric data, and the orbit-height sum
hom-qoh-summand	lemma	checked	§13	Manin.hom_qoh_summand	hom-qoh-match,hom-qoh-points	Quadric T\SL2 instance: hom_qoh_summand
hom-qoh-coord-invariant	lemma	checked	§13	Manin.hom_qoh_coord_invariant	hom-qoh-summand,hom-qoh-stab	Quadric T\SL2 instance: hom_qoh_coord_invariant
hom-qoh-weight	lemma	checked	§13	Manin.hom_qoh_weight	hom-qoh-match,hom-qoh-points	Quadric T\SL2 instance: hom_qoh_weight
hom-qoh-weight-sum	lemma	checked	§13	Manin.hom_qoh_weight_sum	hom-qoh-weight	Quadric T\SL2 instance: hom_qoh_weight_sum
hom-qoh-point-act	lemma	checked	§13	Manin.hom_qoh_point_act	-	Quadric T\SL2 instance: hom_qoh_point_act
hom-qoh-point-test	lemma	checked	§13	Manin.hom_qoh_point_test	hom-qoh-summand,hom-qoh-point-act	Quadric T\SL2 instance: hom_qoh_point_test
```
