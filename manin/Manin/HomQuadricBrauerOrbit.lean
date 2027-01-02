import Manin.HomOrbitFourier
import Manin.HomQuadricOrbitHeightInstance
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.ClassGroup

/-! Lemma 13.3 for U = T\SL₂ over a number field, T the split diagonal torus.

`hom_orbit_fourier` derives the orbit identity (13.6) from Galois data, localization, the Hasse
principle, integral points, a pairing and the mass formula. Here these data are constructed for the
quadric U of 2 × 2 matrices of trace one and determinant zero. All inputs of `hom_orbit_fourier`
but the mass are proved. The comparison with Br(U) is a second premise, used only in
`hom_qbo_brauer`.

* H¹(k, SL₂) = 0 for locally constant cocycles, by Noether's argument at a finite level.
* U(F), U(F_v), U(𝒪_v) at the finite places and U(𝔸) are single orbits. H¹(F, T) = 0.
* Pic(T) = 0, where Pic(T) is the class group of F[t, t⁻¹]. So the pairing and the evaluations are
  constantly one.
* The mass formula says τ(T) = 1. This is a hypothesis, and the identity is equivalent to it.

The isomorphism of Br(U)/Br(F) with Pic(T) is the premise `HomQboComparison`. The Tamagawa number
of T and Lemma 13.3 for other U are not treated.

The manuscript uses the right action M·g = g⁻¹Mg. `HomOrbitFourier` uses left actions, and here
g • M = M·g⁻¹. -/

namespace Manin

open Function Set Matrix

/-! ### The Galois group, the group SL₂ over an algebraic closure, and Hilbert 90 -/

section Hilbert

variable (k : Type*) [Field k]

/-- The absolute Galois group of k, with the Krull topology. -/
abbrev HomQboGal : Type _ := AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k

/-- The group SL₂(k̄). It is a separate type, to carry the Galois action. -/
def HomQboSL : Type _ := SpecialLinearGroup (Fin 2) (AlgebraicClosure k)

noncomputable instance : Group (HomQboSL k) :=
  inferInstanceAs (Group (SpecialLinearGroup (Fin 2) (AlgebraicClosure k)))

variable {k}

/-- The matrix of an element of SL₂(k̄). -/
def HomQboSL.mat (g : HomQboSL k) : Matrix (Fin 2) (Fin 2) (AlgebraicClosure k) := g.1

theorem hom_qbo_mat_ext {g h : HomQboSL k} (e : g.mat = h.mat) : g = h := Subtype.ext e

theorem hom_qbo_mat_mul (g h : HomQboSL k) : (g * h).mat = g.mat * h.mat := rfl

theorem hom_qbo_mat_one : (1 : HomQboSL k).mat = 1 := rfl

/-- Gal(k̄/k) acts on SL₂(k̄) through the entries. -/
noncomputable instance : MulDistribMulAction (HomQboGal k) (HomQboSL k) where
  smul s g := SpecialLinearGroup.map (s : AlgebraicClosure k →+* AlgebraicClosure k) g
  one_smul _ := hom_qbo_mat_ext (Matrix.ext fun _ _ => rfl)
  mul_smul _ _ _ := hom_qbo_mat_ext (Matrix.ext fun _ _ => rfl)
  smul_mul s g h := map_mul (SpecialLinearGroup.map (n := Fin 2)
    (s : AlgebraicClosure k →+* AlgebraicClosure k)) g h
  smul_one s := map_one (SpecialLinearGroup.map (n := Fin 2)
    (s : AlgebraicClosure k →+* AlgebraicClosure k))

theorem hom_qbo_smul_apply (s : HomQboGal k) (g : HomQboSL k) (i j : Fin 2) :
    (s • g).mat i j = s (g.mat i j) := rfl

/-- An element of k̄ has an open stabilizer, so s ↦ s x is locally constant. -/
theorem hom_qbo_entry_smooth (x : AlgebraicClosure k) :
    IsLocallyConstant fun s : HomQboGal k => s x := by
  haveI := IntermediateField.adjoin.finiteDimensional (K := k) (Algebra.IsIntegral.isIntegral x)
  refine (IsLocallyConstant.iff_exists_open _).2 fun s =>
    ⟨(fun t => s⁻¹ * t) ⁻¹' (IntermediateField.adjoin k {x}).fixingSubgroup,
      (IntermediateField.fixingSubgroup_isOpen _).preimage (continuous_mul_left _),
      by simp [Subgroup.one_mem], fun t ht => ?_⟩
  have h := (IntermediateField.mem_fixingSubgroup_iff _ _).1 ht x
    (IntermediateField.mem_adjoin_simple_self k _)
  have h1 := congrArg s h
  rwa [← AlgEquiv.mul_apply, mul_inv_cancel_left] at h1

/-- The Galois action on SL₂(k̄) is locally constant in the Galois element. -/
theorem hom_qbo_sl_smooth (g : HomQboSL k) : IsLocallyConstant fun s : HomQboGal k => s • g := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun s => ?_
  have h (i j : Fin 2) := (hom_qbo_entry_smooth (g.mat i j)).eventually_eq s
  filter_upwards [h 0 0, h 0 1, h 1 0, h 1 1] with t h1 h2 h3 h4
  refine hom_qbo_mat_ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j
  exacts [h1, h2, h3, h4]

/-- A locally constant cocycle factors through the Galois group of a finite normal extension. -/
theorem hom_qbo_finite_level {c : HomQboGal k → HomQboSL k}
    (hc : c ∈ homCocycles (HomQboGal k) (⊤ : Subgroup (HomQboSL k))) :
    ∃ (L : IntermediateField k (AlgebraicClosure k)) (_ : FiniteDimensional k L) (_ : Normal k L),
      ∀ s t : HomQboGal k, (∀ x : L, s x = t x) → c s = c t := by
  have h1 : c 1 = 1 := by
    have h := hc.2.1 1 1
    rw [one_smul, one_mul] at h
    exact (mul_eq_left (a := c 1)).mp h.symm
  have h2 : c ⁻¹' {1} ∈ nhds (1 : HomQboGal k) := (hc.1.isOpen_fiber 1).mem_nhds h1
  obtain ⟨L, hL, hN, h3⟩ := (krullTopology_mem_nhds_one_iff_of_normal k _ _).1 h2
  refine ⟨L, hL, hN, fun s t hst => ?_⟩
  have h4 : s⁻¹ * t ∈ L.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    rw [AlgEquiv.mul_apply, ← hst ⟨x, hx⟩]
    exact s.symm_apply_apply x
  have h5 : c (s⁻¹ * t) = 1 := h3 h4
  have h6 := hc.2.1 s (s⁻¹ * t)
  rw [h5, smul_one, mul_one, mul_inv_cancel_left] at h6
  exact h6.symm

/-- Noether's argument. The sums b(z) = ∑ c(τ) τ(z) over the finite Galois group are fixed by the
twisted action, and no nonzero linear form vanishes on all of them. -/
theorem hom_qbo_noether {c : HomQboGal k → HomQboSL k}
    (hc : c ∈ homCocycles (HomQboGal k) (⊤ : Subgroup (HomQboSL k)))
    {u : Fin 2 → AlgebraicClosure k} (hu : u ≠ 0) :
    ∃ b : Fin 2 → AlgebraicClosure k, (∀ s, (c s).mat *ᵥ (fun i => s (b i)) = b) ∧
      u ⬝ᵥ b ≠ 0 := by
  obtain ⟨L, hL, hN, hcL⟩ := hom_qbo_finite_level hc
  have hρ (s : HomQboGal k) (x : L) : ((AlgEquiv.restrictNormalHom L s x : L) :
      AlgebraicClosure k) = s x := AlgEquiv.restrictNormalHom_apply L s x
  have hs : Surjective (AlgEquiv.restrictNormalHom (F := k) (K₁ := AlgebraicClosure k) L) :=
    AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure k)
  choose l hl using hs
  have hl' (τ : L ≃ₐ[k] L) (x : L) : l τ x = (τ x : AlgebraicClosure k) := by rw [← hρ, hl]
  let b (z : Fin 2 → L) : Fin 2 → AlgebraicClosure k := fun i =>
    ∑ τ : L ≃ₐ[k] L, ∑ j, (c (l τ)).mat i j * (τ (z j) : AlgebraicClosure k)
  have hb (z : Fin 2 → L) (s : HomQboGal k) : (c s).mat *ᵥ (fun i => s (b z i)) = b z := by
    funext i
    have h1 (τ : L ≃ₐ[k] L) : c (l (AlgEquiv.restrictNormalHom L s * τ)) = c s * s • c (l τ) := by
      rw [← hc.2.1]
      refine hcL _ _ fun x => ?_
      rw [hl', AlgEquiv.mul_apply, AlgEquiv.mul_apply, hρ, hl']
    change ∑ m, (c s).mat i m * s (∑ τ : L ≃ₐ[k] L, ∑ j, (c (l τ)).mat m j * (τ (z j) : _)) = _
    change _ = ∑ τ : L ≃ₐ[k] L, ∑ j, (c (l τ)).mat i j * (τ (z j) : AlgebraicClosure k)
    rw [← (Group.mulLeft_bijective (AlgEquiv.restrictNormalHom L s)).sum_comp
      (fun τ : L ≃ₐ[k] L => ∑ j, (c (l τ)).mat i j * (τ (z j) : AlgebraicClosure k))]
    simp only [map_sum, map_mul, Finset.mul_sum, h1, hom_qbo_mat_mul, Matrix.mul_apply,
      AlgEquiv.mul_apply, hρ, hom_qbo_smul_apply, Fin.sum_univ_two, map_add]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun τ _ => by ring
  refine by_contradiction fun h => hu ?_
  push_neg at h
  have h1 : c (l 1) = 1 := by
    have h2 : c 1 = 1 := by
      have h := hc.2.1 1 1
      rw [one_smul, one_mul] at h
      exact (mul_eq_left (a := c 1)).mp h.symm
    rw [← h2]
    exact hcL _ _ fun x => by rw [hl']; rfl
  have hi : LinearIndependent (AlgebraicClosure k)
      (fun (τ : L ≃ₐ[k] L) (x : L) => (τ x : AlgebraicClosure k)) := by
    refine (linearIndependent_monoidHom L (AlgebraicClosure k)).comp
      (fun τ : L ≃ₐ[k] L => ((algebraMap L (AlgebraicClosure k)).comp
        (τ : L →+* L) : L →* AlgebraicClosure k)) fun σ τ hστ => ?_
    exact AlgEquiv.ext fun x => Subtype.ext (DFunLike.congr_fun hστ x)
  funext j
  have h3 := Fintype.linearIndependent_iff.1 hi (fun τ => ∑ i, u i * (c (l τ)).mat i j) (by
    funext x
    have h4 := h (b (Pi.single j x)) (hb _)
    refine Eq.trans ?_ h4
    simp only [dotProduct, b, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_eq_single j (fun m _ hm => by rw [Pi.single_eq_of_ne hm]; simp)
      (fun hj => absurd (Finset.mem_univ j) hj), Pi.single_eq_same, mul_assoc]) 1
  rw [h1, hom_qbo_mat_one] at h3
  simpa [Matrix.one_apply] using h3

/-- **H¹(k, SL₂) = 0** for the locally constant cocycles of `homCocycles`, for every field k. The
invariant vectors of `hom_qbo_noether` give an invertible matrix A with c(s) s(A) = A. Its
determinant is in the fixed field, so a column can be divided by it. For imperfect k this is
the cohomology of Aut(k̄/k) in SL₂(k̄), k̄ the algebraic closure, not the separable one. -/
theorem hom_qbo_hilbert {c : HomQboGal k → HomQboSL k}
    (hc : c ∈ homCocycles (HomQboGal k) (⊤ : Subgroup (HomQboSL k))) :
    ∃ g : HomQboSL k, ∀ s, c s = g⁻¹ * s • g := by
  obtain ⟨w, hw, hw0⟩ := hom_qbo_noether hc (u := ![1, 0]) (fun h => by
    simpa using congrFun h 0)
  have hw0 : w 0 ≠ 0 := by simpa [dotProduct, Fin.sum_univ_two] using hw0
  obtain ⟨v, hv, hd⟩ := hom_qbo_noether hc (u := ![-w 1, w 0]) (fun h => hw0 (by
    simpa using congrFun h 1))
  have hd : w 0 * v 1 - v 0 * w 1 ≠ 0 := by
    intro h
    refine hd ?_
    simp only [dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one, head_cons]
    linear_combination h
  have hwi (s : HomQboGal k) (i : Fin 2) :
      (c s).mat i 0 * s (w 0) + (c s).mat i 1 * s (w 1) = w i := by
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hw s) i
  have hvi (s : HomQboGal k) (i : Fin 2) :
      (c s).mat i 0 * s (v 0) + (c s).mat i 1 * s (v 1) = v i := by
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hv s) i
  have hdet (s : HomQboGal k) : (c s).mat 0 0 * (c s).mat 1 1 - (c s).mat 0 1 * (c s).mat 1 0 = 1 :=
    (det_fin_two _).symm.trans (c s).2
  set d := w 0 * v 1 - v 0 * w 1 with hdd
  have hds (s : HomQboGal k) : s d = d := by
    have h1 : s d = s (w 0) * s (v 1) - s (v 0) * s (w 1) := by rw [hdd]; simp
    have h2 : ((c s).mat 0 0 * s (w 0) + (c s).mat 0 1 * s (w 1)) *
          ((c s).mat 1 0 * s (v 0) + (c s).mat 1 1 * s (v 1)) -
        ((c s).mat 0 0 * s (v 0) + (c s).mat 0 1 * s (v 1)) *
          ((c s).mat 1 0 * s (w 0) + (c s).mat 1 1 * s (w 1)) = d := by
      rw [hwi, hwi, hvi, hvi]
    linear_combination h1 + h2 - (s (w 0) * s (v 1) - s (v 0) * s (w 1)) * hdet s
  let A : HomQboSL k := ⟨!![w 0, v 0 / d; w 1, v 1 / d], by
    rw [det_fin_two_of]
    field_simp
    exact hdd.symm⟩
  have hA (s : HomQboGal k) : c s * s • A = A := by
    refine hom_qbo_mat_ext (Matrix.ext fun i j => ?_)
    rw [hom_qbo_mat_mul, Matrix.mul_apply, Fin.sum_univ_two, hom_qbo_smul_apply,
      hom_qbo_smul_apply]
    fin_cases j
    · refine (hwi s i).trans ?_
      fin_cases i <;> rfl
    · change (c s).mat i 0 * s (v 0 / d) + (c s).mat i 1 * s (v 1 / d) = _
      rw [map_div₀, map_div₀, hds, mul_div_assoc', mul_div_assoc', ← add_div, hvi]
      fin_cases i <;> rfl
  exact ⟨A⁻¹, fun s => by rw [smul_inv', inv_inv, eq_mul_inv_iff_mul_eq, hA]⟩

end Hilbert

open MulOpposite
open scoped RightActions

/-! ### The points of U over an algebraic closure -/

section Points

variable (k : Type*) [Field k]

/-- The points U(k̄). It is a separate type, to carry left actions. -/
def HomQboPt : Type _ := HomOhcQuadric (AlgebraicClosure k)

variable {k}

/-- An element of `HomQboSL`, as a matrix group element. -/
abbrev HomQboSL.sl (g : HomQboSL k) : SpecialLinearGroup (Fin 2) (AlgebraicClosure k) := g

/-- A matrix group element, as an element of `HomQboSL`. -/
abbrev homQboOfSL (g : SpecialLinearGroup (Fin 2) (AlgebraicClosure k)) : HomQboSL k := g

/-- An element of `HomQboPt`, as a point of the quadric. -/
abbrev HomQboPt.pt (x : HomQboPt k) : HomOhcQuadric (AlgebraicClosure k) := x

/-- A point of the quadric, as an element of `HomQboPt`. -/
abbrev homQboOfPt (x : HomOhcQuadric (AlgebraicClosure k)) : HomQboPt k := x

/-- The matrix of a point of U(k̄). -/
def HomQboPt.mat (x : HomQboPt k) : Matrix (Fin 2) (Fin 2) (AlgebraicClosure k) := x.1

theorem hom_qbo_pt_ext {x y : HomQboPt k} (e : x.mat = y.mat) : x = y := Subtype.ext e

/-- Gal(k̄/k) acts on U(k̄) through the entries. -/
noncomputable instance : MulAction (HomQboGal k) (HomQboPt k) where
  smul s x := homOhcQuadricMap (s : AlgebraicClosure k →+* AlgebraicClosure k) x
  one_smul _ := hom_qbo_pt_ext (Matrix.ext fun _ _ => rfl)
  mul_smul _ _ _ := hom_qbo_pt_ext (Matrix.ext fun _ _ => rfl)

theorem hom_qbo_pt_smul_apply (s : HomQboGal k) (x : HomQboPt k) (i j : Fin 2) :
    (s • x).mat i j = s (x.mat i j) := rfl

/-- **The left action g • M = M·g⁻¹ = gMg⁻¹** on U(k̄), from the right action M·g = g⁻¹Mg of the
manuscript. -/
noncomputable instance : MulAction (HomQboSL k) (HomQboPt k) where
  smul g x := homQboOfPt (x.pt <• g.sl⁻¹)
  one_smul x := by
    show x.pt <• (1 : SpecialLinearGroup (Fin 2) (AlgebraicClosure k))⁻¹ = x.pt
    rw [inv_one, op_one, one_smul]
  mul_smul g h x := by
    show x.pt <• (g.sl * h.sl)⁻¹ = (x.pt <• h.sl⁻¹) <• g.sl⁻¹
    rw [_root_.mul_inv_rev, op_mul, MulAction.mul_smul]

/-- The left action in terms of the right action. -/
theorem hom_qbo_left_right (g : HomQboSL k) (x : HomQboPt k) : (g • x).pt = x.pt <• g.sl⁻¹ := rfl

/-- SL₂(k) → SL₂(k̄). -/
noncomputable def homQboRat : SpecialLinearGroup (Fin 2) k →* HomQboSL k :=
  SpecialLinearGroup.map (algebraMap k (AlgebraicClosure k))

/-- The elements of SL₂(k) are fixed by the Galois group. -/
theorem hom_qbo_rat_fixed (s : HomQboGal k) (g : SpecialLinearGroup (Fin 2) k) :
    s • homQboRat g = homQboRat g :=
  hom_qbo_mat_ext (Matrix.ext fun i j => s.commutes (g.1 i j))

/-- U(k) → U(k̄), as a map to the fixed points of the Galois group. -/
noncomputable def homQboPoint (x : HomOhcQuadric k) :
    MulAction.fixedPoints (HomQboGal k) (HomQboPt k) :=
  ⟨homOhcQuadricMap (algebraMap k (AlgebraicClosure k)) x, fun s =>
    hom_qbo_pt_ext (Matrix.ext fun i j => s.commutes (x.1 i j))⟩

/-- The left action of g ∈ SL₂(k) on U(k) ⊂ U(k̄) is the right action of g⁻¹. -/
theorem hom_qbo_rat_act (g : SpecialLinearGroup (Fin 2) k) (x : HomOhcQuadric k) :
    homQboRat g • (homQboPoint x : HomQboPt k) = homQboPoint (x <• g⁻¹) := by
  refine Eq.trans ?_ (hom_ohc_quadric_map (algebraMap k (AlgebraicClosure k)) x g⁻¹).symm
  rw [map_inv]
  rfl

/-- U(k) → U(k̄) is injective. -/
theorem hom_qbo_point_injective : Injective (homQboPoint (k := k)) := fun _ _ h =>
  Subtype.ext (Matrix.map_injective (algebraMap k (AlgebraicClosure k)).injective
    (congrArg (fun z : MulAction.fixedPoints (HomQboGal k) (HomQboPt k) => z.1.mat) h))

/-- **The Galois data of U = T\SL₂** over a field k: the two actions are compatible, the action on
SL₂(k̄) is locally constant, and SL₂(k̄) is transitive on U(k̄). -/
theorem hom_qbo_galois : HomGalois (HomQboGal k) (HomQboSL k) (HomQboPt k) where
  compat s g x := by
    refine (hom_ohc_quadric_map (s : AlgebraicClosure k →+* AlgebraicClosure k) x
      g.sl⁻¹).trans ?_
    rw [map_inv]
    rfl
  smooth := hom_qbo_sl_smooth
  transitive x y := by
    obtain ⟨g, hg⟩ := hom_qoh_transitive x.pt
    obtain ⟨h, hh⟩ := hom_qoh_transitive y.pt
    refine ⟨homQboOfSL (h⁻¹ * g), ?_⟩
    show x.pt <• (h⁻¹ * g)⁻¹ = y.pt
    rw [← hg, ← hh, smul_smul, ← op_mul]
    congr 2
    group

/-- SL₂(k) is transitive on U(k): two points of U(k) are in one rational orbit. -/
theorem hom_qbo_point_orbit (x y : HomOhcQuadric k) :
    (homRationalOrbit (HomQboGal k) (HomQboSL k) (HomQboPt k)).r (homQboPoint x)
      (homQboPoint y) := by
  obtain ⟨g, rfl⟩ := hom_qoh_transitive x
  obtain ⟨h, rfl⟩ := hom_qoh_transitive y
  refine ⟨homQboRat (h⁻¹ * g), fun s => hom_qbo_rat_fixed s _, ?_⟩
  rw [hom_qbo_rat_act, smul_smul, ← op_mul]
  congr 4
  group

variable [CharZero k]

/-- An element of k̄ fixed by the Galois group is in k, for k of characteristic zero. -/
theorem hom_qbo_fixed_entry {x : AlgebraicClosure k} (hx : ∀ s : HomQboGal k, s x = x) :
    ∃ y : k, algebraMap k (AlgebraicClosure k) y = x := by
  have h1 : x ∈ IntermediateField.fixedField (⊤ : Subgroup (HomQboGal k)) := fun s => hx s.1
  rwa [InfiniteGalois.fixedField_bot, IntermediateField.mem_bot] at h1

/-- **The Galois-fixed points of U(k̄) are U(k).** -/
theorem hom_qbo_point_surjective : Surjective (homQboPoint (k := k)) := by
  rintro ⟨x, hx⟩
  have h (i j : Fin 2) : ∃ y : k, algebraMap k (AlgebraicClosure k) y = x.mat i j :=
    hom_qbo_fixed_entry fun s => congrArg (fun z => HomQboPt.mat z i j) (hx s)
  choose y hy using h
  have hi := (algebraMap k (AlgebraicClosure k)).injective
  have h1 : x.mat.trace = 1 := x.2.1
  have h2 : x.mat.det = 0 := x.2.2
  rw [trace_fin_two, ← hy, ← hy, ← map_add, ← map_one (algebraMap k (AlgebraicClosure k))] at h1
  rw [det_fin_two, ← hy, ← hy, ← hy, ← hy, ← map_mul, ← map_mul, ← map_sub,
    ← map_zero (algebraMap k (AlgebraicClosure k))] at h2
  exact ⟨⟨Matrix.of y, by rw [trace_fin_two]; exact hi h1, by rw [det_fin_two]; exact hi h2⟩,
    Subtype.ext (hom_qbo_pt_ext (Matrix.ext fun i j => hy i j))⟩

/-- **The Galois-fixed elements of SL₂(k̄) are SL₂(k).** -/
theorem hom_qbo_rat_surjective {g : HomQboSL k} (hg : ∀ s : HomQboGal k, s • g = g) :
    ∃ h, homQboRat h = g := by
  have h (i j : Fin 2) : ∃ y : k, algebraMap k (AlgebraicClosure k) y = g.mat i j :=
    hom_qbo_fixed_entry fun s => congrArg (fun z => HomQboSL.mat z i j) (hg s)
  choose y hy using h
  have h2 : g.mat.det = 1 := g.2
  rw [det_fin_two, ← hy, ← hy, ← hy, ← hy, ← map_mul, ← map_mul, ← map_sub,
    ← map_one (algebraMap k (AlgebraicClosure k))] at h2
  exact ⟨⟨Matrix.of y, by rw [det_fin_two]; exact (algebraMap k (AlgebraicClosure k)).injective h2⟩,
    hom_qbo_mat_ext (Matrix.ext fun i j => hy i j)⟩

/-- **U(k) is one orbit**, in the form used by `hom_orbit_fourier`. -/
theorem hom_qbo_one_orbit (x y : MulAction.fixedPoints (HomQboGal k) (HomQboPt k)) :
    (homRationalOrbit (HomQboGal k) (HomQboSL k) (HomQboPt k)).r x y := by
  obtain ⟨x, rfl⟩ := hom_qbo_point_surjective x
  obtain ⟨y, rfl⟩ := hom_qbo_point_surjective y
  exact hom_qbo_point_orbit x y

/-- **H¹(k, G_x) = 0** for the stabilizer of every rational point x. For x = z₀ the stabilizer is
the diagonal torus, and this is Hilbert's Theorem 90. Here it follows from H¹(k, SL₂) = 0 and the
transitivity of SL₂(k) on U(k). -/
theorem hom_qbo_stabilizer_trivial (x : MulAction.fixedPoints (HomQboGal k) (HomQboPt k))
    (a : HomH1 (HomQboGal k) (MulAction.stabilizer (HomQboSL k) (x : HomQboPt k))) :
    a = homTrivial (HomQboGal k) _ := by
  induction a using Quotient.inductionOn with
  | h c =>
    obtain ⟨g, hg⟩ := hom_qbo_hilbert ⟨c.2.1, c.2.2.1, fun _ => Subgroup.mem_top _⟩
    obtain ⟨y, hy⟩ := hom_class_surjective hom_qbo_galois x c hg
    rw [← hom_class_self hom_qbo_galois x, ← hy, hom_class_iff]
    exact hom_qbo_one_orbit y x

end Points

section Torus

variable {k : Type*} [Field k]

/-- The geometric stabilizer of z₀ is the diagonal torus T(k̄). -/
theorem hom_qbo_stabilizer_torus (g : HomQboSL k) :
    g ∈ MulAction.stabilizer (HomQboSL k) (homQboPoint (homOhcBase k).pt : HomQboPt k) ↔
      ∃ t : (AlgebraicClosure k)ˣ, homQohTorus (AlgebraicClosure k) t = g := by
  have h0 : ((homQboPoint (homOhcBase k).pt : HomQboPt k) : HomOhcQuadric (AlgebraicClosure k)) =
      (homOhcBase (AlgebraicClosure k)).pt := hom_ohc_base_map _
  rw [← inv_mem_iff, MulAction.mem_stabilizer_iff, h0]
  refine Iff.trans ?_ (hom_qoh_stabilizer_torus g.sl)
  show (homOhcBase (AlgebraicClosure k)).pt <• (g.sl⁻¹)⁻¹ = (homOhcBase (AlgebraicClosure k)).pt ↔ _
  rw [inv_inv]

/-- The Galois action on T(k̄) is the action on t: the torus is split. -/
theorem hom_qbo_torus_smul (s : HomQboGal k) (t : (AlgebraicClosure k)ˣ) :
    s • homQboOfSL (homQohTorus (AlgebraicClosure k) t) =
      homQboOfSL (homQohTorus (AlgebraicClosure k)
        (Units.map (s : AlgebraicClosure k →* AlgebraicClosure k) t)) := by
  refine hom_qbo_mat_ext (Matrix.ext fun i j => ?_)
  rw [hom_qbo_smul_apply]
  fin_cases i <;> fin_cases j
  · rfl
  · exact map_zero s
  · exact map_zero s
  · rfl

end Torus

open Filter

/-! ### Restriction to a local Galois group -/

section Local

variable {k K : Type*} [Field k] [Field K]

/-- An embedding of k̄ in K̄ over φ : k → K exists. -/
theorem hom_qbo_emb_exists (φ : k →+* K) : ∃ e : AlgebraicClosure k →+* AlgebraicClosure K,
    ∀ x, e (algebraMap k (AlgebraicClosure k) x) = algebraMap K (AlgebraicClosure K) (φ x) := by
  letI : Algebra k (AlgebraicClosure K) := ((algebraMap K (AlgebraicClosure K)).comp φ).toAlgebra
  let e : AlgebraicClosure k →ₐ[k] AlgebraicClosure K := IsAlgClosed.lift
  exact ⟨e, fun x => e.commutes x⟩

/-- A chosen embedding k̄ → K̄ over φ : k → K. -/
noncomputable def homQboEmb (φ : k →+* K) : AlgebraicClosure k →+* AlgebraicClosure K :=
  (hom_qbo_emb_exists φ).choose

theorem hom_qbo_emb (φ : k →+* K) (x : k) : homQboEmb φ (algebraMap k (AlgebraicClosure k) x) =
    algebraMap K (AlgebraicClosure K) (φ x) := (hom_qbo_emb_exists φ).choose_spec x

/-- An automorphism of K̄ over K preserves the image of k̄, and so restricts to k̄. -/
theorem hom_qbo_restrict_exists (φ : k →+* K) : ∃ r : HomQboGal K →* HomQboGal k,
    ∀ s x, homQboEmb φ (r s x) = s (homQboEmb φ x) := by
  letI : Algebra k (AlgebraicClosure K) := ((algebraMap K (AlgebraicClosure K)).comp φ).toAlgebra
  letI : Algebra (AlgebraicClosure k) (AlgebraicClosure K) := (homQboEmb φ).toAlgebra
  haveI : IsScalarTower k (AlgebraicClosure k) (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun x => (hom_qbo_emb φ x).symm
  let i : HomQboGal K →* (AlgebraicClosure K ≃ₐ[k] AlgebraicClosure K) :=
    { toFun := fun s => AlgEquiv.ofRingEquiv (f := s.toRingEquiv) fun x => s.commutes (φ x)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  exact ⟨(AlgEquiv.restrictNormalHom (AlgebraicClosure k)).comp i, fun s x =>
    AlgEquiv.restrictNormal_commutes (i s) (AlgebraicClosure k) x⟩

/-- **Restriction Gal(K̄/K) → Gal(k̄/k)** along the chosen embedding. -/
noncomputable def homQboRestrict (φ : k →+* K) : HomQboGal K →* HomQboGal k :=
  (hom_qbo_restrict_exists φ).choose

/-- The defining property of the restriction. It determines the map, since k̄ → K̄ is injective. -/
theorem hom_qbo_restrict (φ : k →+* K) (s : HomQboGal K) (x : AlgebraicClosure k) :
    homQboEmb φ (homQboRestrict φ s x) = s (homQboEmb φ x) :=
  (hom_qbo_restrict_exists φ).choose_spec s x

/-- Restriction is continuous for the Krull topologies. -/
theorem hom_qbo_restrict_continuous (φ : k →+* K) : Continuous (homQboRestrict φ) := by
  refine continuous_of_continuousAt_one _ ?_
  rw [ContinuousAt, map_one]
  intro A hA
  obtain ⟨E, hE, hEA⟩ := (krullTopology_mem_nhds_one_iff k _ A).1 hA
  let b := Module.finBasis k E
  have h1 : ∀ᶠ s : HomQboGal K in nhds 1, ∀ i, s (homQboEmb φ (b i)) = homQboEmb φ (b i) :=
    eventually_all.2 fun i => (hom_qbo_entry_smooth (homQboEmb φ (b i))).eventually_eq 1
  show ∀ᶠ s in nhds 1, homQboRestrict φ s ∈ A
  filter_upwards [h1] with s hs
  refine hEA ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_)
  have h2 : (homQboRestrict φ s).toLinearMap ∘ₗ E.val.toLinearMap = E.val.toLinearMap :=
    b.ext fun i => (homQboEmb φ).injective ((hom_qbo_restrict φ s (b i)).trans (hs i))
  exact LinearMap.congr_fun h2 ⟨x, hx⟩

/-- SL₂(k̄) → SL₂(K̄). -/
noncomputable def homQboGroupMap (φ : k →+* K) : HomQboSL k →* HomQboSL K :=
  SpecialLinearGroup.map (homQboEmb φ)

/-- U(k̄) → U(K̄). -/
noncomputable def homQboSpaceMap (φ : k →+* K) : HomQboPt k → HomQboPt K :=
  homOhcQuadricMap (homQboEmb φ)

/-- On U(k) the map U(k̄) → U(K̄) is the map U(k) → U(K) given by φ. -/
theorem hom_qbo_space_point (φ : k →+* K) (x : HomOhcQuadric k) :
    homQboSpaceMap φ (homQboPoint x : HomQboPt k) =
      (homQboPoint (homOhcQuadricMap φ x) : HomQboPt K) :=
  hom_qbo_pt_ext (Matrix.ext fun i j => hom_qbo_emb φ (x.1 i j))

end Local

/-! ### Places and localization -/

section Places

variable {F : Type*} [Field F] {I : Type*} {K : I → Type*} [∀ v, Field (K v)]

/-- **The localization data of U = T\SL₂.** F is a field with embeddings in fields K_v, in the
application the completions. All fields of `HomPlaces` are proved. -/
theorem hom_qbo_places (φ : ∀ v, F →+* K v) :
    HomPlaces (fun v => homQboRestrict (φ v)) (fun v => homQboGroupMap (φ v))
      (fun v => homQboSpaceMap (φ v)) where
  global := hom_qbo_galois
  localSpace _ := hom_qbo_galois
  continuous v := hom_qbo_restrict_continuous (φ v)
  group v s g := hom_qbo_mat_ext (Matrix.ext fun i j => hom_qbo_restrict (φ v) s (g.mat i j))
  space v s x := hom_qbo_pt_ext (Matrix.ext fun i j => hom_qbo_restrict (φ v) s (x.mat i j))
  action v g x := by
    refine (hom_ohc_quadric_map (homQboEmb (φ v)) x
      g.sl⁻¹).trans ?_
    rw [map_inv]
    rfl

/-- The local point of a rational point. -/
theorem hom_qbo_local_point (φ : ∀ v, F →+* K v) (v : I) (x : HomOhcQuadric F) :
    homLocalPoint (hom_qbo_places φ) v (homQboPoint x) =
      homQboPoint (homOhcQuadricMap (φ v) x) := Subtype.ext (hom_qbo_space_point (φ v) x)

/-- **The Hasse principle for SL₂.** The hypothesis at the places is not used, since
H¹(F, SL₂) = 0. -/
theorem hom_qbo_hasse (φ : ∀ v, F →+* K v) :
    HomHasse (fun v => homQboRestrict (φ v)) (fun v => homQboGroupMap (φ v)) :=
  fun _ hc _ => hom_qbo_hilbert hc

end Places

/-! ### Integral points and adelic points -/

section Integral

/-- **SL₂(𝒪) is transitive on U(𝒪)**, for a nonarchimedean multiplicative absolute value a: an
integral point is z₀·g with g integral. Since the trace is one, a diagonal entry is a unit. -/
theorem hom_qbo_integral_lift {k : Type*} [Field k] {a : k →*₀ ℝ} (h0 : ∀ x, 0 ≤ a x)
    (hu : ∀ x y, a (x + y) ≤ max (a x) (a y)) {M : HomOhcQuadric k} (hM : HomOhcIntegral a M.1) :
    ∃ g : SpecialLinearGroup (Fin 2) k, HomOhcIntegral a g.1 ∧ (homOhcBase k).pt <• g = M := by
  have h1 := M.2.1
  have h2 := M.2.2
  rw [trace_fin_two] at h1
  rw [det_fin_two] at h2
  have hn := hom_ohc_abs_neg h0
  by_cases h : a (M.1 0 0) = 1
  · have h3 : M.1 0 0 ≠ 0 := fun h4 => by simp [h4] at h
    refine ⟨⟨!![M.1 0 0, M.1 0 1; -(M.1 1 0 / M.1 0 0), 1], ?_⟩, ?_, Subtype.ext ?_⟩
    · rw [det_fin_two_of]
      field_simp
      linear_combination M.1 0 0 * h1 - h2
    · intro i j
      fin_cases i <;> fin_cases j
      · exact hM 0 0
      · exact hM 0 1
      · simpa [hn, h] using hM 1 0
      · simp
    · refine (hom_ohc_base_act _).trans ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h3]
      field_simp
      linear_combination -h2
  · have h4 : a (M.1 1 1) = 1 := by
      refine le_antisymm (hM 1 1) ?_
      by_contra! h5
      have h6 := hu (M.1 0 0) (M.1 1 1)
      rw [h1, map_one] at h6
      exact h6.not_lt (max_lt (lt_of_le_of_ne (hM 0 0) h) h5)
    have h3 : M.1 1 1 ≠ 0 := fun h5 => by simp [h5] at h4
    refine ⟨⟨!![M.1 1 0, M.1 1 1; -1, M.1 0 1 / M.1 1 1], ?_⟩, ?_, Subtype.ext ?_⟩
    · rw [det_fin_two_of]
      field_simp
      linear_combination M.1 1 1 * h1 - h2
    · intro i j
      fin_cases i <;> fin_cases j
      · exact hM 1 0
      · exact hM 1 1
      · simp [hn]
      · simpa [h4] using hM 0 1
    · refine (hom_ohc_base_act _).trans ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h3]
      field_simp
      linear_combination -h2

variable {F : Type*} [Field F] {I : Type*} {K : I → Type*} [∀ v, Field (K v)]
  (Pl : HomOhcPlaces F K)

/-- Two integral points at a nonarchimedean place differ by an integral element of SL₂. -/
theorem hom_qbo_integral_transitive {v : I}
    (hu : ∀ x y, Pl.abs v (x + y) ≤ max (Pl.abs v x) (Pl.abs v y)) {M N : HomOhcQuadric (K v)}
    (hM : HomOhcIntegral (Pl.abs v) M.1) (hN : HomOhcIntegral (Pl.abs v) N.1) :
    ∃ g : SpecialLinearGroup (Fin 2) (K v), HomOhcIntegral (Pl.abs v) g.1 ∧ M <• g = N := by
  obtain ⟨g, hg, rfl⟩ := hom_qbo_integral_lift (Pl.nonneg v) hu hM
  obtain ⟨h, hh, rfl⟩ := hom_qbo_integral_lift (Pl.nonneg v) hu hN
  refine ⟨g⁻¹ * h, hom_ohc_integral_mul hu (Pl.nonneg v)
    (hom_ohc_integral_inv (Pl.nonneg v) hg) hh, ?_⟩
  rw [smul_smul, ← op_mul, mul_inv_cancel_left]

/-- The subgroup of SL₂(K_v) generated by the matrices with |g_ij| ≤ 1. At a nonarchimedean place it
is the set of these matrices, SL₂(𝒪_v). -/
def homQboUnits (v : I) : Subgroup (SpecialLinearGroup (Fin 2) (K v)) :=
  Subgroup.closure {g | HomOhcIntegral (Pl.abs v) g.1}

/-- At a nonarchimedean place `homQboUnits` is SL₂(𝒪_v). -/
theorem hom_qbo_units_mem {v : I}
    (hu : ∀ x y, Pl.abs v (x + y) ≤ max (Pl.abs v x) (Pl.abs v y))
    (g : SpecialLinearGroup (Fin 2) (K v)) :
    g ∈ homQboUnits Pl v ↔ HomOhcIntegral (Pl.abs v) g.1 := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  refine Subgroup.closure_induction (p := fun g _ => HomOhcIntegral (Pl.abs v) g.1)
    (fun _ hx => hx) ?_ (fun x y _ _ hx hy => hom_ohc_integral_mul hu (Pl.nonneg v) hx hy)
    (fun x _ hx => hom_ohc_integral_inv (Pl.nonneg v) hx) h
  intro i j
  fin_cases i <;> fin_cases j <;> simp

/-- The integral points U(𝒪_v), as Galois-fixed points of U(K̄_v). -/
def homQboModel (v : I) : Set (MulAction.fixedPoints (HomQboGal (K v)) (HomQboPt (K v))) :=
  homQboPoint '' {M | HomOhcIntegral (Pl.abs v) M.1}

/-- The integral elements, as a subgroup of SL₂(K̄_v). -/
noncomputable def homQboLevel (v : I) : Subgroup (HomQboSL (K v)) :=
  (homQboUnits Pl v).map homQboRat

/-- **The integral data of U = T\SL₂**, over a field F of characteristic zero with the places `Pl`.
All fields of `HomIntegral` are proved. -/
theorem hom_qbo_integral [CharZero F] :
    HomIntegral (hom_qbo_places Pl.emb) (homQboModel Pl) (homQboLevel Pl) where
  rational z := by
    obtain ⟨x, rfl⟩ := hom_qbo_point_surjective z
    filter_upwards [hom_ohc_integral_rational Pl x.1] with v hv
    exact ⟨_, hv, (hom_qbo_local_point Pl.emb v x).symm⟩
  fixed v := by
    rintro _ ⟨g, -, rfl⟩ s
    exact hom_qbo_rat_fixed s g
  transitive := by
    filter_upwards [Pl.ultra] with v hu
    rintro _ ⟨M, hM, rfl⟩ _ ⟨N, hN, rfl⟩
    obtain ⟨g, hg, rfl⟩ := hom_qbo_integral_transitive Pl hu hM hN
    refine ⟨homQboRat g⁻¹, ⟨g⁻¹, inv_mem ((hom_qbo_units_mem Pl hu g).2 hg), rfl⟩, ?_⟩
    rw [hom_qbo_rat_act, inv_inv]

/-- The points U(𝔸) of the quadric as adelic points in the sense of `HomAdelic`. -/
noncomputable def homQboAdelic (y : HomOhcAdelicQuadric Pl) : HomAdelic (homQboModel Pl) :=
  ⟨fun v => homQboPoint (y.1 v), y.2.mono fun v hv => ⟨y.1 v, hv, rfl⟩⟩

/-- **The two forms of U(𝔸) agree**, for fields K_v of characteristic zero. -/
theorem hom_qbo_adelic_bijective [∀ v, CharZero (K v)] : Bijective (homQboAdelic Pl) := by
  refine ⟨fun x y h => Subtype.ext (funext fun v => hom_qbo_point_injective
    (congrFun (congrArg Subtype.val h) v)), fun y => ?_⟩
  choose x hx using fun v => hom_qbo_point_surjective (y.1 v)
  refine ⟨⟨x, y.2.mono fun v hv => ?_⟩, Subtype.ext (funext hx)⟩
  obtain ⟨M, hM, hMv⟩ := hv
  rw [hom_qbo_point_injective ((hx v).trans hMv.symm)]
  exact hM

/-- **U(𝔸) = z₀·SL₂(𝔸)**, for the right action of the manuscript and the group
`homOhcAdelicGroup`. -/
theorem hom_qbo_adelic_transitive (y : HomOhcAdelicQuadric Pl) :
    ∃ g : homOhcAdelicGroup Pl, homQohDiag Pl (homOhcBase F).pt <• g = y := by
  have h (v : I) : ∃ g : SpecialLinearGroup (Fin 2) (K v), (homOhcBase (K v)).pt <• g = y.1 v ∧
      ((∀ x z, Pl.abs v (x + z) ≤ max (Pl.abs v x) (Pl.abs v z)) →
        HomOhcIntegral (Pl.abs v) (y.1 v).1 → HomOhcIntegral (Pl.abs v) g.1) := by
    by_cases hv : (∀ x z, Pl.abs v (x + z) ≤ max (Pl.abs v x) (Pl.abs v z)) ∧
        HomOhcIntegral (Pl.abs v) (y.1 v).1
    · obtain ⟨g, hg, hy⟩ := hom_qbo_integral_lift (Pl.nonneg v) hv.1 hv.2
      exact ⟨g, hy, fun _ _ => hg⟩
    · obtain ⟨g, hy⟩ := hom_qoh_transitive (y.1 v)
      exact ⟨g, hy, fun h1 h2 => absurd ⟨h1, h2⟩ hv⟩
  choose g hg hi using h
  refine ⟨⟨g, ?_⟩, Subtype.ext (funext fun v => ?_)⟩
  · show ∀ᶠ v in cofinite, HomOhcIntegral (Pl.abs v) (g v).1
    filter_upwards [Pl.ultra, y.2] with v h1 h2 using hi v h1 h2
  · refine Eq.trans ?_ (hg v)
    exact congrArg (fun z => z <• g v) (hom_ohc_base_map (Pl.emb v))

variable [CharZero F] [∀ v, CharZero (K v)]

/-- **Ω_z = U(𝔸) for every rational point z.** -/
theorem hom_qbo_adelic_orbit (z : MulAction.fixedPoints (HomQboGal F) (HomQboPt F)) :
    homAdelicOrbit (hom_qbo_places Pl.emb) (homQboModel Pl) (homQboLevel Pl) z = univ :=
  eq_univ_of_forall fun y => (hom_adelic_iff _ (hom_qbo_integral Pl) z y).2 fun _ =>
    hom_qbo_one_orbit _ _

/-- The adelic orbit of each class of rational points is U(𝔸). -/
theorem hom_qbo_orbit_set
    (w : Quotient (homRationalOrbit (HomQboGal F) (HomQboSL F) (HomQboPt F))) :
    homOrbitSet (hom_qbo_places Pl.emb) (hom_qbo_integral Pl) w = univ := by
  induction w using Quotient.inductionOn with
  | h z => exact hom_qbo_adelic_orbit Pl z

end Integral

open scoped LaurentPolynomial

/-! ### The group Pic(T) and the characters of the Galois group -/

section Picard

variable (k : Type*) [Field k]

/-- k[t, t⁻¹] is a domain. -/
theorem hom_qbo_laurent_domain : IsDomain k[T;T⁻¹] :=
  IsLocalization.isDomain_of_le_nonZeroDivisors
    (M := Submonoid.powers (Polynomial.X : Polynomial k)) (Polynomial k)
    (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero)

/-- k[t, t⁻¹] is a principal ideal domain. -/
theorem hom_qbo_laurent_pid : IsPrincipalIdealRing k[T;T⁻¹] := by
  refine ⟨fun J => ?_⟩
  rw [← IsLocalization.map_comap (Submonoid.powers (Polynomial.X : Polynomial k)) k[T;T⁻¹] J]
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal
    (J.comap (algebraMap (Polynomial k) k[T;T⁻¹]))).principal
  refine ⟨algebraMap (Polynomial k) k[T;T⁻¹] a, ?_⟩
  rw [ha, Ideal.submodule_span_eq, Ideal.map_span, image_singleton, Ideal.submodule_span_eq]

/-- **Pic(T) for the split torus T = Spec k[t, t⁻¹]**, as the class group of this domain. -/
def HomQboPic : Type _ :=
  haveI := hom_qbo_laurent_domain k
  Additive (ClassGroup k[T;T⁻¹])

noncomputable instance : AddCommGroup (HomQboPic k) :=
  haveI := hom_qbo_laurent_domain k
  inferInstanceAs (AddCommGroup (Additive (ClassGroup k[T;T⁻¹])))

/-- **Pic(T) = 0.** -/
theorem hom_qbo_pic_trivial : Subsingleton (HomQboPic k) := by
  haveI := hom_qbo_laurent_domain k
  haveI := hom_qbo_laurent_pid k
  have h : Subsingleton (ClassGroup k[T;T⁻¹]) :=
    Fintype.card_le_one_iff_subsingleton.1 card_classGroup_eq_one.le
  exact h

noncomputable instance : Fintype (HomQboPic k) :=
  haveI := hom_qbo_pic_trivial k
  Fintype.ofSubsingleton 0

variable {k}

/-- **Hom_cont(Gal(k̄/k), ℤ) = 0.** This is H¹(k, ℤ) for the trivial action. Here ℤ is the character
group of T, and also Pic of U over k̄ with its trivial Galois action. -/
theorem hom_qbo_character_zero [CharZero k] {f : HomQboGal k → ℤ} (hf : IsLocallyConstant f)
    (hadd : ∀ s t, f (s * t) = f s + f t) (s : HomQboGal k) : f s = 0 := by
  have h1 : f 1 = 0 := by simpa using hadd 1 1
  have hp (n : ℕ) : f (s ^ n) = n * f s := by
    induction n with
    | zero => simp [h1]
    | succ n ih => rw [pow_succ, hadd, ih]; push_cast; ring
  by_contra h0
  haveI := hf.range_finite.to_subtype
  refine not_injective_infinite_finite (fun n : ℕ => (⟨f (s ^ n), s ^ n, rfl⟩ : range f))
    fun m n hmn => ?_
  have h2 : f (s ^ m) = f (s ^ n) := congrArg Subtype.val hmn
  rw [hp, hp] at h2
  exact_mod_cast mul_right_cancel₀ h0 h2

end Picard

/-! ### The pairing, the mass and the orbit identity -/

section Identity

variable {F : Type*} [Field F] {I : Type*} {K : I → Type*} [∀ v, Field (K v)]
  (Pl : HomOhcPlaces F K)

/-- The set U(F)/SL₂(F) of rational orbits. -/
abbrev HomQboOrbits (F : Type*) [Field F] : Type _ :=
  Quotient (homRationalOrbit (HomQboGal F) (HomQboSL F) (HomQboPt F))

/-- **The orbit index of a rational point**: U(F) → U(F)/SL₂(F). -/
noncomputable def homQboIndex (x : HomOhcQuadric F) : HomQboOrbits F :=
  Quotient.mk _ (homQboPoint x)

/-- The base point z₀ = diag(1, 0), as a Galois-fixed point. -/
noncomputable abbrev homQboBase (F : Type*) [Field F] :
    MulAction.fixedPoints (HomQboGal F) (HomQboPt F) := homQboPoint (homOhcBase F).pt

/-- The image of a rational point in U(𝔸) has the local points of `homLocalPoint` as components. -/
theorem hom_qbo_diag (x : HomOhcQuadric F) (v : I) :
    (homQboAdelic Pl (homQohDiag Pl x)).1 v =
      homLocalPoint (hom_qbo_places Pl.emb) v (homQboPoint x) :=
  (hom_qbo_local_point Pl.emb v x).symm

/-- The pairing of Pic(T) with the local cohomology of T. It is constant, since Pic(T) = 0. -/
noncomputable def homQboPair (v : I) (_ : HomQboPic F)
    (_ : HomH1 (HomQboGal (K v)) (MulAction.stabilizer (HomQboSL (K v))
      (homLocalPoint (hom_qbo_places Pl.emb) v (homQboBase F) : HomQboPt (K v)))) : ℂ := 1

variable [CharZero F]

/-- **The orbit index takes one value**, and every class of U(F)/SL₂(F) is the class of a point of
U(F). -/
theorem hom_qbo_index : (∀ x : HomOhcQuadric F, homQboIndex x = homQboIndex (homOhcBase F).pt) ∧
    ∀ w : HomQboOrbits F, w = homQboIndex (homOhcBase F).pt := by
  refine ⟨fun x => Quotient.sound (hom_qbo_point_orbit _ _), fun w => ?_⟩
  induction w using Quotient.inductionOn with
  | h z => exact Quotient.sound (hom_qbo_one_orbit _ _)

/-- ker¹(F, G_z) has one element, for every rational point z. -/
theorem hom_qbo_kernel (φ : ∀ v, F →+* K v)
    (z : MulAction.fixedPoints (HomQboGal F) (HomQboPt F)) :
    Nat.card (homKernel (hom_qbo_places φ) z) = 1 := by
  have h1 : homTrivial (HomQboGal F) _ ∈ homKernel (hom_qbo_places φ) z := by
    intro v
    rw [← hom_class_self hom_qbo_galois z, hom_localize_class]
    exact hom_class_self _ _
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b => Subtype.ext ((hom_qbo_stabilizer_trivial z a.1).trans
    (hom_qbo_stabilizer_trivial z b.1).symm)⟩, ⟨⟨_, h1⟩⟩⟩

/-- **The mass input is τ(T) = 1.** For this U the mass formula `HomMass` says exactly that the
weight of the one orbit is one. Nothing is claimed about the Tamagawa measure of T. -/
theorem hom_qbo_mass_iff (φ : ∀ v, F →+* K v) (τ : HomQboOrbits F → ℝ) :
    HomMass (B := HomQboPic F) (hom_qbo_places φ) τ ↔ τ (homQboIndex (homOhcBase F).pt) = 1 := by
  haveI := hom_qbo_pic_trivial F
  have hc : Fintype.card (HomQboPic F) = 1 :=
    Fintype.card_eq_one_iff.2 ⟨0, fun _ => Subsingleton.elim _ _⟩
  unfold HomMass
  simp only [hom_qbo_kernel, hc, Nat.cast_one, mul_one]
  exact ⟨fun h => h _, fun h z => (congrArg τ (hom_qbo_index.2 _)).trans h⟩

variable [∀ v, CharZero (K v)]

omit [CharZero F] in
/-- **The pairing data.** A family of functions satisfies `HomPairing` for Pic(T) if and only if all
its values are one. So the data exist, and there is no choice. -/
theorem hom_qbo_pairing_iff
    (pair : ∀ v, HomQboPic F → HomH1 (HomQboGal (K v)) (MulAction.stabilizer (HomQboSL (K v))
      (homLocalPoint (hom_qbo_places Pl.emb) v (homQboBase F) : HomQboPt (K v))) → ℂ) :
    HomPairing (hom_qbo_places Pl.emb) (homQboBase F) pair ↔ ∀ v b a, pair v b a = 1 := by
  haveI := hom_qbo_pic_trivial F
  constructor
  · intro h v b a
    rw [Subsingleton.elim b 0]
    exact h.zero v a
  · intro h
    refine ⟨fun v a => h v 0 a, fun v b c a => by rw [h, h, h, one_mul], fun v b => h v b _, ?_⟩
    intro a _
    refine ⟨fun _ => ⟨homTrivial _ _, fun v => ?_⟩, fun _ b => ?_⟩
    · exact (hom_qbo_stabilizer_trivial _ _).trans (hom_qbo_stabilizer_trivial _ (a v)).symm
    · simp only [h, finprod_one]

omit [CharZero F] in
/-- The constant pairing satisfies `HomPairing`. -/
theorem hom_qbo_pairing :
    HomPairing (hom_qbo_places Pl.emb) (homQboBase F) (homQboPair Pl) :=
  (hom_qbo_pairing_iff Pl _).2 fun _ _ _ => rfl

omit [CharZero F] [∀ v, CharZero (K v)] in
/-- Every evaluation is the constant one. -/
theorem hom_qbo_eval (b : HomQboPic F) (y : HomAdelic (homQboModel Pl)) :
    homEval (hom_qbo_places Pl.emb) (homQboBase F) (homQboPair Pl) b y = 1 := finprod_one

omit [CharZero F] [∀ v, CharZero (K v)] in
/-- The sum of the evaluations over Pic(T) is one at every adelic point. -/
theorem hom_qbo_eval_sum (y : HomAdelic (homQboModel Pl)) :
    ∑ b, homEval (hom_qbo_places Pl.emb) (homQboBase F) (homQboPair Pl) b y = 1 := by
  haveI := hom_qbo_pic_trivial F
  rw [Fintype.sum_subsingleton _ (0 : HomQboPic F), hom_qbo_eval]

/-- The left side of (13.6) at y ∈ U(𝔸), with weights τ on the rational orbits. -/
noncomputable def homQboTerm (τ : HomQboOrbits F → ℝ) (y : HomOhcAdelicQuadric Pl)
    (w : HomQboOrbits F) : ℂ :=
  (homOrbitSet (hom_qbo_places Pl.emb) (hom_qbo_integral Pl) w).indicator (fun _ => (τ w : ℂ))
    (homQboAdelic Pl y)

/-- **The orbit identity for U = T\SL₂.** It is `hom_orbit_fourier` for the data constructed here.
The only hypothesis left is the mass input τ(T) = 1. τ is an arbitrary real weight on the orbits,
not a Tamagawa measure. -/
theorem hom_qbo_fourier {τ : HomQboOrbits F → ℝ} (hτ : τ (homQboIndex (homOhcBase F).pt) = 1)
    (y : HomOhcAdelicQuadric Pl) :
    HasSum (homQboTerm Pl τ y) (∑ b, homEval (hom_qbo_places Pl.emb) (homQboBase F) (homQboPair Pl)
      b (homQboAdelic Pl y)) :=
  hom_orbit_fourier (hom_qbo_places Pl.emb) (hom_qbo_hasse Pl.emb) (hom_qbo_integral Pl)
    (hom_qbo_pairing Pl) ((hom_qbo_mass_iff Pl.emb τ).2 hτ) (homQboAdelic Pl y)

/-- **The mass input cannot be dropped.** At each y ∈ U(𝔸) the orbit sum is τ(T), so the identity
holds if and only if τ(T) = 1. -/
theorem hom_qbo_fourier_iff (τ : HomQboOrbits F → ℝ) (y : HomOhcAdelicQuadric Pl) :
    HasSum (homQboTerm Pl τ y) (τ (homQboIndex (homOhcBase F).pt) : ℂ) ∧
      (HasSum (homQboTerm Pl τ y) 1 ↔ τ (homQboIndex (homOhcBase F).pt) = 1) := by
  have h1 : HasSum (homQboTerm Pl τ y) (τ (homQboIndex (homOhcBase F).pt) : ℂ) := by
    have h2 : homQboTerm Pl τ y (homQboIndex (homOhcBase F).pt) =
        (τ (homQboIndex (homOhcBase F).pt) : ℂ) :=
      indicator_of_mem (by rw [hom_qbo_orbit_set]; exact mem_univ _) _
    rw [← h2]
    exact hasSum_single _ fun w hw => absurd (hom_qbo_index.2 w) hw
  refine ⟨h1, fun h => ?_, fun h => ?_⟩
  · exact_mod_cast h1.unique h
  · rw [h, Complex.ofReal_one] at h1
    exact h1

/-- **The missing comparison, as a premise.** `Br` stands for Br(U)/Br(F) and `ev` for the Brauer
evaluations e_b on U(𝔸), normalized at z₀. The premise says that Br ≅ Pic(T), and that e_b is the
product of the local pairings with the transporter classes. Source: Colliot-Thélène–Xu,
Proposition 2.10(ii) and diagram (3.1), whose commutativity comes from Proposition 2.9. Brauer
groups of varieties are not in Mathlib, and this premise is not proved here.

Here `Br` and `ev` are arbitrary. Since Pic(T) = 0, the premise is equivalent to: `Br` is trivial
and every `ev b` is the constant one (`hom_qbo_comparison_iff`). That `Br` is the Brauer quotient
of U is not expressed in the type. -/
def HomQboComparison {Br : Type*} [AddCommGroup Br] (ev : Br → HomOhcAdelicQuadric Pl → ℂ) :
    Prop :=
  ∃ j : Br ≃+ HomQboPic F, ∀ b y, ev b y =
    homEval (hom_qbo_places Pl.emb) (homQboBase F) (homQboPair Pl) (j b) (homQboAdelic Pl y)

omit [CharZero F] [∀ v, CharZero (K v)] in
/-- The content of the premise: `Br` is trivial and every evaluation is the constant one. -/
theorem hom_qbo_comparison_iff {Br : Type*} [AddCommGroup Br]
    (ev : Br → HomOhcAdelicQuadric Pl → ℂ) :
    HomQboComparison Pl ev ↔ Subsingleton Br ∧ ∀ b y, ev b y = 1 := by
  haveI := hom_qbo_pic_trivial F
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j.injective.subsingleton, fun b y => (hj b y).trans (hom_qbo_eval Pl _ _)⟩
  · rintro ⟨h, he⟩
    exact ⟨{ toFun := fun _ => 0
             invFun := fun _ => 0
             left_inv := fun _ => Subsingleton.elim _ _
             right_inv := fun _ => Subsingleton.elim _ _
             map_add' := fun _ _ => Subsingleton.elim _ _ },
      fun b y => (he b y).trans (hom_qbo_eval Pl _ _).symm⟩

/-- **(13.6) for U = T\SL₂, from two premises**: the comparison with the Brauer group and τ(T) = 1.
Under the first, Br(U)/Br(F) is trivial. -/
theorem hom_qbo_brauer {Br : Type*} [AddCommGroup Br] {ev : Br → HomOhcAdelicQuadric Pl → ℂ}
    (hB : HomQboComparison Pl ev) {τ : HomQboOrbits F → ℝ}
    (hτ : τ (homQboIndex (homOhcBase F).pt) = 1) :
    Subsingleton Br ∧ ∀ y, HasSum (homQboTerm Pl τ y) (∑ᶠ b, ev b y) := by
  haveI := hom_qbo_pic_trivial F
  obtain ⟨j, hj⟩ := hB
  haveI : Subsingleton Br := j.injective.subsingleton
  refine ⟨this, fun y => ?_⟩
  have h1 : ∑ᶠ b, ev b y = ∑ b, homEval (hom_qbo_places Pl.emb) (homQboBase F) (homQboPair Pl) b
      (homQboAdelic Pl y) := by
    rw [← finsum_eq_sum_of_fintype, ← finsum_comp_equiv j.toEquiv]
    exact finsum_congr fun b => hj b y
  rw [h1]
  exact hom_qbo_fourier Pl hτ y

end Identity

/-! ### Number fields -/

section NumberField

open NumberField IsDedekindDomain

variable (F : Type*) [Field F] [NumberField F]

/-- The completions of a number field have characteristic zero. -/
theorem hom_qbo_completion_char (v) : CharZero (HomOhcCompletion F v) :=
  charZero_of_injective_ringHom (homOhcEmb F v).injective

attribute [local instance] hom_qbo_completion_char

/-- **The orbits of SL₂ on U = T\SL₂ over a number field F.**

1. U(F) is one orbit of SL₂(F), and U(F_v) is one orbit of SL₂(F_v) at every place v.
2. At every finite place w, U(𝒪_w) is one orbit of SL₂(𝒪_w).
3. U(𝔸) is the orbit z₀·SL₂(𝔸). -/
theorem hom_qbo_number_field_orbits :
    (∀ x y : HomOhcQuadric F, ∃ g : SpecialLinearGroup (Fin 2) F, x <• g = y) ∧
    (∀ v, ∀ x y : HomOhcQuadric (HomOhcCompletion F v),
      ∃ g : SpecialLinearGroup (Fin 2) (HomOhcCompletion F v), x <• g = y) ∧
    (∀ (w : HeightOneSpectrum (𝓞 F)) (x y : HomOhcQuadric (HomOhcCompletion F (.inr w))),
      HomOhcIntegral (homOhcAbs F (.inr w)) x.1 → HomOhcIntegral (homOhcAbs F (.inr w)) y.1 →
        ∃ g : SpecialLinearGroup (Fin 2) (HomOhcCompletion F (.inr w)),
          HomOhcIntegral (homOhcAbs F (.inr w)) g.1 ∧ x <• g = y) ∧
    ∀ y : HomOhcAdelicQuadric (homOhcNumberField F), ∃ g : homOhcAdelicGroup (homOhcNumberField F),
      homQohDiag (homOhcNumberField F) (homOhcBase F).pt <• g = y := by
  have h {k : Type _} [Field k] (x y : HomOhcQuadric k) :
      ∃ g : SpecialLinearGroup (Fin 2) k, x <• g = y := by
    obtain ⟨g, rfl⟩ := hom_qoh_transitive x
    obtain ⟨g', rfl⟩ := hom_qoh_transitive y
    exact ⟨g⁻¹ * g', by rw [smul_smul, ← op_mul, mul_inv_cancel_left]⟩
  exact ⟨h, fun v => h, fun w x y hx hy => hom_qbo_integral_transitive (homOhcNumberField F)
    (v := .inr w) (fun a b : w.adicCompletion F => IsUltrametricDist.norm_add_le_max a b) hx hy,
    hom_qbo_adelic_transitive _⟩

/-- **The orbit identity over a number field.** For τ(T) = 1 the weighted sum over U(F)/SL₂(F) of
the indicators of the adelic orbits is the sum over Pic(T) = 0 of the evaluations, and both
are one. τ is an arbitrary real weight on the orbits, not a Tamagawa measure. -/
theorem hom_qbo_number_field {τ : HomQboOrbits F → ℝ} (hτ : τ (homQboIndex (homOhcBase F).pt) = 1)
    (y : HomOhcAdelicQuadric (homOhcNumberField F)) :
    HasSum (homQboTerm (homOhcNumberField F) τ y)
      (∑ b, homEval (hom_qbo_places (homOhcNumberField F).emb) (homQboBase F)
        (homQboPair (homOhcNumberField F)) b (homQboAdelic (homOhcNumberField F) y)) ∧
    ∑ b, homEval (hom_qbo_places (homOhcNumberField F).emb) (homQboBase F)
      (homQboPair (homOhcNumberField F)) b (homQboAdelic (homOhcNumberField F) y) = 1 :=
  ⟨hom_qbo_fourier _ hτ y, hom_qbo_eval_sum _ _⟩

end NumberField

/-! ### A nonsplit torus with two real orbits -/

section Nonsplit

/-- The matrix J = (0, 1; −1, 0). -/
def homQboJ (k : Type*) [Field k] : Matrix (Fin 2) (Fin 2) k := !![0, 1; -1, 0]

/-- **A contrast.** SL₂ acts by g⁻¹Mg on the matrices of trace zero and determinant one. The
stabilizer of J is the torus SO₂, which is not split over ℝ. The points J and −J are in one orbit
over ℂ and in different orbits over ℝ. So the one-orbit statement can fail for a
torus that is not split. -/
theorem hom_qbo_nonsplit :
    (∀ g : SpecialLinearGroup (Fin 2) ℝ, (g⁻¹).1 * homQboJ ℝ * g.1 = homQboJ ℝ ↔ g.1 * g.1ᵀ = 1) ∧
    (∃ g : SpecialLinearGroup (Fin 2) ℂ, (g⁻¹).1 * homQboJ ℂ * g.1 = -homQboJ ℂ) ∧
    ¬ ∃ g : SpecialLinearGroup (Fin 2) ℝ, (g⁻¹).1 * homQboJ ℝ * g.1 = -homQboJ ℝ := by
  have hm {k : Type} [Field k] (g : SpecialLinearGroup (Fin 2) k) :
      (g⁻¹).1 * homQboJ k * g.1 = !![g.1 1 1 * g.1 1 0 + g.1 0 1 * g.1 0 0,
        g.1 1 1 * g.1 1 1 + g.1 0 1 * g.1 0 1;
        -(g.1 1 0 * g.1 1 0 + g.1 0 0 * g.1 0 0), -(g.1 1 0 * g.1 1 1 + g.1 0 0 * g.1 0 1)] := by
    rw [SpecialLinearGroup.SL2_inv_expl]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [homQboJ, mul_apply, Fin.sum_univ_two] <;> ring
  refine ⟨fun g => ?_, ⟨⟨!![Complex.I, 0; 0, -Complex.I], by simp [det_fin_two_of]⟩, ?_⟩, ?_⟩
  · have hd : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := (det_fin_two _).symm.trans g.2
    rw [hm]
    constructor
    · intro h
      have h1 : g.1 1 1 * g.1 1 0 + g.1 0 1 * g.1 0 0 = 0 := congrFun (congrFun h 0) 0
      have h2 : g.1 1 1 * g.1 1 1 + g.1 0 1 * g.1 0 1 = 1 := congrFun (congrFun h 0) 1
      have h3 : g.1 0 0 = g.1 1 1 := by
        linear_combination g.1 1 1 * hd + g.1 0 1 * h1 - g.1 0 0 * h2
      have h4 : g.1 1 0 = -g.1 0 1 := by
        linear_combination -g.1 0 1 * hd + g.1 1 1 * h1 - g.1 1 0 * h2
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, h3, h4] <;>
        first | ring1 | linear_combination h2
    · intro h
      have h1 : g.1 0 0 * g.1 0 0 + g.1 0 1 * g.1 0 1 = 1 := by
        simpa [mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 0) 0
      have h2 : g.1 0 0 * g.1 1 0 + g.1 0 1 * g.1 1 1 = 0 := by
        simpa [mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 0) 1
      have h3 : g.1 1 1 = g.1 0 0 := by
        linear_combination g.1 0 0 * hd + g.1 0 1 * h2 - g.1 1 1 * h1
      have h4 : g.1 1 0 = -g.1 0 1 := by
        linear_combination -g.1 0 1 * hd + g.1 0 0 * h2 - g.1 1 0 * h1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [homQboJ, h3, h4] <;>
        first | ring1 | linear_combination h1 | linear_combination -h1
  · rw [hm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [homQboJ]
  · rintro ⟨g, hg⟩
    rw [hm] at hg
    have h1 : g.1 1 1 * g.1 1 1 + g.1 0 1 * g.1 0 1 = -1 := by
      simpa [homQboJ] using congrFun (congrFun hg 0) 1
    nlinarith [mul_self_nonneg (g.1 1 1), mul_self_nonneg (g.1 0 1)]

end Nonsplit

end Manin
