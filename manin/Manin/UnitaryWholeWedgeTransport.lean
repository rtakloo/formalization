import Manin.UnitaryWholeSpanProper
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Determinant

/-! Provisional A163. arXiv:2612.37749v1, §28, lines 6653–6667 and 6671–6678.
The exterior line recovers the generator span. The inverse insertion acts first,
followed by the inverse residual frame. Integral coordinates, house estimates
and the positive-pole comparison remain application inputs. -/

namespace Manin

open Module Submodule

variable {F M : Type*} [Field F] [AddCommGroup M] [Module F M] {t : ℕ}

/-- Extend the determinant on the span to an alternating form on the ambient space. -/
theorem unitary_whole_wedge_ne_zero {b : Fin t → M} (hb : LinearIndependent F b) :
    exteriorPower.ιMulti F t b ≠ 0 := by
  let S := span F (Set.range b)
  let e := Basis.span hb
  obtain ⟨p, hp⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  have hpb : p ∘ b = e := by
    funext i
    rw [Function.comp_apply, ← Basis.span_apply hb i]
    exact LinearMap.congr_fun hp (e i)
  let d := exteriorPower.alternatingMapLinearEquiv (e.det.compLinearMap p)
  intro h
  have hd := congrArg d h
  rw [map_zero, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] at hd
  change e.det (p ∘ b) = 0 at hd
  rw [hpb, Basis.det_self] at hd
  exact one_ne_zero hd

/-- The vectors annihilating a nonzero basis wedge by left exterior multiplication
are exactly the vectors of its span. -/
theorem unitary_whole_wedge_annihilator {b : Fin t → M} (hb : LinearIndependent F b)
    (x : M) :
    x ∈ span F (Set.range b) ↔ ExteriorAlgebra.ι F x * ExteriorAlgebra.ιMulti F t b = 0 := by
  have hcons (y : M) :
      ExteriorAlgebra.ιMulti F (t + 1) (Fin.cons y b) =
        ExteriorAlgebra.ι F y * ExteriorAlgebra.ιMulti F t b := by
    rw [ExteriorAlgebra.ιMulti_succ_apply, Fin.cons_zero]
    simp [Matrix.vecTail, Function.comp_def]
  constructor
  · let L := (LinearMap.mulRight F (ExteriorAlgebra.ιMulti F t b)).comp (ExteriorAlgebra.ι F)
    have hle : span F (Set.range b) ≤ LinearMap.ker L := by
      apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      apply LinearMap.mem_ker.mpr
      change ExteriorAlgebra.ι F (b i) * ExteriorAlgebra.ιMulti F t b = 0
      rw [← hcons]
      exact (ExteriorAlgebra.ιMulti F (t + 1)).map_eq_zero_of_eq _
        (i := 0) (j := i.succ) (by simp) (Fin.succ_ne_zero i).symm
    exact fun hx ↦ hle hx
  · intro hx
    apply Classical.byContradiction
    intro hout
    apply unitary_whole_wedge_ne_zero (hb.fin_cons hout)
    apply Subtype.ext
    exact (hcons x).trans hx

private theorem wedge_line_le {b c : Fin t → M} (hb : LinearIndependent F b)
    (h : span F (Set.range c) ≤ span F (Set.range b)) :
    (F ∙ exteriorPower.ιMulti F t c) ≤ (F ∙ exteriorPower.ιMulti F t b) := by
  let S := span F (Set.range b)
  let e := Basis.span hb
  let v : Fin t → S := fun i ↦ ⟨c i, h (subset_span (Set.mem_range_self i))⟩
  let f := (exteriorPower.ιMulti F t).compLinearMap S.subtype
  have he : f e = exteriorPower.ιMulti F t b :=
    congrArg (exteriorPower.ιMulti F t) (funext (Basis.span_apply hb))
  have hd : f = e.det.smulRight (f e) := by
    apply e.ext_alternating
    intro a ha
    let σ := Equiv.ofBijective a (Finite.injective_iff_bijective.mp ha)
    change f (e ∘ σ) = e.det (e ∘ σ) • f e
    rw [f.map_perm, e.det.map_perm, Basis.det_self, smul_assoc, one_smul]
  rw [span_singleton_le_iff_mem, mem_span_singleton]
  refine ⟨e.det v, ?_⟩
  rw [← he]
  exact (DFunLike.congr_fun hd v).symm

private theorem span_le_of_wedge_line_le {b c : Fin t → M} (hb : LinearIndependent F b)
    (hc : LinearIndependent F c)
    (h : (F ∙ exteriorPower.ιMulti F t b) ≤ (F ∙ exteriorPower.ιMulti F t c)) :
    span F (Set.range b) ≤ span F (Set.range c) := by
  obtain ⟨a, ha⟩ := mem_span_singleton.mp (h (mem_span_singleton_self _))
  have ha₀ : a ≠ 0 := by
    rintro rfl
    exact unitary_whole_wedge_ne_zero hb (by simpa using ha.symm)
  intro x hx
  rw [unitary_whole_wedge_annihilator hb] at hx
  rw [unitary_whole_wedge_annihilator hc]
  have he := congrArg (⋀[F]^t M).subtype ha
  change a • ExteriorAlgebra.ιMulti F t c = ExteriorAlgebra.ιMulti F t b at he
  rw [← he, mul_smul_comm] at hx
  exact (smul_eq_zero.mp hx).resolve_left ha₀

/-- The exterior line determines the span of any independent family. -/
theorem unitary_whole_wedge_line_eq_iff {b c : Fin t → M}
    (hb : LinearIndependent F b) (hc : LinearIndependent F c) :
    (F ∙ exteriorPower.ιMulti F t b) = (F ∙ exteriorPower.ιMulti F t c) ↔
      span F (Set.range b) = span F (Set.range c) := by
  constructor
  · exact fun h ↦ le_antisymm (span_le_of_wedge_line_le hb hc h.le)
      (span_le_of_wedge_line_le hc hb h.ge)
  · exact fun h ↦ le_antisymm (wedge_line_le hc h.le) (wedge_line_le hb h.ge)

variable {A : Type*} [Ring A] [Algebra F A]

/-- A unit preserves the exterior line exactly when its left multiplication
carries the underlying span onto itself. -/
theorem unitary_whole_wedge_stabilizer {b : Fin t → A} (hb : LinearIndependent F b)
    (u : Aˣ) :
    (F ∙ exteriorPower.ιMulti F t b).map (exteriorPower.map t (LinearMap.mulLeft F u.val)) =
      (F ∙ exteriorPower.ιMulti F t b) ↔
    (span F (Set.range b)).map (LinearMap.mulLeft F u.val) = span F (Set.range b) := by
  have hinj : Function.Injective (LinearMap.mulLeft F u.val) := by
    intro x y h
    change u.val * x = u.val * y at h
    simpa only [Units.inv_mul_cancel_left] using
      congrArg (fun z ↦ (u⁻¹).val * z) h
  rw [Submodule.map_span, Set.image_singleton, exteriorPower.map_apply_ιMulti,
    Submodule.map_span, ← Set.range_comp]
  exact unitary_whole_wedge_line_eq_iff (hb.map' _ (LinearMap.ker_eq_bot.mpr hinj)) hb

variable {V G : Type*} [AddCommGroup V] [Module F V] [Group G]

/-- The right adjoint action on the exterior power of the endomorphism space. -/
noncomputable def unitaryWholeWedgeRight (Ad : G →* (End F V)ˣ) (t : ℕ) (g : G) :=
  exteriorPower.map t (LinearMap.mulLeft F (Ad g⁻¹).val)

/-- The inverse in the right action reverses the order of the two left multiplications. -/
theorem unitary_whole_wedge_right_mul (Ad : G →* (End F V)ˣ) (g h : G) :
    unitaryWholeWedgeRight Ad t (g * h) =
      (unitaryWholeWedgeRight Ad t h).comp (unitaryWholeWedgeRight Ad t g) := by
  rw [unitaryWholeWedgeRight, mul_inv_rev, map_mul, Units.val_mul, LinearMap.mulLeft_mul,
    exteriorPower.map_comp]
  rfl

/-- With `Y = r * h`, the inverse frame acts by the inverse insertion followed by
the inverse residual frame. The ratio `h₀⁻¹ * h` acts before either representative. -/
theorem unitary_whole_wedge_residual (Ad : G →* (End F V)ˣ)
    (L : Submodule F (⋀[F]^t (End F V))) (r h₀ h : G)
    (hratio : L.map (unitaryWholeWedgeRight Ad t (h₀⁻¹ * h)⁻¹) = L) :
    L.map (unitaryWholeWedgeRight Ad t (r * h)⁻¹) =
      (L.map (unitaryWholeWedgeRight Ad t h₀⁻¹)).map (unitaryWholeWedgeRight Ad t r⁻¹) := by
  have he : (r * h)⁻¹ = (h₀⁻¹ * h)⁻¹ * h₀⁻¹ * r⁻¹ := by
    rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc h⁻¹, mul_inv_cancel, mul_one]
  rw [he, unitary_whole_wedge_right_mul, unitary_whole_wedge_right_mul,
    Submodule.map_comp, Submodule.map_comp, hratio]

variable {H R ι : Type*} [Group H] [Finite H] [CommRing R] [IsDomain R]
  [IsDiscreteValuationRing R] [Fintype ι] [DecidableEq ι]

/-- Choose a basis from the smaller generator set at the stable pair. Its line
has dimension one, is moved by some group element and is fixed by both actions
of each bounded ratio. The last conclusion holds for every common residual frame. -/
theorem unitary_whole_stable_wedge_transport [FiniteDimensional F V] [Nontrivial V]
    (Ad : G →* (End F V)ˣ) (Γ : Subgroup G) (W : Submodule F V)
    (π : Γ →* H) (ρ : H →* Matrix ι ι R) (φ : R →+* F) (coord : W →ₗ[F] (ι → F))
    (B : ℕ → Set (End F V)) (ratios : ℕ → Set Γ)
    (hclosure : UnitaryWholeClosureInputs Ad Γ W π ρ φ coord)
    (hgen : UnitaryWholeGeneratorInputs Ad Γ B ratios) :
    ∃ k < finrank F (End F V), ∃ b : Fin (finrank F (span F (B k))) → End F V,
      let n := finrank F (span F (B k))
      let w := exteriorPower.ιMulti F n b
      let L := F ∙ w
      (∀ i, b i ∈ B k) ∧ LinearIndependent F b ∧ span F (Set.range b) = span F (B k) ∧
        w ≠ 0 ∧ finrank F L = 1 ∧
        (∃ g : G, L.map (unitaryWholeWedgeRight Ad n g) ≠ L) ∧
        (∀ h ∈ ratios (k + 1), L.map (unitaryWholeWedgeRight Ad n h) = L ∧
          L.map (unitaryWholeWedgeRight Ad n (h : G)⁻¹) = L) ∧
        ∀ (r h₀ h : G) (a : Γ), a ∈ ratios (k + 1) → (a : G) = h₀⁻¹ * h →
          L.map (unitaryWholeWedgeRight Ad n (r * h)⁻¹) =
            (L.map (unitaryWholeWedgeRight Ad n h₀⁻¹)).map (unitaryWholeWedgeRight Ad n r⁻¹) := by
  obtain ⟨k, hk, _, _, _, _, ⟨g, _, hmove⟩, hrat⟩ :=
    unitary_whole_stable_proper_span Ad Γ W π ρ φ coord B ratios hclosure hgen
  obtain ⟨b, hb, hspan, hli⟩ := exists_fun_fin_finrank_span_eq F (B k)
  have hw := unitary_whole_wedge_ne_zero hli
  refine ⟨k, hk, b, hb, hli, hspan, hw, finrank_span_singleton hw, ⟨g, ?_⟩, ?_, ?_⟩
  · rw [unitaryWholeWedgeRight, ne_eq, unitary_whole_wedge_stabilizer hli, hspan]
    exact hmove
  · intro h hh
    obtain ⟨_, _, hpost, hpre⟩ := hrat h hh
    simp only [unitaryWholeWedgeRight, unitary_whole_wedge_stabilizer hli, hspan, inv_inv]
    exact ⟨hpre, hpost⟩
  · intro r h₀ h a ha he
    apply unitary_whole_wedge_residual
    rw [← he, unitaryWholeWedgeRight, inv_inv, unitary_whole_wedge_stabilizer hli, hspan]
    exact (hrat a ha).2.2.1

end Manin
