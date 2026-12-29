import HilbertHarmonicDeterminantCharacter
import HilbertHarmonicRationalIndex
import HilbertHarmonicTwistEuler

/-! §23, lines 5287–5305. The unramified conductor comparison on all
levels and simultaneous transport of the newvector and its translates.
The dimensions and shifts are the relative Schmidt data in MixedFamily. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
attribute [local instance] localMeas localBorel localProper hHaar
section
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d) (A : MixedFamily w L)
    (a b : L.D.Ω) (ψ : fieldAt w →*₀ ℂ) (hu : ∀ x, ‖x‖ = 1 → ψ x = 1)
    (U : L.D.X a ≃ₗᵢ[ℂ] L.D.X b)
    (tw : ∀ m z, L.D.ρ b (L.H.e (projAt w m)) (U z) =
      ψ m.val.det • U (L.D.ρ a (L.H.e (projAt w m)) z))
set_option quotPrecheck false
local notation "Fix" => fun i r => invariantSpace L.D (A.family.levels r) i
local notation "W" => fun i => oldVector (A.family.table i).table
local notation "R" => fun i m => L.D.ρ i (L.H.e (projAt w m))

include hu tw in
theorem harmonic_unramified_levels (r : ℕ) :
    ∃ E : (Fix a r) ≃ₗᵢ[ℂ] (Fix b r), ∀ z, (E z).val = U z := by
  have he (g : L.D.G) (hg : g ∈ A.family.levels r) (z) :
      L.D.ρ b g (U z) = U (L.D.ρ a g z) := by
    obtain ⟨m,hm,rfl⟩ := (A.family.member r g).mp hg
    change R b m (U z) = U (R a m z)
    rw [tw,hu _ hm.1,one_smul]
  let E : (Fix a r) ≃ₗᵢ[ℂ] (Fix b r) := {
    toFun := fun z => ⟨U z,fun g hg => (he g hg z).trans (congrArg U (z.prop g hg))⟩
    invFun := fun z => ⟨U.symm z,fun g hg => by
      apply U.injective
      rw [← he g hg,U.apply_symm_apply]
      exact z.prop g hg⟩
    left_inv := fun z => Subtype.ext (U.symm_apply_apply z)
    right_inv := fun z => Subtype.ext (U.apply_symm_apply z)
    map_add' := fun x y => Subtype.ext (map_add U x.val y.val)
    map_smul' := fun c x => Subtype.ext (map_smul U c x.val)
    norm_map' := fun z => U.norm_map z }
  exact ⟨E,fun _ => rfl⟩

include hu tw in
theorem harmonic_unramified_minimal :
    (A.label b).1 = (A.label a).1 ∧
    ∃ c : ℂ, c ≠ 0 ∧ U (W a 0) = c • W b 0 := by
  have hd (r : ℕ) : r+1-(A.label a).1 = r+1-(A.label b).1 := by
    obtain ⟨E,_⟩ := harmonic_unramified_levels w L A a b ψ hu U tw r
    rw [← A.family.dim r a, ← A.family.dim r b]
    exact E.toLinearEquiv.finrank_eq
  have hc : (A.label b).1 = (A.label a).1 := by
    have h := hd (A.label a).1
    omega
  obtain ⟨hn,hf,_⟩ := harmonic_new_line w L A a _ rfl
  obtain ⟨E,he⟩ := harmonic_unramified_levels w L A a b ψ hu U tw (A.label a).1
  have hm : U (W a 0) ∈ Fix b (A.label a).1 := by
    have h := (E ⟨_,hf⟩).prop
    rw [he] at h
    exact h
  obtain ⟨c,hc'⟩ := (harmonic_new_line w L A b _ hc).2.2 _ hm
  refine ⟨hc,c,?_,hc'.symm⟩
  rintro rfl
  rw [zero_smul] at hc'
  exact hn (U.injective (hc'.symm.trans (map_zero U).symm))

theorem harmonic_family_flip (i : L.D.Ω) :
    R i (frickeRep w A.family.a A.family.ne (A.label i).1) (W i 0) =
      (labelSign (A.label i).2:ℂ) • W i 0 := by
  let B := A.family.fricke i
  have he : frickeRep w A.family.a A.family.ne (A.label i).1 =
      frickeRep w B.a B.ne (A.label i).1 := by
    apply Subtype.ext
    simp only [frickeRep,show B.a = _ from A.family.common i]
  rw [he]
  exact B.eigen

theorem harmonic_family_shift (i : L.D.Ω) (j : ℕ) :
    R i (shiftRep w A.family.a A.family.ne j) (W i 0) = W i j := by
  let B := A.family.fricke i
  have he : shiftRep w A.family.a A.family.ne j = shiftRep w B.a B.ne j := by
    apply Subtype.ext
    simp only [shiftRep,show B.a = _ from A.family.common i]
  rw [he]
  exact (B.shifts j).symm

include hu tw in
theorem harmonic_unramified_translates :
    (A.label b).1 = (A.label a).1 ∧
    (labelSign (A.label b).2:ℂ) =
      ψ A.family.a ^ (A.label a).1 * (labelSign (A.label a).2:ℂ) ∧
    ∃ c : ℂ, c ≠ 0 ∧ W a 0 = c • U.symm (W b 0) ∧
      ∀ j : ℕ, (ψ A.family.a ^ j) • U (W a j) = c • W b j := by
  obtain ⟨hc,c,hn,he⟩ := harmonic_unramified_minimal w L A a b ψ hu U tw
  refine ⟨hc,?_,c,hn,U.injective ?_,?_⟩
  · have nz := (harmonic_new_line w L A a _ rfl).1
    have hne : U (W a 0) ≠ 0 := fun h => nz (U.injective (h.trans (map_zero U).symm))
    apply smul_left_injective ℂ hne
    have h := harmonic_family_flip w L A b
    rw [hc] at h
    have ht := tw (frickeRep w A.family.a A.family.ne (A.label a).1) (W a 0)
    have hd : ψ (frickeRep w A.family.a A.family.ne (A.label a).1).val.det =
        ψ A.family.a ^ (A.label a).1 := by simp [frickeRep,Matrix.det_fin_two]
    rw [hd,harmonic_family_flip w L A a,map_smul,← mul_smul] at ht
    dsimp only
    rw [← ht,he,map_smul,h,smul_comm]
  · rw [map_smul,U.apply_symm_apply,he]
  intro j
  have ht := tw (shiftRep w A.family.a A.family.ne j) (W a 0)
  have hd : ψ (shiftRep w A.family.a A.family.ne j).val.det = ψ A.family.a ^ j := by
    simp [shiftRep,diagAt,Matrix.det_fin_two]
  rw [hd,harmonic_family_shift w L A a j,he,map_smul,harmonic_family_shift w L A b j] at ht
  exact ht.symm

theorem harmonic_unramified_projective
    (χ : (fieldAt w)ˣ →* ℂ) (sq : ∀ x, χ x ^ 2 = 1)
    (unit : ∀ x : (fieldAt w)ˣ, ‖x.val‖ = 1 → χ x = 1)
    (hv : ∀ g z, L.D.ρ b (originalEquiv w L g) (U z) =
      harmonicLocalDet χ sq g • U (L.D.ρ a (originalEquiv w L g) z)) :
    (A.label b).1 = (A.label a).1 ∧
    (labelSign (A.label b).2:ℂ) =
      χ (Units.mk0 A.family.a A.family.ne) ^ (A.label a).1 * (labelSign (A.label a).2:ℂ) := by
  have h (x : fieldAt w) (hx : ‖x‖ = 1) : harmonicExtend χ x = 1 := by
    let u := Units.mk0 x (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))
    exact (harmonic_extend_eval χ u).trans (unit u hx)
  have ht (m : InvertibleAt w) (z : L.D.X a) :
      R b m (U z) = harmonicExtend χ m.val.det • U (R a m z) := by
    have he : originalEquiv w L (pglAtHomeo w (projAt w m)) = L.H.e (projAt w m) := by
      change L.H.e ((pglAtHomeo w).symm (pglAtHomeo w _)) = _
      rw [Homeomorph.symm_apply_apply]
    have e := hv (pglAtHomeo w (projAt w m)) z
    rw [he] at e
    exact e.trans (by rw [show harmonicExtend χ m.val.det =
      harmonicLocalDet χ sq (pglAtHomeo w (projAt w m)) from
        harmonic_extend_eval χ (harmonicUnitDet (detUnit m))])
  obtain ⟨hc,hs,_⟩ := harmonic_unramified_translates w L A a b _ h U ht
  exact ⟨hc,by rw [hs,← harmonic_extend_eval]; rfl⟩

end

theorem harmonic_unramified_kronecker (D : ℤ) (hD : rationalFundamental D)
    (w : FinitePlace ℚ) (hw : ¬ (harmonicRatNorm w : ℤ) ∣ D)
    {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d) (A : MixedFamily w L)
    (a b : L.D.Ω) (U : L.D.X a ≃ₗᵢ[ℂ] L.D.X b)
    (tw : ∀ m z, L.D.ρ b (L.H.e (projAt w m)) (U z) =
      harmonicRatUnram w (harmonic_rat_unit D hD w hw).unit m.val.det •
        U (L.D.ρ a (L.H.e (projAt w m)) z)) :
    let e : ℂ := rationalKronecker D (harmonicRatNorm w)
    let W := fun i => oldVector (A.family.table i).table
    (A.label b).1 = (A.label a).1 ∧
    (labelSign (A.label b).2:ℂ) = e ^ (A.label a).1 * (labelSign (A.label a).2:ℂ) ∧
    ∃ c : ℂ, c ≠ 0 ∧ W a 0 = c • U.symm (W b 0) ∧
      ∀ j : ℕ, (e ^ j) • U (W a j) = c • W b j := by
  obtain ⟨_,hu,hv⟩ := harmonic_rat_unram w (harmonic_rat_unit D hD w hw).unit
  have he := hv A.family.a (by
    rw [← A.family.common a]
    exact (A.family.fricke a).norm)
  rw [IsUnit.unit_spec] at he
  simpa only [he] using harmonic_unramified_translates w L A a b _ hu U tw

end QuadraticTwists.Hilbert.Hecke
