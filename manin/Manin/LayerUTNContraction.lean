import Manin.LayerUnitriangularGeneral

/-!
# The higher-layer estimate for upper unitriangular matrices

We apply the family theorem to actual matrix groups, then give a version
where the detecting direction, central character and coset test are all
explicit. The lower central series starts at 0, so p corresponds to
manuscript k = p + 2. No adelic realization of the representation is used.
-/

namespace Manin
noncomputable section
open Matrix Filter IsDedekindDomain TensorProduct LieModule MeasureTheory
open scoped NumberField

variable {n p : ℕ} {K F : Type*} [Field K] [Field F] {i j l : Fin n}

/-! ## First-order logarithms over a field and after scalar extension -/

section Log
variable [CharZero K]

theorem layerUTN_log_onto : Function.Surjective (layerUTNLog (n := n) (K := K)) :=
  fun a => ⟨layerUTNExp a, layerUTN_log_exp a⟩

theorem layerUTN_log_defect (g h : LayerUTN n K) :
    layerUTNLog (g*h) - (layerUTNLog g + layerUTNLog h) ∈
      LieModule.lowerCentralSeries K (layerUTNLie n K) (layerUTNLie n K) 1 := by
  have h0 : layerUTNLog h ∈
      LieModule.lowerCentralSeries K (layerUTNLie n K) (layerUTNLie n K) 0 := by
    rw [LieModule.lowerCentralSeries_zero]
    exact LieSubmodule.mem_top _
  have hb := bracket_mem_next (layerUTNLog g) h0
  have hd := antitone_lowerCentralSeries K (layerUTNLie n K) (layerUTNLie n K)
    (show 1 ≤ 0+2 by decide) (layerUTN_bch 0 g h hb)
  have he := (LieModule.lowerCentralSeries K (layerUTNLie n K) (layerUTNLie n K) 1).add_mem
    hd ((LieModule.lowerCentralSeries K (layerUTNLie n K) (layerUTNLie n K) 1).smul_mem (2:K)⁻¹ hb)
  rwa [← sub_sub, sub_add_cancel] at he

/-- On the leading superdiagonal of a group level, the logarithm
agrees with the original matrix. -/
theorem layerUTN_log_leading (g : LayerUTN n K)
    (hg : g ∈ _root_.lowerCentralSeries (LayerUTN n K) p) (hil : i.val+(p+1) = l.val) :
    (layerUTNLog g).val i l = layerUM g i l := by
  have hm := (layerUTN_log_series g p).mpr hg
  rw [layerUTN_lie_series] at hm
  have hd := layerBand_exp_diff (x := (layerUTNLog g).val) (layerUTNLog g).property
    (layerBand n K 1).zero_mem (by rwa [sub_zero] : (layerUTNLog g).val-0 ∈ layerBand n K (p+1))
  rw [IsNilpotent.exp_zero, sub_zero, ← layerUTN_exp_val, layerUTN_exp_log] at hd
  have he := hd i l (by omega)
  rw [Matrix.sub_apply,Matrix.sub_apply,Matrix.one_apply_ne (show i ≠ l by omega),sub_zero,
    sub_eq_zero] at he
  exact he.symm

end Log

section Extension
variable (K) [Algebra K F] [CharZero F]

theorem layerUTN_local_onto :
    Function.Surjective (layerUTNLocalLog (n := n) (F := F) K) :=
  (layerUTN_tensor_bijective (n := n) (K := K) (F := F)).2.comp layerUTN_log_onto

theorem layerUTN_local_defect (g h : LayerUTN n F) :
    layerUTNLocalLog K (g*h) - (layerUTNLocalLog K g + layerUTNLocalLog K h) ∈
      LieModule.lowerCentralSeries F (F ⊗[K] ↥(layerUTNLie n K)) (F ⊗[K] ↥(layerUTNLie n K)) 1 := by
  have he := (layerUTN_transfer_series (K := K) _ _).mpr (layerUTN_log_defect g h)
  change layerUTNTensor K F _ ∈ _ at he
  rwa [map_sub, map_add] at he

theorem layerUTN_local_entry (g : LayerUTN n F) (i j : Fin n) :
    layerBaseChange F (layerUTNEntry n K i j) (layerUTNLocalLog K g) =
      (layerUTNLog g).val i j :=
  congrArg (fun x : LayerMat n F => x i j) (layerUTN_coeff_tensor (K := K) (layerUTNLog g))

end Extension

/-! ## A coordinate on the layer and an explicit detecting bracket -/

theorem layerUTN_direction (K : Type*) [Field K] (hjl : j.val+(p+1) = l.val) :
    layerUTNE K j l ∈ LieModule.lowerCentralSeries K (layerUTNLie n K) (layerUTNLie n K) p := by
  rw [layerUTN_lie_series]
  change (layerUTNE K j l).val ∈ layerBand n K (p+1)
  rw [layerUTNE_val, if_pos (by omega)]
  exact layerBand_std j l 1 hjl.le

theorem layerUTN_entry_zero (K : Type*) [Field K] (hil : i.val+(p+2) = l.val) :
    ∀ z ∈ LieModule.lowerCentralSeries K (layerUTNLie n K) (layerUTNLie n K) (p+2),
      layerUTNEntry n K i l z = 0 := by
  rw [layerUTN_lie_series]
  intro z hz
  exact hz i l (by omega)

theorem layerUTN_entry_detects (K : Type*) [Field K] (hil : i.val+(p+2) = l.val) :
    ∃ z ∈ LieModule.lowerCentralSeries K (layerUTNLie n K) (layerUTNLie n K) (p+1),
      layerUTNEntry n K i l z ≠ 0 := by
  refine ⟨layerUTNE K i l,layerUTN_direction (p := p+1) K hil,?_⟩
  change (layerUTNE K i l).val i l ≠ 0
  rw [layerUTNE_val, if_pos (by omega), StdBasisMatrix.apply_same]
  exact one_ne_zero

theorem layerUTN_entry_range (n p : ℕ) (K : Type*) [Field K] :
    (∃ ℓ : layerUTNLie n K →ₗ[K] K,
      (∃ z ∈ LieModule.lowerCentralSeries K (layerUTNLie n K) (layerUTNLie n K) (p+1), ℓ z ≠ 0) ∧
      (∀ z ∈ LieModule.lowerCentralSeries K (layerUTNLie n K) (layerUTNLie n K) (p+2), ℓ z = 0)) ↔
    p+2 < n := by
  constructor
  · rintro ⟨ℓ,⟨z,hz,hne⟩,_⟩
    by_contra! h
    rw [(layerUTN_lie_depth (p+1)).mpr h, LieSubmodule.mem_bot] at hz
    exact hne (hz ▸ map_zero ℓ)
  · intro h
    let i : Fin n := ⟨0, by omega⟩
    let l : Fin n := ⟨p+2,h⟩
    have hil : i.val+(p+2) = l.val := Nat.zero_add _
    exact ⟨layerUTNEntry n K i l, layerUTN_entry_detects K hil, layerUTN_entry_zero K hil⟩

theorem layerUTN_entry_bracket (a : layerUTNLie n K) (hij : i.val+1 = j.val) (hjl : j.val < l.val) :
    layerUTNEntry n K i l ⁅a,layerUTNE K j l⁆ = a.val i j := by
  change (⁅a,layerUTNE K j l⁆ : layerUTNLie n K).val i l = _
  rw [layerUTN_bracket,layerUTNE_val,if_pos (by omega)]
  simp [Matrix.sub_apply, Matrix.mul_apply, stdBasisMatrix, show j ≠ i by omega]

theorem layerUTN_entry_witness [CharZero K] (hij : i.val+1 = j.val) (hjl : j.val < l.val) :
    layerUTNEntry n K i l ⁅layerUTNLog (layerUTNExp (layerUTNE K i j)), layerUTNE K j l⁆ = 1 := by
  rw [layerUTN_log_exp,layerUTN_entry_bracket _ hij hjl,
    layerUTNE_val,if_pos hij.le,StdBasisMatrix.apply_same]


/-! ## The family theorem for every rational functional on the indicated quotient -/

section Abstract
variable [CharZero K] {V : Type*} {F : V → Type*} [∀ v, Field (F v)] [∀ v, Algebra K (F v)]
    [∀ v, CharZero (F v)] [∀ v, MeasurableSpace (LayerUTN n (F v))]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (R : ∀ v, LayerUTN n (F v) →* (E ≃ₗᵢ[ℂ] E)) (θ : ∀ v, F v → ℂ)
    (O : ∀ v, AddSubgroup (F v)) (U Z : ∀ v, Set (LayerUTN n (F v)))

/-- The cofinite layer hypothesis, specialized in `layerUTN_cofinite`. -/
def LayerUTNGood (p : ℕ) : Prop :=
    ∀ ξ ∈ LieModule.lowerCentralSeries K (layerUTNLie n K) (layerUTNLie n K) p,
      ∀ᶠ v in cofinite, LocalLayer (K := K) (L := ↥(layerUTNLie n K))
        (N := fun v => LayerUTN n (F v)) θ p (fun _ => layerUTNLocalLog K) O U Z ξ v

/-- Uniformity in the vector and probability measure at each good place. -/
def LayerUTNEstimate (p : ℕ) (ℓ : layerUTNLie n K →ₗ[K] K) : Prop :=
    ∃ ξ ∈ LieModule.lowerCentralSeries K (layerUTNLie n K) (layerUTNLie n K) p,
      (∃ g : LayerUTN n K, ℓ ⁅layerUTNLog g,ξ⁆ ≠ 0) ∧
      (∀ g h : LayerUTN n K, ℓ ⁅layerUTNLog (g*h),ξ⁆ = ℓ ⁅layerUTNLog g,ξ⁆ + ℓ ⁅layerUTNLog h,ξ⁆) ∧
      ∀ᶠ v : V in cofinite,
        let f := fun g : LayerUTN n (F v) => layerBaseChange (F v) ℓ
          ⁅layerUTNLocalLog K g, (1 : F v) ⊗ₜ[K] ξ⁆
        (∃ g, f g ≠ 0) ∧ (∀ g h, f (g*h) = f g + f h) ∧
        ∀ Φ : E, (∀ g ∈ U v, R v g Φ = Φ) →
          (∀ z ∈ Z v, R v z Φ = θ v (layerBaseChange (F v) ℓ (layerUTNLocalLog K z)) • Φ) →
          ∀ μ : Measure (LayerUTN n (F v)), IsProbabilityMeasure μ →
          Integrable (fun g => R v g Φ) μ →
          ‖∫ g, R v g Φ ∂μ‖ ^ 2 ≤ ‖Φ‖ ^ 2 * (⨆ u, μ.real {g | f g - u ∈ O v})

theorem layerUTN_apply {ℓ : layerUTNLie n K →ₗ[K] K}
    (hℓ : ∃ z ∈ LieModule.lowerCentralSeries K (layerUTNLie n K) (layerUTNLie n K) (p+1), ℓ z ≠ 0)
    (hz : ∀ z ∈ LieModule.lowerCentralSeries K (layerUTNLie n K) (layerUTNLie n K) (p+2), ℓ z = 0)
    (hgood : LayerUTNGood (K := K) θ O U Z p) :
    LayerUTNEstimate R θ O U Z p ℓ := by
  exact cofinite_higher_contraction (K := K) (L := ↥(layerUTNLie n K)) (G := LayerUTN n K)
    (F := F) (N := fun v => LayerUTN n (F v)) (lv := fun _ => layerUTNLocalLog K)
    (log := layerUTNLog) (U := U) (Z := Z) (O := O) (n := p) (ℓ := ℓ)
    R θ layerUTN_log_defect layerUTN_log_onto hℓ hz
    (fun v => layerUTN_local_defect K) (fun v => layerUTN_local_onto K) hgood

end Abstract

section Family
attribute [-instance] NumberField.instNormedFieldValuedAdicCompletion
attribute [local instance] layerUTNChar

variable [NumberField K] [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (LayerUTN n (v.adicCompletion K))]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (R : ∀ v : HeightOneSpectrum (𝓞 K), LayerUTN n (v.adicCompletion K) →* (E ≃ₗᵢ[ℂ] E))

set_option maxHeartbeats 300000 in
/-- All logarithm, Lie, integral subgroup and conductor hypotheses are discharged.
The rational functional can be any extension of a nonzero functional on the quotient. -/
theorem layerUTN_cofinite {ℓ : layerUTNLie n K →ₗ[K] K}
    (hℓ : ∃ z ∈ LieModule.lowerCentralSeries K (layerUTNLie n K) (layerUTNLie n K) (p+1), ℓ z ≠ 0)
    (hz : ∀ z ∈ LieModule.lowerCentralSeries K (layerUTNLie n K) (layerUTNLie n K) (p+2), ℓ z = 0) :
    LayerUTNEstimate (K := K) (n := n) (V := HeightOneSpectrum (𝓞 K))
      (F := fun v => v.adicCompletion K)
      R (fun v => layerTraceCharacter v)
      (fun v => (v.adicCompletionIntegers K).toSubring.toAddSubgroup)
      (fun v => (layerUTNSubgroup n v : Set _))
      (fun v => (_root_.lowerCentralSeries (LayerUTN n (v.adicCompletion K)) (p+1) : Set _))
      p ℓ := by
  apply layerUTN_apply _ _ _ _ _ hℓ hz
  intro a ha
  exact layerUTN_standard ha

/-- In particular the family theorem applies with no functional hypotheses. -/
theorem layerUTN_cofinite_entry (hil : i.val+(p+2) = l.val) :
    let ℓ := layerUTNEntry n K i l
    ∃ ξ ∈ LieModule.lowerCentralSeries K (layerUTNLie n K) (layerUTNLie n K) p,
      (∃ g : LayerUTN n K, ℓ ⁅layerUTNLog g,ξ⁆ ≠ 0) ∧
      (∀ g h : LayerUTN n K, ℓ ⁅layerUTNLog (g*h),ξ⁆ = ℓ ⁅layerUTNLog g,ξ⁆ + ℓ ⁅layerUTNLog h,ξ⁆) ∧
      ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
        let f := fun g => layerBaseChange (v.adicCompletion K) ℓ
          ⁅layerUTNAt n v g, (1 : v.adicCompletion K) ⊗ₜ[K] ξ⁆
        (∃ g, f g ≠ 0) ∧ (∀ g h, f (g*h) = f g + f h) ∧
        ∀ Φ : E, (∀ g ∈ (layerUTNSubgroup n v : Set _), R v g Φ = Φ) →
          (∀ z ∈ (_root_.lowerCentralSeries (LayerUTN n (v.adicCompletion K)) (p+1) : Set _),
            R v z Φ = layerTraceCharacter v (layerUM z i l) • Φ) →
          ∀ μ : Measure (LayerUTN n (v.adicCompletion K)), IsProbabilityMeasure μ →
          Integrable (fun g => R v g Φ) μ →
          ‖∫ g, R v g Φ ∂μ‖ ^ 2 ≤ ‖Φ‖ ^ 2 *
            (⨆ u, μ.real {g | f g - u ∈ (v.adicCompletionIntegers K).toSubring.toAddSubgroup}) := by
  have hs :=
    layerUTN_cofinite R (layerUTN_entry_detects K hil) (layerUTN_entry_zero K hil)
  unfold LayerUTNEstimate at hs
  obtain ⟨ξ,hξ,hne,hadd,hgood⟩ := hs
  refine ⟨ξ,hξ,hne,hadd,?_⟩
  filter_upwards [hgood] with v hv
  refine ⟨hv.1,hv.2.1,fun Φ hfix hphase => hv.2.2 Φ hfix ?_⟩
  intro z hz
  rw [layerUTN_local_entry,layerUTN_log_leading z hz hil]
  exact hphase z hz

end Family

/-! ## The same detecting direction over every extension -/

section Explicit
variable (K) [Algebra K F] [CharZero F]

omit [CharZero F] in
theorem layerUTN_coeff_elementary (hjl : j.val < l.val) (t : F) :
    layerUTNCoeff K F (t ⊗ₜ[K] layerUTNE K j l) = stdBasisMatrix j l t := by
  ext a b
  rw [layerUTN_coeff_tmul, layerUTNE_val, if_pos (show j.val + 1 ≤ l.val from hjl)]
  by_cases h : j = a ∧ l = b
  · rcases h with ⟨rfl,rfl⟩
    simp
  · rw [StdBasisMatrix.apply_of_ne _ _ _ _ _ h, map_zero, mul_zero,
      StdBasisMatrix.apply_of_ne _ _ _ _ _ h]

theorem layerUTN_entry_line (hjl : j.val < l.val) (t : F) :
    layerUM (layerUTNLine (layerUTNE K j l) t) = 1 + stdBasisMatrix j l t := by
  rw [layerUTNLine,layerUTN_exp_val]
  change IsNilpotent.exp (layerUTNCoeff K F (t ⊗ₜ[K] layerUTNE K j l)) = _
  rw [layerUTN_coeff_elementary K hjl]
  have hsq : (stdBasisMatrix j l t) ^ 2 = 0 := by
    rw [pow_two, StdBasisMatrix.mul_of_ne _ _ _ _ (by omega)]
  simp [IsNilpotent.exp_eq_sum hsq,Finset.sum_range_succ]

theorem layerUTN_entry_line_mem (hjl : j.val < l.val) (O : Subring F) {t : F} (ht : t ∈ O) :
    layerUTNLine (layerUTNE K j l) t ∈ layerUTNO n O := by
  intro a b
  rw [layerUTN_entry_line K hjl, Matrix.add_apply, Matrix.one_apply]
  apply O.add_mem
  · split
    · exact O.one_mem
    · exact O.zero_mem
  · by_cases h : j = a ∧ l = b
    · rcases h with ⟨rfl,rfl⟩
      rwa [StdBasisMatrix.apply_same]
    · rw [StdBasisMatrix.apply_of_ne _ _ _ _ _ h]
      exact O.zero_mem

theorem layerUTN_entry_function (hij : i.val+1 = j.val) (hjl : j.val < l.val) (g : LayerUTN n F) :
    layerBaseChange F (layerUTNEntry n K i l)
      ⁅layerUTNLocalLog K g, (1 : F) ⊗ₜ[K] layerUTNE K j l⁆ = layerUM g i j := by
  change layerUTNCoeff K F ⁅layerUTNLocalLog K g, (1 : F) ⊗ₜ[K] layerUTNE K j l⁆ i l = _
  rw [layerUTN_coeff_lie,layerUTN_coeff_elementary K hjl]
  change (⁅layerUTNCoeff K F (layerUTNTensor K F (layerUTNLog g)), stdBasisMatrix j l 1⁆ :
    LayerMat n F) i l = _
  rw [layerUTN_coeff_tensor,LieRing.of_associative_ring_bracket]
  have h0 : g ∈ _root_.lowerCentralSeries (LayerUTN n F) 0 := by
    rw [_root_.lowerCentralSeries_zero]; exact Subgroup.mem_top _
  simpa [Matrix.sub_apply, Matrix.mul_apply, stdBasisMatrix, show j ≠ i by omega]
    using layerUTN_log_leading g h0 hij

theorem layerUTN_entry_add (hij : i.val+1 = j.val) (g h : LayerUTN n F) :
    layerUM (g*h) i j = layerUM g i j + layerUM h i j := by
  have h₀ (x : LayerUTN n F) : x ∈ _root_.lowerCentralSeries (LayerUTN n F) 0 := by
    rw [_root_.lowerCentralSeries_zero]; exact Subgroup.mem_top _
  have hd := layerUTN_log_defect g h
  rw [layerUTN_lie_series] at hd
  have he : (layerUTNLog (g*h)).val i j - ((layerUTNLog g).val i j + (layerUTNLog h).val i j) = 0 :=
    hd i j (by omega)
  rw [← layerUTN_log_leading _ (h₀ _) hij, ← layerUTN_log_leading _ (h₀ _) hij,
    ← layerUTN_log_leading _ (h₀ _) hij]
  exact sub_eq_zero.mp he

theorem layerUTN_entry_nonzero (F : Type*) [Field F] (hij : i.val+1 = j.val) :
    ∃ g : LayerUTN n F, layerUM g i j ≠ 0 := by
  refine ⟨layerUM_mk (stdBasisMatrix i j 1) (layerBand_std i j 1 hij.le),?_⟩
  rw [layerUM_mk_eq,Matrix.add_apply, Matrix.one_apply_ne (show i ≠ j by omega),
    StdBasisMatrix.apply_same, zero_add]
  exact one_ne_zero

end Explicit

/-! ## A common set of good places for the matrix-coordinate characters -/

section ExplicitPlace
attribute [-instance] NumberField.instNormedFieldValuedAdicCompletion
attribute [local instance] layerUTNChar
variable [NumberField K]

set_option maxHeartbeats 500000 in
theorem layerUTN_entry_layer (v : HeightOneSpectrum (𝓞 K))
    (hv : ¬ differentIdeal ℤ (𝓞 K) ≤ v.asIdeal) (hjl : j.val+(p+1) = l.val) :
    LocalLayer (K := K) (L := ↥(layerUTNLie n K))
      (N := fun w => LayerUTN n (w.adicCompletion K)) (fun w => layerTraceCharacter w)
      p (layerUTNAt n) (fun w => (w.adicCompletionIntegers K).toSubring.toAddSubgroup)
      (fun w => (layerUTNSubgroup n w : Set _))
      (fun w => (_root_.lowerCentralSeries (LayerUTN n (w.adicCompletion K)) (p+1) : Set _))
      (layerUTNE K j l) v := by
  have e : (fun w : HeightOneSpectrum (𝓞 K) =>
      (_root_.lowerCentralSeries (LayerUTN n (w.adicCompletion K)) (p+1) : Set _)) =
      (fun w => {z | layerUTNAt n w z ∈ LieModule.lowerCentralSeries (w.adicCompletion K)
        (w.adicCompletion K ⊗[K] ↥(layerUTNLie n K))
        (w.adicCompletion K ⊗[K] ↥(layerUTNLie n K)) (p+1)}) := by
    funext w
    ext g
    exact ((layerUTN_transfer_series (K := K) (layerUTNLog g) (p+1)).trans
      (layerUTN_log_series g (p+1))).symm
  rw [e]
  obtain ⟨a,ha,hb⟩ := layerUTN_hb n p v
  exact localLayer_of_bch (K := K) (L := ↥(layerUTNLie n K))
    (F := fun w : HeightOneSpectrum (𝓞 K) => w.adicCompletion K)
    (N := fun w => LayerUTN n (w.adicCompletion K)) (lv := layerUTNAt n)
    (O := fun w => (w.adicCompletionIntegers K).toSubring.toAddSubgroup)
    (U := fun w => (layerUTNSubgroup n w : Set _))
    (θ := fun w => layerTraceCharacter w) (h := layerUTNLine (layerUTNE K j l))
    (v := v) (layerUTN_direction K hjl) ha hb (layerUTN_hi v)
    ((layer_separation_iff v).mpr hv) (layerUTN_hh _ v)
    (fun _ ht => layerUTN_entry_line_mem K (by omega : j.val < l.val)
      (v.adicCompletionIntegers K).toSubring ht)

end ExplicitPlace

section Every
attribute [-instance] NumberField.instNormedFieldValuedAdicCompletion
attribute [local instance] layerUTNChar
variable [NumberField K]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

set_option maxHeartbeats 500000 in
/-- The (i,l) character gives the (i,i+1) coset test. At a prime away from
the different the representation and measurable structure are arbitrary. -/
theorem layerUTN_entry_contraction (v : HeightOneSpectrum (𝓞 K))
    (hv : ¬ differentIdeal ℤ (𝓞 K) ≤ v.asIdeal) (hij : i.val+1 = j.val) (hjl : j.val+(p+1) = l.val)
    [MeasurableSpace (LayerUTN n (v.adicCompletion K))]
    (R : LayerUTN n (v.adicCompletion K) →* (E ≃ₗᵢ[ℂ] E)) (Φ : E)
    (hfix : ∀ g ∈ layerUTNSubgroup n v, R g Φ = Φ)
    (hphase : ∀ z ∈ _root_.lowerCentralSeries (LayerUTN n (v.adicCompletion K)) (p+1),
      R z Φ = layerTraceCharacter v (layerUM z i l) • Φ)
    (μ : Measure (LayerUTN n (v.adicCompletion K))) [IsProbabilityMeasure μ]
    (hi : Integrable (fun g => R g Φ) μ) :
    ‖∫ g, R g Φ ∂μ‖ ^ 2 ≤ ‖Φ‖ ^ 2 *
      (⨆ u, μ.real {g | layerUM g i j - u ∈ v.adicCompletionIntegers K}) := by
  have hil : i.val+(p+2) = l.val := by omega
  have hf (g : LayerUTN n (v.adicCompletion K)) :
      layerBaseChange (v.adicCompletion K) (layerUTNEntry n K i l)
        ⁅layerUTNAt n v g, (1 : v.adicCompletion K) ⊗ₜ[K] layerUTNE K j l⁆ = layerUM g i j :=
    layerUTN_entry_function K hij (by omega) g
  obtain ⟨hconj,hcond,h,hU,hcomm⟩ := layerUTN_entry_layer v hv hjl
  have hph (z : LayerUTN n (v.adicCompletion K))
      (hz : z ∈ _root_.lowerCentralSeries (LayerUTN n (v.adicCompletion K)) (p+1)) :
      R z Φ = layerTraceCharacter v
        (layerBaseChange (v.adicCompletion K) (layerUTNEntry n K i l) (layerUTNAt n v z)) • Φ := by
    rw [layerUTNAt,layerUTN_local_entry,layerUTN_log_leading z hz hil]
    exact hphase z hz
  have he := higher_local_contraction (n := p) (log := layerUTNAt n v)
    (ℓ := layerBaseChange (v.adicCompletion K) (layerUTNEntry n K i l))
    (ξ := (1 : v.adicCompletion K) ⊗ₜ[K] layerUTNE K j l)
    (O := (v.adicCompletionIntegers K).toSubring.toAddSubgroup)
    (Z := (_root_.lowerCentralSeries (LayerUTN n (v.adicCompletion K)) (p+1) : Set _))
    (θ := layerTraceCharacter v) (h := h) (Φ := Φ) R
    (layerBaseChange_zero (v.adicCompletion K) (layerUTN_entry_zero K hil))
    (fun a b => by rw [hf,hf,hf,layerUTN_entry_add hij])
    hconj hcomm hcond (fun t ht => hfix _ (hU t ht)) hph hi
  simp only [hf] at he
  exact he

end Every

section All
attribute [-instance] NumberField.instNormedFieldValuedAdicCompletion
attribute [local instance] layerUTNChar
universe u

/-- A single finite set for every size, level, Hilbert space and representation.
Take the (0,p+2) phase and the (0,1) coset test at every admissible level. -/
theorem layerUTN_all_sizes (K : Type*) [Field K] [NumberField K] :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      ∀ (n p : ℕ) (hp : p+2 < n),
      let i : Fin n := ⟨0, by omega⟩
      let j : Fin n := ⟨1, by omega⟩
      let l : Fin n := ⟨p+2,hp⟩
      ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        [MeasurableSpace (LayerUTN n (v.adicCompletion K))]
        (R : LayerUTN n (v.adicCompletion K) →* (E ≃ₗᵢ[ℂ] E)) (Φ : E),
        (∀ g ∈ layerUTNSubgroup n v, R g Φ = Φ) →
        (∀ z ∈ _root_.lowerCentralSeries (LayerUTN n (v.adicCompletion K)) (p+1),
          R z Φ = layerTraceCharacter v (layerUM z i l) • Φ) →
        ∀ (μ : Measure (LayerUTN n (v.adicCompletion K))) [IsProbabilityMeasure μ],
        Integrable (fun g => R g Φ) μ →
        ‖∫ g, R g Φ ∂μ‖ ^ 2 ≤ ‖Φ‖ ^ 2 *
          (⨆ u, μ.real {g | layerUM g i j - u ∈ v.adicCompletionIntegers K}) := by
  filter_upwards [layer_trace_conductor (K := K)] with v hv n p hp
  intro i j l E _ _ _ _ R Φ hfix hphase μ _ hi
  exact layerUTN_entry_contraction v ((layer_separation_iff v).mp hv)
    (by rfl : i.val+1 = j.val) (by dsimp [j,l]; omega : j.val+(p+1) = l.val)
    R Φ hfix hphase μ hi

end All

end
end Manin
