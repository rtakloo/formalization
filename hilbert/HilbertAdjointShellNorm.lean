import HilbertAdjointGoodNorm
import HilbertTTShellMass

/-! §29, v1 lines 6730–6749 and §24 lines 5438–5440. The input is the
spherical Whittaker formula on valuation layers, in conductor-zero coordinates. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Multiplicative
open scoped ComplexConjugate Classical

theorem adjoint_satake_real (α β : ℂ) (ha : ‖α‖ = 1) (hm : α*β = 1) (n : ℕ) :
    conj (satakeSum α β n) = satakeSum α β n := by
  have h : β = conj α := by
    apply mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [ha]; norm_num : ‖α‖ ≠ 0))
    rw [hm,Complex.mul_conj,Complex.normSq_eq_norm_sq,ha]
    simp
  have ht : conj (α+β) = α+β := by simp [h,add_comm]
  induction n using Nat.twoStepInduction with
  | zero => simp [satakeSum]
  | one => simpa [satake_step α β 0, show satakeSum α β 0 = 1 by simp [satakeSum]] using ht
  | more n i j => rw [satake_recurrence α β hm,map_sub,map_mul,ht,i,j]

theorem adjoint_shell_norm {K : Type*} [Field K] (v : Valuation K ℤₘ₀)
    [v.IsDiscrete] [MeasurableSpace Kˣ] [MeasurableMul Kˣ]
    (μ : Measure Kˣ) [μ.IsMulLeftInvariant] (hm : MeasurableSet (ttLayer v 0))
    (hμ : μ (ttLayer v 0) = 1) (q : ℝ) (hq : 1 < q) (α β : ℂ)
    (ha : ‖α‖ = 1) (hab : α*β = 1) (W : Kˣ → ℂ)
    (hneg : ∀ i : ℤ, i < 0 → ∀ y ∈ ttLayer v i, W y = 0)
    (hpos : ∀ n : ℕ, ∀ y ∈ ttLayer v n, W y = satakeValue q α β n) :
    let r := (q:ℂ)⁻¹
    Integrable (fun y => ‖W y‖^2) μ ∧
      (↑(∫ y, ‖W y‖^2 ∂μ) : ℂ) =
        (1+r) / ((1-α^2*r) * (1-r) * (1-β^2*r)) := by
  intro r
  have hq' : 0 < q := zero_lt_one.trans hq
  have hr : ‖r‖ < 1 := by
    rw [show r = (q:ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,Real.norm_of_nonneg hq'.le]
    exact inv_lt_one_of_one_lt₀ hq
  let a := fun n : ℕ => ‖satakeValue q α β n‖^2
  have he (n : ℕ) : satakeSum α β n ^ 2 * r ^ n = (a n : ℂ) := by
    have e : (↑(‖satakeSum α β n‖^2) : ℂ) = satakeSum α β n ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,
        adjoint_satake_real α β ha hab,sq]
    unfold a satakeValue
    rw [norm_mul,mul_pow,Complex.ofReal_mul,e,norm_pow,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),← pow_mul,mul_comm n 2,pow_mul,
      inv_pow (Real.sqrt q) 2,Real.sq_sqrt hq'.le,Complex.ofReal_pow,Complex.ofReal_inv,mul_comm]
  have hs := (adjoint_good_series α β r ha hab hr).congr_fun (fun n => (he n).symm)
  have hu := Complex.summable_ofReal.mp hs.summable
  let S := fun n : ℕ => ttLayer v n
  have m (n : ℕ) : MeasurableSet (S n) := (tt_layer_mass v μ hm hμ n).1
  have d : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro y hi hj
    exact hij (Int.ofNat_inj.mp ((ttVal_eq i j).mp (Eq.trans (Eq.symm hi) hj)))
  let f := fun y => ‖W y‖^2
  have c (n : ℕ) : Set.EqOn f (fun _ => a n) (S n) := by
    intro y hy
    simp only [f,a,hpos n y hy]
  have hi (n : ℕ) : IntegrableOn f (S n) μ := by
    rw [integrableOn_congr_fun (c n) (m n),integrableOn_const]
    simp [S,(tt_layer_mass v μ hm hμ n).2]
  have hI (n : ℕ) : (∫ y in S n, f y ∂μ) = a n := by
    rw [setIntegral_congr_fun (m n) (c n),setIntegral_const,measureReal_def]
    simp [S,(tt_layer_mass v μ hm hμ n).2]
  have hnorm (y) : ‖f y‖ = f y := Real.norm_of_nonneg (sq_nonneg _)
  have hU := integrableOn_iUnion_of_summable_integral_norm hi (by simp_rw [hnorm,hI]; exact hu)
  have hF : (⋃ n, S n).indicator f = f := by
    funext y
    by_cases hy : y ∈ ⋃ n, S n
    · exact Set.indicator_of_mem hy _
    rw [Set.indicator_of_not_mem hy]
    obtain ⟨i,hi'⟩ := tt_layer_cover v y
    have hn : i < 0 := by
      by_contra! h
      exact hy (Set.mem_iUnion.mpr ⟨i.toNat,by unfold S; rw [Int.toNat_of_nonneg h]; exact hi'⟩)
    simp [f,hneg i hn y hi']
  have hM := MeasurableSet.iUnion m
  have hT := (hasSum_integral_iUnion m d hU).tsum_eq
  simp_rw [hI] at hT
  rw [← integral_indicator hM,hF] at hT
  have hInt := hU.integrable_indicator hM
  rw [hF] at hInt
  refine ⟨hInt,?_⟩
  exact (congrArg Complex.ofReal hT.symm).trans ((Complex.ofReal_tsum a).trans hs.tsum_eq)

end QuadraticTwists.Hilbert.Hecke
