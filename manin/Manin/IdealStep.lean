import Manin.IdealInterval
import Manin.IdealApprox

/-! Lemma 3.3, Step 1. Constant interval tests inside one common
window and closure of their asymptotic under addition. -/

namespace Manin

open MeasureTheory Set Filter Topology

variable {P : Type*} [DecidableEq P] {N : P → ℝ} {W : ℝ → Finset P}
    {χ : P → ℂ} {ρ : ℂ} {a b : ℝ}

noncomputable def idealWindow (W : ℝ → Finset P) (a b t : ℝ) :=
  W (Real.exp (t+b)) \ W (Real.exp (t+a))

noncomputable def idealTest (W : ℝ → Finset P) (N : P → ℝ) (χ : P → ℂ)
    (a b : ℝ) (ψ : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑ i ∈ idealWindow W a b t, χ i / (N i : ℂ) * ψ (Real.log (N i) - t)

theorem mem_idealWindow (hN : ∀ i, 1 ≤ N i) (hW : ∀ X i, i ∈ W X ↔ N i ≤ X)
    (a b t : ℝ) (i : P) : i ∈ idealWindow W a b t ↔ Real.log (N i) - t ∈ Ioc a b := by
  have hp := zero_lt_one.trans_le (hN i)
  rw [idealWindow, Finset.mem_sdiff, hW, hW, not_le, mem_Ioc, lt_sub_iff_add_lt,
    sub_le_iff_le_add, Real.log_le_iff_le_exp hp, Real.lt_log_iff_exp_lt hp,
    add_comm a t, add_comm b t, and_comm]

theorem idealTest_indicator (hN : ∀ i, 1 ≤ N i) (hW : ∀ X i, i ∈ W X ↔ N i ≤ X)
    (χ : P → ℂ) {u v : ℝ} (hu : a ≤ u) (hv : v ≤ b) (z : ℂ) (t : ℝ) :
    idealTest W N χ a b ((Ioc u v).indicator (fun _ => z)) t =
      (∑ i ∈ idealWindow W u v t, χ i / (N i : ℂ)) * z := by
  have hf : (idealWindow W a b t).filter (fun i => Real.log (N i) - t ∈ Ioc u v) =
      idealWindow W u v t := by
    ext i
    rw [Finset.mem_filter, mem_idealWindow hN hW, mem_idealWindow hN hW]
    exact and_iff_right_of_imp fun h => ⟨hu.trans_lt h.1,h.2.trans hv⟩
  rw [idealTest, ← hf, Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : Real.log (N i) - t ∈ Ioc u v <;> simp [h]

theorem tendsto_ideal_step (hN : ∀ i, 1 ≤ N i) (hW : ∀ X i, i ∈ W X ↔ N i ≤ X)
    (hχ : Tendsto (fun X : ℝ => (∑ i ∈ W X, χ i) / (X : ℂ)) atTop (𝓝 ρ))
    (hab : a ≤ b) {ψ : ℝ → ℂ} (hc : Continuous ψ) (hs : ∀ x, x ∉ Ioc a b → ψ x = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ f : ℝ → ℂ, (Integrable f ∧ Tendsto (idealTest W N χ a b f) atTop
        (𝓝 (ρ * ∫ x, f x))) ∧ (∀ x, x ∉ Ioc a b → f x = 0) ∧ ∀ x, ‖ψ x - f x‖ ≤ ε := by
  apply exists_ideal_step hab hc hs _ _ _ he
  · intro u v hu huv hv z
    refine ⟨(integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)).integrable_indicator measurableSet_Ioc, ?_⟩
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc_of_le huv,
      Complex.real_smul, ← mul_assoc]
    exact ((tendsto_ideal_interval hN hW hχ huv).mul_const z).congr'
      (Eventually.of_forall fun t => (idealTest_indicator hN hW χ hu hv z t).symm)
  · rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    refine ⟨hf.add hg, ?_⟩
    simp only [Pi.add_apply, integral_add hf hg, mul_add]
    exact (hf'.add hg').congr' (Eventually.of_forall fun t => by
      simp only [idealTest, Pi.add_apply, mul_add, Finset.sum_add_distrib])

end Manin
