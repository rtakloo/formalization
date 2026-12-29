import HilbertMixedFiniteBound
import HilbertMixedArchProduct
import HilbertMixedLatticeSum

/-! §25. Summability of the product of absolute regular integrals. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Real Oscillation NumberField IsDedekindDomain MeasureTheory Finset
open scoped Classical nonZeroDivisors
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "P" => FinitePlace F
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
variable {S : Set (Ideal (𝓞 F))} {K : ℝ}
    (E : Finset (FinitePlace F))
    (ν : ∀ w : FinitePlace F, Measure (fieldAt w))
    (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (mass : ∀ w ∉ E, ν w (unitShell w) = 1)
    (hc : ∀ w ∉ E, BallConductor (F:=F) w (τ w) 0)

variable {d : FinitePlace F → ℕ} (L : ∀ w ∈ E, TracePlace w (τ w) (d w))

include mass hc in
theorem mixed_absolute_sum (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
    (inv : ∀ w ∉ E, ∀ a : fieldAt w, a ≠ 0 → MeasurePreserving (fun z => a*z) (ν w) (ν w))
    (hexc : ∀ w ∈ E, BallConductor (F:=F) w (τ w) (d w))
    (I : Ideal (𝓞 F)) (hl : 1 ≤ (Ideal.absNorm I:ℝ)) (hu : (Ideal.absNorm I:ℝ) ≤ K)
    (cop : ∀ w : P, w.maximalIdeal.asIdeal ∈ S → ¬ w.maximalIdeal.asIdeal ∣ I)
    (n : InfinitePlace F → ℕ) (hn : ∀ j, 3 ≤ n j) :
    Summable (fun t : Fˣ =>
      mixedFiniteMass E ν τ L (heckeExponents (S:=S) (K:=K) I) t * mixedArchMass n t) := by
  obtain ⟨M,hM,h⟩ := mixed_finite_bound E ν τ mass hc L bad inv hexc
  obtain ⟨C,hC,hf⟩ := h (1/2) (by norm_num)
  have hm : 0 < (Ideal.absNorm (M*I):ℝ) := by
    have hb : 0 < (Ideal.absNorm M:ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hM)
    rw [map_mul,Nat.cast_mul]
    exact mul_pos hb (zero_lt_one.trans_le hl)
  have ha (t : Fˣ) : 0 ≤ mixedArchMass n t :=
    prod_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _
  let A := C * (Ideal.absNorm I:ℝ)^((1:ℝ)/2+1/2)
  let D := (2:ℝ)^((1:ℝ)/2) * ∏ j, mixedRealCost (n j) * (2*π)
  have hA : 0 ≤ A := by unfold A; positivity
  have hD : 0 ≤ D := mul_nonneg (by positivity)
    (prod_nonneg fun j _ => mul_nonneg (mixed_cost_nonneg _) (by positivity))
  let v : InfinitePlace F := Classical.arbitrary _
  refine (mixed_lattice_sum v (fun _ => 1) (fun _ => zero_lt_one) (M*I) hm _
    (mul_nonneg hA hD) (by norm_num : (0:ℝ) ≤ 1/2) (le_refl (1:ℝ)) (by norm_num)
    (fun t => mul_nonneg (hf K I hl hu cop t).2.1 (ha t))
    (fun t ht => (hf K I hl hu cop t).1 (left_ne_zero_of_mul ht)) ?_).1
  intro t _
  refine (mul_le_mul_of_nonneg_right (hf K I hl hu cop t).2.2 (ha t)).trans ?_
  simp only [mixedCoords,one_mul,mul_assoc]
  simpa only [A,D,mul_assoc] using mul_le_mul_of_nonneg_left
    (mixed_arch_absolute_product n hn t (by norm_num : (0:ℝ) < 1/2)) hA

end QuadraticTwists.Hilbert.Hecke
