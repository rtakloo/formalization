import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Lemma 3.3, Step 3. Tensor products of one-dimensional translated
ideal sums, including the empty product. -/

namespace Manin

open MeasureTheory Filter Set Topology

variable {I : Type*} [Fintype I] {α : I → Type*} {L : ∀ j, α j → ℝ}
    {w : ∀ j, α j → ℂ} {ψ : I → ℝ → ℂ}

/-- Finite sublevel sets make every factor a finite sum for a fixed translate. -/
theorem hasSum_tensor_ideal (hf : ∀ j b, {i | L j i ≤ b}.Finite)
    (hk : ∀ j, HasCompactSupport (ψ j)) (w : ∀ j, α j → ℂ) (t : I → ℝ) :
    HasSum (fun x : ∀ j, α j => (∏ j, w j (x j)) * ∏ j, ψ j (L j (x j) - t j))
      (∏ j, ∑' i, w j i * ψ j (L j i - t j)) := by
  classical
  have hwindow (j : I) : ∃ S : Finset (α j), ∀ i ∉ S, ψ j (L j i - t j) = 0 := by
    obtain ⟨r, hr⟩ := (show IsCompact (tsupport (ψ j)) from hk j).bddAbove
    refine ⟨(hf j (r + t j)).toFinset, fun i hi => ?_⟩
    by_contra hn
    apply hi
    rw [Set.Finite.mem_toFinset]
    exact sub_le_iff_le_add.mp (hr (subset_closure hn))
  choose S hS using hwindow
  have hsingle (j : I) : (∑' i, w j i * ψ j (L j i - t j)) =
      ∑ i ∈ S j, w j i * ψ j (L j i - t j) :=
    tsum_eq_sum fun i hi => by rw [hS j i hi, mul_zero]
  simp_rw [hsingle]
  rw [Finset.prod_univ_sum S (fun j i => w j i * ψ j (L j i - t j))]
  simp only [Finset.prod_mul_distrib]
  apply hasSum_sum_of_ne_finset_zero
  intro x hx
  obtain ⟨j, hj⟩ := not_forall.mp (mt Fintype.mem_piFinset.mpr hx)
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (hS j _ hj))

theorem tensor_ideal_sum_eq_prod (hf : ∀ j b, {i | L j i ≤ b}.Finite)
    (hk : ∀ j, HasCompactSupport (ψ j)) (w : ∀ j, α j → ℂ) (t : I → ℝ) :
    (∑' x : ∀ j, α j, (∏ j, w j (x j)) * ∏ j, ψ j (L j (x j) - t j)) =
      ∏ j, ∑' i, w j i * ψ j (L j i - t j) :=
  (hasSum_tensor_ideal hf hk w t).tsum_eq

/-- The product order tends to infinity in each coordinate. -/
theorem tendsto_tensor_ideal_sum (hf : ∀ j b, {i | L j i ≤ b}.Finite)
    (hk : ∀ j, HasCompactSupport (ψ j)) {a : I → ℂ}
    (ha : ∀ j, Tendsto (fun t : ℝ => ∑' i, w j i * ψ j (L j i - t)) atTop (𝓝 (a j))) :
    Tendsto (fun t : I → ℝ =>
      ∑' x : ∀ j, α j, (∏ j, w j (x j)) * ∏ j, ψ j (L j (x j) - t j))
      atTop (𝓝 (∏ j, a j)) := by
  simp_rw [tensor_ideal_sum_eq_prod hf hk w]
  refine tendsto_finset_prod _ fun j _ => ?_
  have hj : Tendsto (fun t : I → ℝ => t j) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (fun _ : I => b)] with t ht
    exact ht j
  exact (ha j).comp hj

theorem integral_tensor_test (ψ : I → ℝ → ℂ) :
    (∫ t : I → ℝ, ∏ j, ψ j (t j)) = ∏ j, ∫ s, ψ j s :=
  integral_fintype_prod_eq_prod I (E := fun _ => ℝ) ψ

/-- When each one-dimensional limit is a scalar times the test integral,
the tensor limit has the product scalar and the product volume measure. -/
theorem tendsto_tensor_ideal_integral (hf : ∀ j b, {i | L j i ≤ b}.Finite)
    (hk : ∀ j, HasCompactSupport (ψ j)) {ρ : I → ℂ}
    (ha : ∀ j, Tendsto (fun t : ℝ => ∑' i, w j i * ψ j (L j i - t))
      atTop (𝓝 (ρ j * ∫ s, ψ j s))) :
    Tendsto (fun t : I → ℝ =>
      ∑' x : ∀ j, α j, (∏ j, w j (x j)) * ∏ j, ψ j (L j (x j) - t j))
      atTop (𝓝 ((∏ j, ρ j) * ∫ t : I → ℝ, ∏ j, ψ j (t j))) := by
  rw [integral_tensor_test, ← Finset.prod_mul_distrib]
  exact tendsto_tensor_ideal_sum hf hk ha

/-- Linearity extends the limit to a finite linear combination of
elementary tensors. Each tensor has finite support in the ideal indices
for fixed t, so the sum exchange does not require a global mass bound. -/
theorem tendsto_tensor_linear_combination {B : Type*} [Fintype B]
    (hf : ∀ j b, {i | L j i ≤ b}.Finite) {ρ : I → ℂ}
    (ha : ∀ j (ψ : ℝ → ℂ), Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun t : ℝ => ∑' i, w j i * ψ (L j i - t)) atTop (𝓝 (ρ j * ∫ s, ψ s)))
    (c : B → ℂ) (q : B → I → ℝ → ℂ) (hq : ∀ b j, Continuous (q b j))
    (hk : ∀ b j, HasCompactSupport (q b j)) :
    let G := fun x : I → ℝ => ∑ b, c b * ∏ j, q b j (x j)
    Tendsto (fun t : I → ℝ =>
      ∑' x : ∀ j, α j, (∏ j, w j (x j)) * G ((fun j => L j (x j)) - t))
      atTop (𝓝 ((∏ j, ρ j) * ∫ t, G t)) := by
  intro G
  let Q (b : B) (t : I → ℝ) := ∏ j, q b j (t j)
  let T (b : B) (t : I → ℝ) (x : ∀ j, α j) :=
    (∏ j, w j (x j)) * Q b ((fun j => L j (x j)) - t)
  have hi (b : B) : Integrable (Q b) :=
    Integrable.fintype_prod (f := q b) fun j =>
      (hq b j).integrable_of_hasCompactSupport (hk b j)
  have htarget : (∏ j, ρ j) * (∫ t, G t) =
      ∑ b, c b * ((∏ j, ρ j) * ∫ t, Q b t) := by
    change (∏ j, ρ j) * (∫ t, ∑ b, c b * Q b t) = _
    rw [integral_finset_sum _ (fun b _ => (hi b).const_mul (c b)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_const_mul, mul_left_comm]
  rw [htarget]
  have hlim : Tendsto (fun t => ∑ b, c b * ∑' x, T b t x) atTop
      (𝓝 (∑ b, c b * ((∏ j, ρ j) * ∫ t, Q b t))) := by
    refine tendsto_finset_sum _ fun b _ => ?_
    exact (tendsto_tensor_ideal_integral hf (hk b)
      (fun j => ha j (q b j) (hq b j) (hk b j))).const_mul (c b)
  refine hlim.congr' (Eventually.of_forall fun t => ?_)
  have hsum (b : B) : Summable (T b t) := (hasSum_tensor_ideal hf (hk b) w t).summable
  have h := hasSum_sum (s := Finset.univ) fun b _ => (hsum b).hasSum.mul_left (c b)
  refine h.tsum_eq.symm.trans (tsum_congr fun x => ?_)
  change (∑ b, c b * T b t x) = (∏ j, w j (x j)) * ∑ b, c b * Q b ((fun j => L j (x j)) - t)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _

end Manin
