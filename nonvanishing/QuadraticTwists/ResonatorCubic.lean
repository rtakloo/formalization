import Mathlib.NumberTheory.LSeries.DirichletContinuation
import QuadraticTwists.BothMeasures
import QuadraticTwists.LargeValues

/-! # Arithmetic bounds for Theorems 20.4 and 20.5 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Large
open Real Filter Topology Finset Sieve TraceError

/-- Petrow–Young (1.8), with their subsequent arbitrary modulus extension,
specialized to [K,K+1). The injection identifies the level-one summands.
Nonnegative auxiliary values at all levels m|q use Lapid–Rallis. -/
def Cubic : Prop :=
  ∀ t : ℝ, 0 < t → ∃ C k₀ : ℝ, 0 < C ∧
    ∀ J : Instance, k₀ ≤ K J → (J.D.q:ℝ) ≤ K J → sign J.F J.D = 1 →
      ∃ (m : ℕ) (v : Fin m → ℝ) (ι : Fin J.F.d ↪ Fin m),
        (∀ i, v (ι i) = central J i) ∧ (∀ i, 0 ≤ v i) ∧
        ∑ i, v i ^ 3 ≤ C * (K J * J.D.q)^(1+t)

/-- Lau–Tsang (1.5) and positivity of the Petersson weights. -/
def Weight : Prop :=
  ∃ C k₀ : ℝ, 0 < C ∧ ∀ J : Instance, k₀ ≤ K J → ∀ i,
    0 < weight J.F i ∧ weight J.F i ≤ C * log (K J) / K J

/-- Classical ineffective Siegel lower bound in the modulus formulation. -/
def Siegel : Prop :=
  ∀ t : ℝ, 0 < t → ∃ d : ℝ, 0 < d ∧ ∀ (n : ℕ) [NeZero n],
    ∀ χ : DirichletCharacter ℂ n, χ ≠ 1 → χ ^ 2 = 1 →
      d / (n:ℝ)^t ≤ (DirichletCharacter.LFunction χ 1).re

theorem weight_uniform (hw : Weight) {t : ℝ} (ht : 0 < t) :
    ∃ k₀ : ℝ, ∀ J : Instance, k₀ ≤ K J → ∀ i,
      0 < weight J.F i ∧ weight J.F i ≤ (K J)^t / K J := by
  obtain ⟨C,N,_,h⟩ := hw
  have hz := (isLittleO_log_rpow_atTop ht).tendsto_div_nhds_zero.const_mul C
  rw [mul_zero] at hz
  obtain ⟨L,hL⟩ := eventually_atTop.1 (hz.eventually (ge_mem_nhds zero_lt_one))
  refine ⟨max N L, fun J hJ i => ?_⟩
  obtain ⟨hp,hu⟩ := h J ((le_max_left _ _).trans hJ) i
  have hk : 0 < K J := zero_lt_one.trans (weight_gt J)
  have hl := hL (K J) ((le_max_right _ _).trans hJ)
  change C * (log (K J) / (K J)^t) ≤ 1 at hl
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul] at hl
  exact ⟨hp,hu.trans (div_le_div_of_nonneg_right hl hk.le)⟩

theorem cubic_uniform (hc : Cubic) (hw : Weight) {t : ℝ} (ht : 0 < t) :
    ∃ k₀ : ℝ, ∀ J : Instance, k₀ ≤ K J → (J.D.q:ℝ) ≤ K J → sign J.F J.D = 1 →
      (∀ i, 0 ≤ central J i) ∧
      mean J.F (fun i => central J i ^ 3) ≤ J.D.q * (K J)^t := by
  obtain ⟨C,N,hC,h⟩ := hc (t/6) (by positivity)
  obtain ⟨L,hL⟩ := weight_uniform hw (show 0 < t/3 by positivity)
  obtain ⟨M,hM⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop (show 0 < t/3 by positivity)).eventually (eventually_ge_atTop C))
  refine ⟨max (max N L) M, fun J hk hq hs => ?_⟩
  obtain ⟨hn,hM'⟩ := max_le_iff.mp hk
  obtain ⟨hN,hL'⟩ := max_le_iff.mp hn
  obtain ⟨m,v,ι,he,hv,hu⟩ := h J hN hq hs
  have hp (i) : 0 ≤ central J i := (hv (ι i)).trans_eq (he i)
  refine ⟨hp,?_⟩
  have hs' : ∑ i, (central J i)^3 ≤ C * (K J * J.D.q)^(1+t/6) := by
    apply le_trans _ hu
    simp_rw [← he]
    rw [← Finset.sum_map (f := fun i => (v i)^3) _ ι]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => pow_nonneg (hv i) _)
  let k := K J
  let q := (J.D.q:ℝ)
  have hkp : 0 < k := zero_lt_one.trans (weight_gt J)
  have hqp : 0 < q := Nat.cast_pos.mpr J.D.positive
  calc
    _ ≤ k^(t/3) / k * ∑ i, central J i ^ 3 := by
      rw [Finset.mul_sum]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hL J hL' i).2 (pow_nonneg (hp i) _)
    _ ≤ k^(t/3) / k * (C * (k*q)^(1+t/6)) :=
      mul_le_mul_of_nonneg_left hs' (by positivity)
    _ ≤ k^(t/3) / k * (k^(t/3) * (k*q * (k*k)^(t/6))) := by
      rw [Real.rpow_add (mul_pos hkp hqp),Real.rpow_one]
      have hm : C ≤ k^(t/3) := hM k hM'
      have hq' : k*q ≤ k*k := mul_le_mul_of_nonneg_left hq hkp.le
      gcongr
    _ = q*k^t := by
      rw [Real.mul_rpow hkp.le hkp.le]
      have hpow : k^(t/3) * k^(t/3) * (k^(t/6)*k^(t/6)) = k^t := by
        rw [← Real.rpow_add hkp, ← Real.rpow_add hkp, ← Real.rpow_add hkp]
        ring_nf
      rw [← hpow]
      field_simp
      ring

/-- Normalize by the actual Petersson mass only inside Hölder. -/
theorem count {F : Population} (hw : ∀ i, 0 < weight F i)
    {x y : Fin F.d → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    {u v b W : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 ≤ b)
    (hW : ∀ i, weight F i ≤ W)
    (h : b ≤ mean F (fun i => x i*y i) - u*mean F y - v*mean F x) :
    b^3 ≤ mean F (fun i => x i^3) * mean F (fun i => y i^3) *
      (((Law.hits x y u v).card:ℝ) * W) := by
  let m := Transfer.total F 1
  let μ := Transfer.tilted F 1 hw
  have hm : 0 < m := by
    unfold m Transfer.total
    simp_rw [Transfer.raw_one]
    exact sum_pos (fun i _ => hw i) ⟨⟨0,F.positive⟩,mem_univ _⟩
  have he (i) : m * μ.w i = weight F i := (Transfer.scaled F 1 hw i).trans (Transfer.raw_one F i)
  have hμ (g : Fin F.d → ℝ) : μ.avg g = mean F g / m := by
    rw [eq_div_iff hm.ne',mul_comm,Law.avg,mul_sum]
    exact sum_congr rfl fun i _ => by rw [← mul_assoc,he]
  have hup (i) : μ.w i ≤ W/m := by rw [le_div_iff₀ hm,mul_comm,he]; exact hW i
  have hs : b/m ≤ μ.avg (fun i => x i*y i) - u*μ.avg y - v*μ.avg x := by
    rw [hμ,hμ,hμ,← mul_div_assoc,← mul_div_assoc,← sub_div,← sub_div]
    exact div_le_div_of_nonneg_right h hm.le
  have hl := μ.count_large hx hy hu hv (div_nonneg hb hm.le) hup hs
  rw [hμ,hμ] at hl
  field_simp at hl
  rw [show m*m*m = m^3 by ring,div_le_div_iff_of_pos_right (by positivity)] at hl
  exact hl

end QuadraticTwists.Arithmetic.Large
