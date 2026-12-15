import QuadraticTwists.ResonatorCubic
import QuadraticTwists.ProductEstimate
import QuadraticTwists.CrossCharacter

/-! # Uniform mixed surplus for two large central values -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Large
open Real Filter Topology Finset Sieve TraceError

theorem lower (hs : Siegel) (ho : OrderedAtOne) {t : ℝ} (ht : 0 < t) :
    ∃ d : ℝ, 0 < d ∧ ∀ R : Pair, (R.D₁.q : ℝ) * R.D₂.q ≤ K (left R) →
      d / (K (left R))^t ≤ Lproduct R := by
  obtain ⟨d,hd,h⟩ := hs t ht
  refine ⟨d,hd,fun R hq => ?_⟩
  have hp : ∀ p ∈ (∅ : Finset ℕ), Nat.Prime p := by simp
  let A := analyticPair R ∅ hp
  have hn : A.ψ ≠ 1 := twist_nonprincipal (Joint.first R) (Joint.second R) ∅ hp R.distinct
  have hsq : A.ψ^2 = 1 := by
    change (Exceptions.pairChar R.D₁.χ R.D₂.χ)^2 = 1
    rw [Exceptions.pairChar,mul_pow,← map_pow,← map_pow,R.D₁.quadratic,R.D₂.quadratic,
      map_one,map_one,mul_one]
  have hb := h _ A.ψ hn hsq
  unfold A at hb
  rw [ordered_eq ho,Complex.ofReal_re] at hb
  have h₁ := R.D₁.positive
  have h₂ := R.D₂.positive
  apply le_trans _ hb
  change d / _ ≤ d / ((↑(R.D₁.q * R.D₂.q) : ℝ)^t)
  rw [Nat.cast_mul]
  exact div_le_div_of_nonneg_left hd.le (by positivity) (Real.rpow_le_rpow (by positivity) hq ht.le)

theorem at_one (H : FirstMoment.External) {η δ : ℝ} (hη : 0 < η) (hd : 0 < δ) :
    ∃ N : ℝ, ∀ J : Instance, N ≤ K J → (J.D.q:ℝ) ≤ K J^(1-η) → sign J.F J.D = 1 →
      mean J.F (central J) ≤ 2+δ := by
  obtain ⟨C,M,_,h⟩ := FirstMoment.uniform hη zero_lt_one H
  have ht := (tendsto_rpow_neg_atTop (show 0 < (1:ℝ) by norm_num)).const_mul C
  rw [mul_zero] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (ge_mem_nhds hd))
  refine ⟨max M N,fun J hk hq hs => ?_⟩
  have hh := h J ((le_max_left _ _).trans hk) 1 ⟨hs,le_rfl,by simpa using hq⟩
  have he : |mean J.F (central J)-2| ≤ δ := by
    simpa [eigen_one,Twist.value] using hh.trans (hN _ ((le_max_right _ _).trans hk))
  linarith [(abs_le.mp he).2]

theorem mixed_one (H : FirstMoment.External) (A : DoublePoisson.Formula)
    (hh : SecondStart.Hecke) (F : Active.Fourier)
    {η : ℝ} (hη : 0 < η) :
    ∃ C N : ℝ, 0 < C ∧ ∀ R : Pair, N ≤ K (left R) →
      (R.D₁.q:ℝ) * R.D₂.q ≤ K (left R)^(1-η) →
      |mean R.F (fun i => central (left R) i * central (Joint.second R) i) - 4 * Lproduct R| ≤
        C * K (left R)^(-(η/4)) := by
  obtain ⟨C,N,hC,h⟩ := ProductTail.mixed_trace A H hh F hη (show 0 < η/4 by positivity)
  refine ⟨C,N,hC,fun R hk hq => ?_⟩
  let k := K (left R)
  have hk' : 0 < k := zero_lt_one.trans (weight_gt _)
  have he := h R hk 1 one_pos (by simpa using hq)
  rw [mixedError,mixedMain_eq,crossCoeff_one,mul_one,Nat.cast_one,mul_one] at he
  simp only [eigen_one,one_mul] at he
  apply he.trans
  have hq' : √((R.D₁.q:ℝ) * R.D₂.q) ≤ k^((1-η)/2) := by
    apply Real.sqrt_le_iff.mpr
    rw [← Real.rpow_mul_natCast hk'.le]
    push_cast
    rw [show (1-η)/2*2 = 1-η by ring]
    exact ⟨by positivity,hq⟩
  apply (mul_le_mul_of_nonneg_left hq' (show 0 ≤ C*k^(-1/2+η/4) by positivity)).trans
  rw [mul_assoc,← Real.rpow_add hk',show -1/2+η/4+(1-η)/2 = -(η/4) by ring]

theorem power_save {a t d C : ℝ} (ht : t < a) (hd : 0 < d) :
    ∀ᶠ k : ℝ in atTop, C*k^(-a) ≤ d/k^t := by
  have hl := (tendsto_rpow_neg_atTop (sub_pos.mpr ht)).const_mul C
  rw [mul_zero] at hl
  filter_upwards [eventually_gt_atTop (0:ℝ),hl.eventually (ge_mem_nhds hd)] with k hk he
  rw [le_div_iff₀ (by positivity),mul_assoc,← Real.rpow_add hk,
    show -a+t = -(a-t) by ring]
  exact he

theorem range_le {k η : ℝ} (hk : 1 ≤ k) (hη : 0 < η) :
    k^(1-η) ≤ k := by
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hk
    (sub_le_self (1:ℝ) hη.le)

theorem surplus (H : FirstMoment.External) (A : DoublePoisson.Formula)
    (hh : SecondStart.Hecke) (F : Active.Fourier) (hs : Siegel) (ho : OrderedAtOne)
    {η κ e : ℝ} (hη : 0 < η) (hκ : 0 < κ) (he : 0 < e) :
    ∃ N : ℝ, ∀ R : Pair, N ≤ K (left R) →
      (R.D₁.q:ℝ) * R.D₂.q ≤ K (left R)^(1-η) →
      ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u+v ≤ (2-κ)*Lproduct R →
        1/K (left R)^e ≤ mean R.F (fun i => central (left R) i * central (Joint.second R) i)
          -u*mean R.F (central (Joint.second R)) -v*mean R.F (central (left R)) := by
  let t := min (η/8) (e/2)
  have ht : 0 < t := by unfold t; positivity
  have hta : t < η/4 := (min_le_left _ _).trans_lt (by linarith)
  have hte : t < e := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨d,hd,hd'⟩ := lower hs ho ht
  obtain ⟨C,B,_,hb⟩ := mixed_one H A hh F hη
  have hk3 : 0 < κ/3 := by positivity
  obtain ⟨B',hb'⟩ := at_one H hη hk3
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((power_save (C := C) hta (mul_pos hk3 hd)).and
    (power_save (C := 1) hte (mul_pos hκ hd)))
  refine ⟨max N (max B B'),fun R hk hq u v hu hv huv => ?_⟩
  let k := K (left R)
  have hk' : 1 < k := weight_gt _
  have h₁ : 1 ≤ (R.D₁.q:ℝ) := by exact_mod_cast R.D₁.positive
  have h₂ : 1 ≤ (R.D₂.q:ℝ) := by exact_mod_cast R.D₂.positive
  obtain ⟨hn,hm⟩ := max_le_iff.mp hk
  obtain ⟨hB,hB'⟩ := max_le_iff.mp hm
  have hx := hb' (left R) hB' ((le_mul_of_one_le_right (zero_le_one.trans h₁) h₂).trans hq)
    R.admissible₁
  have hy := hb' (Joint.second R) hB'
    ((le_mul_of_one_le_left (zero_le_one.trans h₂) h₁).trans hq) R.admissible₂
  change mean R.F (central (left R)) ≤ 2+κ/3 at hx
  change mean R.F (central (Joint.second R)) ≤ 2+κ/3 at hy
  have hl := hd' R (hq.trans (range_le hk'.le hη))
  obtain ⟨ha,hc⟩ := hN _ hn
  rw [mul_div_assoc] at ha
  rw [one_mul, Real.rpow_neg (zero_le_one.trans hk'.le), ← one_div, mul_div_assoc] at hc
  have h0 : 0 ≤ Lproduct R := le_trans (div_nonneg hd.le (Real.rpow_nonneg
    (zero_le_one.trans hk'.le) _)) hl
  have hz := (abs_le.mp ((hb R hB hq).trans
    (ha.trans (mul_le_mul_of_nonneg_left hl hk3.le)))).1
  apply (hc.trans (mul_le_mul_of_nonneg_left hl hκ.le)).trans
  linarith only [hz,mul_le_mul_of_nonneg_left hy hu,mul_le_mul_of_nonneg_left hx hv,
    mul_le_mul_of_nonneg_left huv (show 0 ≤ 2+κ/3 by positivity),
    mul_nonneg (sq_nonneg κ) h0]

end QuadraticTwists.Arithmetic.Large
