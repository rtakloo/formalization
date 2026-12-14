import QuadraticTwists.Reduction

/-! # The pointwise consequence (2.3) of the stationary phase step
No arithmetic separation is used here. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Pointwise
open Real Finset Sieve TraceError Hyperbola Transform Reduction Poisson

theorem finite_main (J : Instance) {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ‖model J u v‖ ≤ C * √((J.D.q:ℝ)^2*v)) :
    |entry J (model J) u v| ≤ 8*π*C*(J.D.q:ℝ) := by
  have hm : ‖4*J.D.value u / (√(u:ℝ):ℂ) * (2*(π:ℂ)*Hyperbola.phase J)‖ ≤ 8*π := by
    have hh : ‖J.D.value u‖ ≤ 1 := J.D.χ.norm_le_one _
    have hp : 1 ≤ √(u:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hu)
    have he : ‖Hyperbola.phase J‖ = 1 := by simp [Hyperbola.phase]
    simp only [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,
      abs_of_nonneg (Real.sqrt_nonneg _),he,mul_one]
    norm_num
    apply le_trans (mul_le_mul_of_nonneg_right (div_le_self
      (by positivity) hp) (by positivity : (0:ℝ) ≤ 2*π))
    nlinarith [mul_le_mul_of_nonneg_right hh Real.pi_pos.le]
  have hp : 0 < (v:ℝ) := by positivity
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (Nat.cast_nonneg _)] at h
  unfold entry SaddleSum.entry
  rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _),div_le_iff₀ (by positivity)]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul]
  refine (mul_le_mul hm h (norm_nonneg _) (by positivity)).trans ?_
  rw [Nat.cast_mul]
  refine le_trans ( le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (le_mul_of_one_le_left hp.le hu')) (by positivity : 0 ≤ 8*π*C*(J.D.q:ℝ)))
  ring

theorem model_bound {δ : ℝ} (hd : 0 < δ) (h : Cost.DivisorBound)
    (H : MellinBounds.Inputs) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → ∀ u v : ℕ,
      0 < u → 0 < v → ((J.D.q^2*v:ℕ):ℝ) ≤ K J →
      |entry J (model J) u v| ≤ C * K J ^ (-(1/2:ℝ)+δ) * J.D.q := by
  obtain ⟨C,K₀,hC,_,hh⟩ := SaddleSum.main_bound h H hd
  refine ⟨8*π*C,K₀,by positivity,?_⟩
  intro J hj u v hu hv hq
  have hk := zero_lt_one.trans (weight_gt J)
  have ht := hh (K J) hj J.D.q u v hv hq (individual (datum J)) (individual (datum J))
    J J le_rfl le_rfl
  have he : SaddleSum.amp J.D.q (datum J) (datum J) = 1 := amp J
  rw [he,mul_one] at ht
  rw [mul_assoc (8*π) C]
  exact finite_main J hu hv (by positivity) ht


theorem simplify {k q u v B δ : ℝ} (hk : 1 ≤ k) (hq : 0 ≤ q)
    (hu : 1 ≤ u) (_hv : 0 ≤ v) (hB : 0 < B) (hr : q^2*v ≤ k) :
    B*k^δ * k^(-(3/2:ℝ)) * q^2 * (√v/u) ≤ B * k^(-(1/2:ℝ)+δ) * q := by
  have hp := zero_lt_one.trans_le hk
  have ht : q * √v ≤ k := by
    rw [← Real.sqrt_sq hq,← Real.sqrt_mul (sq_nonneg _)]
    exact (Real.sqrt_le_sqrt hr).trans ((Real.sqrt_le_iff).mpr ⟨hp.le,by nlinarith⟩)
  apply (mul_le_mul_of_nonneg_left (div_le_self (Real.sqrt_nonneg _) hu)
    (by positivity : 0 ≤ B*k^δ * k^(-(3/2:ℝ)) * q^2)).trans
  calc
    _ = B*k^δ * k^(-(3/2:ℝ)) * q * (q * √v) := by ring
    _ ≤ B*k^δ * k^(-(3/2:ℝ)) * q * k := by gcongr
    _ = _ := by
      have e : k^δ * k^(-(3/2:ℝ)) * k = k^(-(1/2:ℝ)+δ) := by
        rw [← Real.rpow_add hp,← Real.rpow_add_one hp.ne']
        ring_nf
      rw [← e]
      ring


theorem individual_of_expansion {η δ : ℝ} (hη : 0 < η) (hd : 0 < δ)
    (H : SquareTrace.External) (h : Cost.DivisorBound) (hs : ExpansionAt η) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → sign J.F J.D = 1 →
      ∀ u v : ℕ, 0 < u → 0 < v → (J.D.q:ℝ)^2*((u:ℝ)*v) ≤ K J ^ (1-η) →
      |entry J (raw J) u v| ≤ C * K J ^ (-(1/2:ℝ)+δ) * J.D.q := by
  obtain ⟨B,K₁,hB,hb⟩ := remainder_estimate_of_expansion hη hd h hs
  obtain ⟨C,K₂,hC,hc⟩ := model_bound hd h H.first.contour
  refine ⟨B+C,max K₁ K₂,by positivity,?_⟩
  intro J hj ha u v hu hv hr
  have ht := max_le_iff.mp hj
  have hv' := Reduction.range hη J hu hr
  have hm := hc J ht.2 u v hu hv hv'
  rw [Nat.cast_mul,Nat.cast_pow] at hv'
  have he := (hb J ht.1 ha u v hu hv hr).trans
    (simplify (weight_gt J).le (Nat.cast_nonneg _) (by exact_mod_cast hu) (Nat.cast_nonneg _) hB hv')
  rw [entry_split,add_mul,add_mul]
  exact (abs_add_le _ _).trans (add_le_add he hm)

theorem individual {η δ : ℝ} (hη : 0 < η) (hd : 0 < δ)
    (H : SquareTrace.External) (h : Cost.DivisorBound) (hs : Stationary η) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → sign J.F J.D = 1 →
      ∀ u v : ℕ, 0 < u → 0 < v → (J.D.q:ℝ)^2*((u:ℝ)*v) ≤ K J ^ (1-η) →
      |entry J (raw J) u v| ≤ C * K J ^ (-(1/2:ℝ)+δ) * J.D.q :=
  individual_of_expansion hη hd H h hs.toExpansionAt

theorem divisor_count (r : ℕ) : (r.divisors.card:ℝ) = tau r := by
  simpa only [sum_const, nsmul_eq_mul,mul_one,tau] using
    (Nat.sum_divisorsAntidiagonal (n:=r) (fun _ _ => (1:ℝ))).symm


theorem absorb {K q A B C ε : ℝ} (hk : 1 ≤ K) (hq : 1 ≤ q) (ha : 0 < A)
    (he : 0 < ε) :
    A/K + B * K^(ε/2) * (C * K^(-(1/2:ℝ)+ε/2) * q) ≤
      (A+B*C) * K^(-(1/2:ℝ)+ε) * q := by
  have hp := zero_lt_one.trans_le hk
  have h₁ : A/K ≤ A*K^(-(1/2:ℝ)+ε)*q := by
    rw [div_eq_mul_inv,← Real.rpow_neg_one]
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hq)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hk (by linarith)) ha.le
  have h₂ : K^(ε/2) * K^(-(1/2:ℝ)+ε/2) = K^(-(1/2:ℝ)+ε) := by
    rw [← Real.rpow_add hp]
    ring_nf
  refine (add_le_add h₁ le_rfl).trans_eq ?_
  linear_combination B*C*q*h₂


theorem equation_2_3_of_expansion {η ε : ℝ} (hη : 0 < η) (he : 0 < ε)
    (H : SquareTrace.External) (h : Cost.DivisorBound) (hs : ExpansionAt η) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → sign J.F J.D = 1 →
      ∀ r : ℕ, 0 < r → (J.D.q:ℝ)^2*r ≤ K J ^ (1-η) →
      |squareError J r| ≤ C * K J ^ (-(1/2:ℝ)+ε) * J.D.q * √(r:ℝ) := by
  have hp : 0 < ε/2 := by positivity
  obtain ⟨A,K₁,hA,ha⟩ := diagonal_estimate hη H
  obtain ⟨B,hB,hb⟩ := h (ε/2) hp
  obtain ⟨C,K₂,hC,hc⟩ := individual_of_expansion hη hp H h hs
  refine ⟨A+B*C,max 6 (max K₁ K₂),by positivity,?_⟩
  intro J hj had r hr hq
  obtain ⟨hk,h₁,h₂⟩ := (show 6 ≤ K J ∧ K₁ ≤ K J ∧ K₂ ≤ K J by simpa only [max_le_iff] using hj)
  have hK := zero_lt_one.trans (weight_gt J)
  obtain ⟨_,ht,hl⟩ := Diagonal.sizes J hη hq hr
  have he' : tau r ≤ B * K J ^ (ε/2) := (hb r hr).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hl hp.le) hB.le)
  rw [← div_le_iff₀ (by positivity : 0 < √(r:ℝ)),← abs_of_nonneg (Real.sqrt_nonneg (r:ℝ)),
    ← abs_div,split_index J H hk had hr]
  refine (abs_add_le _ _).trans ?_
  refine le_trans (add_le_add (ha J h₁ r hr ht) ?_)
    (absorb (B := B) (C := C) (weight_gt J).le (conductor_ge J.D) hA he)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he' (by positivity))
  rw [← divisor_count,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro u hu
  obtain ⟨hu',hv,_,_⟩ := Diagonal.divisor_bounds hu ht
  apply hc J h₂ had u (r/u) hu' hv
  rwa [← Nat.cast_mul,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hu)]

theorem equation_2_3 {η ε : ℝ} (hη : 0 < η) (he : 0 < ε)
    (H : SquareTrace.External) (h : Cost.DivisorBound) (hs : Stationary η) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → sign J.F J.D = 1 →
      ∀ r : ℕ, 0 < r → (J.D.q:ℝ)^2*r ≤ K J ^ (1-η) →
      |squareError J r| ≤ C * K J ^ (-(1/2:ℝ)+ε) * J.D.q * √(r:ℝ) :=
  equation_2_3_of_expansion hη he H h hs.toExpansionAt

end QuadraticTwists.Arithmetic.Pointwise
