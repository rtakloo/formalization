import QuadraticTwists.RankTransitionBound

/-! # Retaining only the stationary candidates for the differentiated
kernel, §21.1

Every frequency outside the stationary range is bounded individually by
the transition estimate, and the number of frequencies the window keeps
is polynomial, so the whole exterior contributes a power saving.
-/
noncomputable section
namespace QuadraticTwists.Frequency.Rank
open Real Finset Arithmetic DoublePoisson Poisson
open Arithmetic.Sieve (K)
open Arithmetic.MellinBounds (ell)
open Arithmetic.Joint.LogTilt.RankProfile (T)
open DoublePoisson.Dyadic (scale scale_pos)
open scoped Classical

variable {D E : Primitive} {Q : ℕ} {η ξ : ℝ}

/-- A kept frequency with a nonzero differentiated packet is either a
stationary candidate or lies beyond the degenerate product. -/
theorem dichotomy {J : Instance} {u v c : ℕ} {j l : ℕ} {b z : ℤ × ℤ}
    (i : Period Q D) (e : Period Q E) (hz : z ∈ kept J Q v c b)
    (h : DoublePoisson.Rank.packet Dyadic.partition J i e j l u v (c+1) b z ≠ 0) :
    (c+1,z) ∈ SaddleSum.candidates (Q^2*v) ∨
      ((Q^2*v:ℕ):ℤ) ≤ z.1*z.2 ∧ z.1*z.2 < (256:ℤ)*(Q:ℤ)^2*v := by
  obtain ⟨hp,hu⟩ := Arithmetic.FiniteTrace.product_range (qpos i) hz
  by_cases ht : z.1*z.2 < ((Q^2*v:ℕ):ℤ)
  · left
    apply SaddleSum.forced_candidate i e (Nat.succ_pos _) _ hp ht
    rw [SaddleSum.coefficient_eq]
    rw [DoublePoisson.Rank.packet,
      if_neg (show z ≠ 0 by intro h'; simp [h'] at hp)] at h
    exact left_ne_zero_of_mul h
  exact Or.inr ⟨le_of_not_gt ht,hu⟩

/-- The stationary part of the differentiated frequency window. -/
def interior (J : Instance) (j l : ℕ) (i : Period Q D) (e : Period Q E)
    (u v : ℕ) (ξ : ℝ) :=
  ∑ c ∈ Window.moduli (K J) Q v ξ, ∑ b ∈ Window.boxes J Q v ξ c,
    ∑ z ∈ (kept J Q v c b).filter (fun z => (c+1,z) ∈ SaddleSum.candidates (Q^2*v)),
      DoublePoisson.Rank.packet Dyadic.partition J i e j l u v (c+1) b z

/-- **One bound at each exterior mode suffices.** -/
theorem finite_to_interior (J : Instance) (j l : ℕ) (i : Period Q D) (e : Period Q E)
    (u v : ℕ) (ξ : ℝ) {F : ℝ} (hf : 0 ≤ F) (hd : Window.Data (K J) Q v ξ)
    (h : ∀ c ∈ Window.moduli (K J) Q v ξ, ∀ b ∈ Window.boxes J Q v ξ c,
      ∀ z ∈ kept J Q v c b, ((Q^2*v:ℕ):ℤ) ≤ z.1*z.2 →
        ‖DoublePoisson.Rank.packet Dyadic.partition J i e j l u v (c+1) b z‖ ≤ F) :
    ‖finite J j l i e u v ξ - interior J j l i e u v ξ‖ ≤
      (Window.κ+1)*boxConstant^2*515^2*(K J)^6 * F := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (retained_count hd) hf)
  rw [finite,interior,← sum_sub_distrib,sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro c hc
  rw [← sum_sub_distrib,sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro b hb
  rw [sum_filter,← sum_sub_distrib,← nsmul_eq_mul,← sum_const]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro z hz
  split
  · simpa using hf
  · rename_i hn
    rw [sub_zero]
    by_cases hp : DoublePoisson.Rank.packet Dyadic.partition J i e j l u v (c+1) b z = 0
    · simpa [hp] using hf
    exact h c hc b hb z hz ((dichotomy i e hz hp).resolve_left hn).1

/-- **Each exterior mode of the differentiated kernel is negligible.** -/
theorem exterior_packet (I : RadialIBP) (st : DiffTrace.StirlingRatio)
    (hgs : DiffTrace.GaussianShift) (j l : ℕ) (A : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ (C K₀ : ℝ), 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → 1 ≤ T J →
      T J = Real.log (K J * (J.D.q:ℝ)) → 2 ≤ ell J →
      ∀ {Q : ℕ} {D E : Primitive} (i : Period Q D) (e : Period Q E) (u v : ℕ),
      0 < u → 0 < v → ∀ (c : ℕ) (b z : ℤ × ℤ),
      |Real.log ((u:ℝ) * scale b.1)| ≤ A * T J → |Real.log (scale b.2)| ≤ A * T J →
      0 < angular v (scale b.1) (scale b.2) (↑(c+1:ℕ)) →
      angular v (scale b.1) (scale b.2) (↑(c+1:ℕ)) ≤ 4*π * K J^(3/2:ℝ) →
      √(scale b.1 * scale b.2) ≤ K J^3 →
      ((Q^2*v:ℕ):ℤ) ≤ z.1*z.2 →
      ‖DoublePoisson.Rank.packet Dyadic.partition J i e j l u v (c+1) b z‖
        ≤ C*K J^(-s) := by
  obtain ⟨D,K₀,hD,hd⟩ := decay I st hgs j l A (show 0 < s+3 by positivity)
  refine ⟨D,max K₀ 4,hD,?_⟩
  intro J hk hT hTe hell Q X Y i e u v hu hv c b z hb1 hb2 hc hC hmn hz
  obtain ⟨hk0,hk4⟩ := max_le_iff.mp hk
  have hp : 0 < K J := by linarith
  have hq := qpos i
  have ht := Transition.criterion (Nat.succ_pos c) hq (scale_pos b.1) (scale_pos b.2) hz
  have hh := hd J hk0 hT hTe hell u hu b hb1 hb2 _ _ _ hc hC ht
  unfold DoublePoisson.Rank.packet
  split
  · rw [norm_zero]; positivity
  · rw [log_form J hT j l hu b z ‹_›,norm_mul,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_left (by positivity) (p_bound i e _ _ _)).trans ?_
    refine (mul_le_mul ((div_le_self (Real.sqrt_nonneg _)
      (by linarith [Real.two_le_pi])).trans hmn)
      hh (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [show -(s+3) = -s + -(3:ℝ) by ring, Real.rpow_add hp,
      Real.rpow_neg hp.le 3,
      show K J ^ (3:ℝ) = K J ^ 3 by exact_mod_cast Real.rpow_natCast (K J) 3]
    field_simp

/-- **The exterior frequencies of the differentiated window.** -/
theorem exterior_tail (I : RadialIBP) (st : DiffTrace.StirlingRatio)
    (hgs : DiffTrace.GaussianShift) (j l : ℕ) {A : ℝ} (ha : 0 < A) (hξ : 0 < ξ)
    (hsm : ξ ≤ 1/20) (hg : 2*ξ < η) :
    ∃ (C K₀ : ℝ), 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → 1 ≤ T J →
      T J = Real.log (K J * (J.D.q:ℝ)) → 2 ≤ ell J →
      ∀ {Q : ℕ} {D E : Primitive} (i : Period Q D) (e : Period Q E)
        (u v : ℕ), 0 < u → (u:ℝ) ≤ K J → 0 < v → (Q:ℝ)^2*v ≤ K J^(1-η) →
        ‖finite J j l i e u v ξ - interior J j l i e u v ξ‖ ≤ C*K J^(-A) := by
  obtain ⟨C,K₀,hC,h⟩ := exterior_packet I st hgs j l 4 (show 0 < A+6 by positivity)
  have hw := Window.κ_pos
  have hb := constant_pos
  refine ⟨(Window.κ+1)*boxConstant^2*515^2*C,max K₀ (1+Window.κ^2),by positivity,?_⟩
  intro J hk hT hTe hell Q X Y i e u v hu huk hv hQ
  obtain ⟨hk0,hκ⟩ := max_le_iff.mp hk
  have hp := Arithmetic.Sieve.weight_gt J
  have hk' := zero_lt_one.trans hp
  have hq : (0:ℝ) < (J.D.q:ℝ) := by exact_mod_cast J.D.positive
  have hq1 : (1:ℝ) ≤ (J.D.q:ℝ) := by exact_mod_cast J.D.positive
  have hTK : Real.log (K J) ≤ T J := by
    rw [hTe]
    exact Real.log_le_log hk' (le_mul_of_one_le_right hk'.le hq1)
  have hd : Window.Data (K J) Q v ξ := by
    refine ⟨hp.le,by exact_mod_cast qpos i,by exact_mod_cast hv,hQ.trans ?_,hsm⟩
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp.le
      (show 1-η ≤ 1 by linarith)
  have hF : 0 ≤ C*K J^(-(A+6)) := by positivity
  refine (finite_to_interior J j l i e u v ξ hF hd ?_).trans_eq ?_
  · intro c _ b hbox z _ hzp
    obtain ⟨hm,hn,hcc,_,_⟩ := Window.geometry hd hbox hQ
    have hupper := (Window.scaling hd hbox hQ (by linarith)).1
    have hmn : √(scale b.1 * scale b.2) ≤ K J^3 :=
      Real.sqrt_le_iff.mpr ⟨by positivity,by
        rw [sq]
        exact mul_le_mul (hm.le.trans hd.upper) (hn.le.trans hd.upper)
          (scale_pos _).le (by positivity)⟩
    obtain ⟨hb1,hb2⟩ := box_log J hd hκ hbox hu huk hTK
    exact h J hk0 hT hTe hell i e u v hu hv c b z hb1 hb2
      (lt_trans (by positivity) hcc) hupper hmn hzp
  · rw [show -(A+6) = -A + -(6:ℝ) by ring, Real.rpow_add hk',Real.rpow_neg hk'.le 6,
      show K J^(6:ℝ) = K J^6 by exact_mod_cast Real.rpow_natCast (K J) 6]
    field_simp
    ring

/-- The nonstationary frequencies of one divisor pair. -/
theorem window_to_finite (H : Nonstationary) (st : DiffTrace.StirlingRatio)
    (hgs : DiffTrace.GaussianShift) (j l : ℕ) {R : ℝ} (hξ : 0 < ξ) (hsm : ξ ≤ 1/20)
    (hg : 2*ξ < η) (hR : 0 < R) :
    ∃ (C K₀ : ℝ), 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → 1 ≤ T J →
      T J = Real.log (K J * (J.D.q:ℝ)) → 2 ≤ ell J →
      ∀ {Q : ℕ} {D E : Primitive} (i : Period Q D) (e : Period Q E)
        (u v : ℕ), 0 < u → (u:ℝ) ≤ K J → 0 < v → (Q:ℝ)^2*v ≤ K J^(1-η) →
      ‖DoublePoisson.Rank.finiteSum J i e j l u v ξ - finite J j l i e u v ξ‖
        ≤ C * K J^(-R) := by
  obtain ⟨D₀,K₁,h₁⟩ := amplitudes st hgs j l 4
  obtain ⟨C,K₂,hC,h₂⟩ := frequency_tail H D₀ hR hξ hsm hg j l
  refine ⟨C,max (1+Window.κ^2) (max K₁ K₂),hC,?_⟩
  intro J hk hT hTe hell Q D E i e u v hu huk hv hs
  obtain ⟨hκ,hk'⟩ := max_le_iff.mp hk
  have hq1 : (1:ℝ) ≤ (J.D.q:ℝ) := by exact_mod_cast J.D.positive
  have hk0 := zero_lt_one.trans (Arithmetic.Sieve.weight_gt J)
  have hTK : Real.log (K J) ≤ T J := by
    rw [hTe]
    exact Real.log_le_log hk0 (le_mul_of_one_le_right hk0.le hq1)
  have hb := hs.trans ((Real.rpow_le_rpow_of_exponent_le
    (Arithmetic.Sieve.weight_gt J).le (by linarith : 1-η ≤ 1)).trans_eq (Real.rpow_one _))
  have hw : Window.Data (K J) Q v ξ :=
    ⟨(Arithmetic.Sieve.weight_gt J).le,by exact_mod_cast qpos i,
      by exact_mod_cast hv,hb,hsm⟩
  exact h₂ J (le_of_max_le_right hk') i e u v hv hs
    (represented D₀ J j l i e u v ξ hw hκ hu huk hTK
      (fun b hb1 hb2 => h₁ J (le_of_max_le_left hk') hT hTe hell u hu b hb1 hb2)
      (fun c b => log_form J hT j l hu b))

/-- **The differentiated lattice sum, down to its stationary part.** -/
theorem truncate (I : RadialIBP) (H : Nonstationary) (st : DiffTrace.StirlingRatio)
    (hgs : DiffTrace.GaussianShift) (F : DoublePoisson.Formula) (j l : ℕ) {R : ℝ}
    (hξ : 0 < ξ) (hsm : ξ ≤ 1/20) (hg : 2*ξ < η) (hR : 0 < R) :
    ∃ (C K₀ : ℝ), 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → 2 < T J → 2 < K J →
      2 ≤ ell J → ((⌈(R+4)/(ξ/2)+2⌉₊:ℝ)+1) ≤ ell J →
      T J = Real.log (K J * (J.D.q:ℝ)) →
      ∀ (Q : ℕ) (D E : Primitive) (i : Period Q D) (e : Period Q E),
      D.q = J.D.q → E.q = J.D.q →
      (∀ n : ℕ, D.χ n = J.D.value n) → (∀ n : ℕ, E.χ n = J.D.value n) →
      ∀ u v : ℕ, 0 < u → (u:ℝ) ≤ K J → 0 < v → (Q:ℝ)^2*v ≤ K J^(1-η) →
      ‖DoublePoisson.Rank.full J i e j l u v - interior J j l i e u v ξ‖
        ≤ C * K J^(-R) := by
  obtain ⟨B,K₁,hB,h₁⟩ := DoublePoisson.Rank.truncate st hgs F j l hξ hsm hR
  obtain ⟨D₀,K₂,hC,h₂⟩ := window_to_finite H st hgs j l hξ hsm hg hR
  obtain ⟨G,K₃,hG,h₃⟩ := exterior_tail I st hgs j l hR hξ hsm hg
  refine ⟨B+D₀+G,max K₁ (max K₂ K₃),by positivity,?_⟩
  intro J hk hT hK hell hell' hTe Q D E i e h₁' h₂' hχ hψ u v hu huk hv hs
  obtain ⟨hk₁,hk'⟩ := max_le_iff.mp hk
  obtain ⟨hk₂,hk₃⟩ := max_le_iff.mp hk'
  have hp := Arithmetic.Sieve.weight_gt J
  have hb := hs.trans ((Real.rpow_le_rpow_of_exponent_le hp.le
    (by linarith : 1-η ≤ 1)).trans_eq (Real.rpow_one _))
  have hT1 : (1:ℝ) ≤ T J := by linarith
  rw [add_mul,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (finite J j l i e u v ξ) _).trans
    (add_le_add ?_ (h₃ J hk₃ hT1 hTe hell i e u v hu huk hv hs))
  exact (norm_sub_le_norm_sub_add_norm_sub _
    (DoublePoisson.Rank.finiteSum J i e j l u v ξ) _).trans
    (add_le_add (h₁ J hk₁ hT hK hell hell' Q D E i e h₁' h₂' hχ hψ u v hu hv hb)
      (h₂ J hk₂ hT1 hTe hell i e u v hu huk hv hs))

end QuadraticTwists.Frequency.Rank
