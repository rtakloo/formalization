import QuadraticTwists.RankAmplitude
import QuadraticTwists.RankFiniteWindow

/-! # The angular representation of the differentiated packets, §21.1

The elimination of the nonstationary frequencies is generic in the
amplitude data, so §21 needs only to present its packets in the same
form: a bounded coefficient times an oscillatory integral whose amplitude
has uniformly bounded directional derivatives.  The one new point is the
range of the boxes: the amplitude of the differentiated weight is
absolute only on boxes whose logarithmic size is a bounded multiple of
the tilt, and the window of §5 keeps exactly such boxes.
-/
noncomputable section
namespace QuadraticTwists.Frequency.Rank
open Real Finset Arithmetic DoublePoisson Poisson
open Arithmetic.Sieve (K)
open Arithmetic.MellinBounds (ell)
open Arithmetic.Joint.LogTilt.RankProfile (T)
open DoublePoisson.Dyadic (scale scale_pos)

variable {D E : Primitive} {Q : ℕ} {η ξ : ℝ}

/-- A logarithm bounded on both sides. -/
theorem log_abs_le {x c : ℝ} (hx : 0 < x) (h1 : x ≤ c) (h2 : x⁻¹ ≤ c) :
    |Real.log x| ≤ Real.log c := by
  refine abs_le.mpr ⟨?_,Real.log_le_log hx h1⟩
  have h := Real.log_le_log (by positivity) h2
  rwa [Real.log_inv,neg_le] at h

/-- **The window keeps only boxes of bounded logarithmic size.** -/
theorem box_log (J : Instance) {v c : ℕ} (hd : Window.Data (K J) Q v ξ)
    (hK : 1 + Window.κ^2 ≤ K J) {b : ℤ × ℤ} (hb : b ∈ Window.boxes J Q v ξ c)
    {u : ℕ} (hu : 0 < u) (hul : (u:ℝ) ≤ K J) (hTK : Real.log (K J) ≤ T J) :
    |Real.log ((u:ℝ) * scale b.1)| ≤ 4 * T J ∧ |Real.log (scale b.2)| ≤ 4 * T J := by
  have hκ := Window.κ_pos
  have hk1 : (1:ℝ) ≤ K J := by nlinarith
  have hk0 : (0:ℝ) < K J := by linarith
  have hu1 : (1:ℝ) ≤ (u:ℝ) := by exact_mod_cast hu
  have hm := scale_pos b.1
  have hn := scale_pos b.2
  have hsq := (Window.criterion hd).mp hb
  simp only [DyadicTail.Removed,not_or,not_le] at hsq
  obtain ⟨hmu,hnu,hc⟩ := hsq
  have hcp : (1:ℝ) ≤ (↑(c+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos c
  have hM : scale b.1 ≤ K J^3 := hmu.le.trans hd.upper
  have hN : scale b.2 ≤ K J^3 := hnu.le.trans hd.upper
  have hc' : (↑(c+1:ℕ):ℝ) * K J < Window.κ * √((v:ℝ)*scale b.2*scale b.1) := by
    rw [show (v:ℝ)*scale b.2*scale b.1 = (v:ℝ)*scale b.1*scale b.2 by ring]
    exact hc
  have hl1 : (scale b.1)⁻¹ ≤ (1+Window.κ^2)*K J^3 :=
    Window.lower_index hd hcp hm hn hnu.le hc
  have hl2 : (scale b.2)⁻¹ ≤ (1+Window.κ^2)*K J^3 :=
    Window.lower_index hd hcp hn hm hmu.le hc'
  have hpow : (1+Window.κ^2)*K J^3 ≤ K J^4 := by nlinarith [pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1) hk1 3]
  have hlog4 : Real.log (K J^4) = 4 * Real.log (K J) := by
    rw [Real.log_pow]
    push_cast
    ring
  have hT0 : 0 ≤ T J := le_trans (Real.log_nonneg hk1) hTK
  constructor
  · refine (log_abs_le (c := K J^4) (by positivity) ?_ ?_).trans ?_
    · calc (u:ℝ) * scale b.1 ≤ K J * K J^3 := mul_le_mul hul hM hm.le hk0.le
        _ = K J^4 := by ring
    · rw [mul_inv]
      calc (u:ℝ)⁻¹ * (scale b.1)⁻¹ ≤ 1 * ((1+Window.κ^2)*K J^3) :=
            mul_le_mul (by rwa [inv_le_one₀ (by linarith)]) hl1 (by positivity) (by norm_num)
        _ ≤ K J^4 := by linarith
    · rw [hlog4]
      linarith
  · refine (log_abs_le hn (hN.trans (by nlinarith)) (hl2.trans hpow)).trans ?_
    rw [hlog4]
    linarith

def Represented (D₀ : ℕ → ℝ) (J : Instance) (j l : ℕ) (i : Period Q D) (e : Period Q E)
    (u v : ℕ) (ξ : ℝ) : Prop :=
  ∀ c ∈ Window.moduli (K J) Q v ξ, ∀ b ∈ Window.boxes J Q v ξ c,
    Representation D₀ (K J) (angular v (scale b.1) (scale b.2) (↑(c+1:ℕ)))
      (step (scale b.1) (↑(c+1:ℕ)) Q) (step (scale b.2) (↑(c+1:ℕ)) Q)
      (DoublePoisson.Rank.packet Dyadic.partition J i e j l u v (c+1) b)

def finite (J : Instance) (j l : ℕ) (i : Period Q D) (e : Period Q E)
    (u v : ℕ) (ξ : ℝ) :=
  ∑ c ∈ Window.moduli (K J) Q v ξ, ∑ b ∈ Window.boxes J Q v ξ c, ∑ z ∈ kept J Q v c b,
    DoublePoisson.Rank.packet Dyadic.partition J i e j l u v (c+1) b z

/-- **The differentiated packets have the angular representation.** -/
theorem represented (D₀ : ℕ → ℝ) (J : Instance) (j l : ℕ) (i : Period Q D) (e : Period Q E)
    (u v : ℕ) (ξ : ℝ) (hd : Window.Data (K J) Q v ξ) (hK : 1 + Window.κ^2 ≤ K J)
    (hu : 0 < u) (hul : (u:ℝ) ≤ K J) (hTK : Real.log (K J) ≤ T J)
    (ha : ∀ b : ℤ × ℤ, |Real.log ((u:ℝ) * scale b.1)| ≤ 4 * T J →
      |Real.log (scale b.2)| ≤ 4 * T J → amplitude (window J j l u b) D₀)
    (ht : ∀ c (b : ℤ × ℤ), LogForm J j l u v (c+1) Q b) :
    Represented D₀ J j l i e u v ξ := by
  intro c _ b hb
  refine ⟨by simp [DoublePoisson.Rank.packet],?_⟩
  intro z hz
  have hsq := (Window.criterion hd).mp hb
  simp only [DyadicTail.Removed,not_or,not_le] at hsq
  have hp := zero_lt_one.trans_le hd.k
  have hm := scale_pos b.1
  have hn := scale_pos b.2
  have hf : √(scale b.1 * scale b.2) ≤ K J^3 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by
      rw [sq]
      exact mul_le_mul (hsq.1.le.trans hd.upper) (hsq.2.1.le.trans hd.upper) hn.le
        (by positivity)⟩
  obtain ⟨h1,h2⟩ := box_log J hd hK hb hu hul hTK
  refine ⟨_,Arithmetic.Petersson.order J,
    Poisson.P (c+1) i e v z.1 z.2 * ((√(scale b.1*scale b.2)/(2*π):ℝ):ℂ),ha b h1 h2,?_,?_⟩
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (by positivity) (p_bound i e _ _ _)).trans
      ((div_le_self (by positivity) (by linarith [Real.two_le_pi])).trans hf)
  · rw [DoublePoisson.Rank.packet,if_neg hz,ht c b z hz,mul_assoc]

/-- **The discarded frequencies of the differentiated packets.** -/
theorem frequency_tail (H : Nonstationary) (D₀ : ℕ → ℝ)
    {A : ℝ} (ha : 0 < A) (hξ : 0 < ξ) (hs : ξ ≤ 1/20) (hg : 2*ξ < η) (j l : ℕ) :
    ∃ C k₀ : ℝ, 0 < C ∧ ∀ J : Instance, k₀ ≤ K J →
      ∀ {Q : ℕ} {D E : Primitive} (i : Period Q D) (e : Period Q E)
        (u v : ℕ), 0 < v → (Q:ℝ)^2*v ≤ K J^(1-η) →
      Represented D₀ J j l i e u v ξ →
      ‖DoublePoisson.Rank.finiteSum J i e j l u v ξ - finite J j l i e u v ξ‖
        ≤ C * K J ^ (-A) := by
  obtain ⟨U,k₀,hU,h⟩ := eliminate H D₀ (show 0 < A+4 by linarith) (show ξ < η by linarith)
  have hw := Window.κ_pos
  have hb := constant_pos
  refine ⟨(Window.κ+1) * boxConstant^2 * U,k₀,by positivity,?_⟩
  intro J hk Q D E i e u v hv hQ hr
  have hp := Arithmetic.Sieve.weight_gt J
  have hk' := zero_lt_one.trans hp
  have hq := qpos i
  have hd : Window.Data (K J) Q v ξ := by
    refine ⟨hp.le,by exact_mod_cast hq,by exact_mod_cast hv,hQ.trans ?_,hs⟩
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp.le
      (show 1-η ≤ 1 by linarith)
  let U₁ := U*K J ^ (-(A+4))
  have hU₁ : 0 ≤ U₁ := by unfold U₁; positivity
  have per (c : ℕ) (hc : c ∈ Window.moduli (K J) Q v ξ)
      (b : ℤ × ℤ) (hb' : b ∈ Window.boxes J Q v ξ c) :
      ‖(∑' z, DoublePoisson.Rank.packet Dyadic.partition J i e j l u v (c+1) b z) -
        ∑ z ∈ kept J Q v c b,
          DoublePoisson.Rank.packet Dyadic.partition J i e j l u v (c+1) b z‖ ≤ U₁ := by
    have hsc := of_retained J hq hv (Dyadic.scale_pos b.1) (Dyadic.scale_pos b.2)
      hg hQ c ((Window.criterion hd).mp hb')
    exact (h _ hk _ _ _ _ _ hsc _ (hr _ hc _ hb')).2
  rw [DoublePoisson.Rank.finiteSum,finite,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _c ∈ Window.moduli (K J) Q v ξ, (boxConstant*K J)^2 * U₁ := by
      apply sum_le_sum
      intro c hc
      rw [← sum_sub_distrib]
      apply (norm_sum_le _ _).trans
      apply (sum_le_sum (per c hc)).trans
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (box_count J Q v ξ c) hU₁
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right (modulus_count hd)
        (show 0 ≤ (boxConstant*K J)^2 * U₁ by positivity)).trans_eq
      unfold U₁
      rw [show -(A+4) = -A + -(4:ℝ) by ring, Real.rpow_add hk',Real.rpow_neg hk'.le 4,
        show K J^(4:ℝ) = K J^4 by exact_mod_cast Real.rpow_natCast (K J) 4]
      field_simp
      ring

/-- The exterior sum restricted to the divisors of the level. -/
theorem restrict_sum (J : Instance) {A : ℝ} {Q r : ℕ} (hQ : 0 < Q) (hη : 0 < η)
    (hr : (Q:ℝ)^2*r ≤ K J^(1-η)) {C : ℝ} (hC : 0 < C)
    (f g : ℕ → ℕ → ℂ) (h : ∀ u v : ℕ, 0 < u → 0 < v → (Q:ℝ)^2*v ≤ K J^(1-η) →
      (u:ℝ) ≤ K J → ‖f u v - g u v‖ ≤ C * K J^(-(A+1))) :
    ‖Window.exterior J f r - Window.exterior J g r‖ ≤ 8*π*C * K J^(-A) := by
  have hk := Arithmetic.Sieve.weight_gt J
  have hk0 := zero_lt_one.trans hk
  have hs := hr.trans ((Real.rpow_le_rpow_of_exponent_le hk.le
    (by linarith : 1-η ≤ 1)).trans_eq (Real.rpow_one _))
  let g' := fun u v : ℕ => if (Q:ℝ)^2*v ≤ K J^(1-η) ∧ (u:ℝ) ≤ K J then g u v else f u v
  have he : Window.exterior J g r = Window.exterior J g' r := by
    apply Finset.sum_congr rfl
    intro u hu'
    have hu := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.div_le_self r u))
      (sq_nonneg (Q:ℝ))).trans hr
    have hur : (u:ℝ) ≤ (r:ℝ) := Nat.cast_le.mpr
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hu').2)
        (Nat.dvd_of_mem_divisors hu'))
    have hq1 : (1:ℝ) ≤ (Q:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hQ)
    have huk : (u:ℝ) ≤ K J := by nlinarith [Nat.cast_nonneg (α := ℝ) r]
    simp [g',hu,huk]
  rw [he]
  refine Window.summed J hQ hs hC f g' ?_
  intro u v hu hv hvq
  dsimp [g']
  split
  · exact h u v hu hv (by tauto) (by tauto)
  · rw [sub_self,norm_zero]
    positivity

/-- **The differentiated frequency window, summed over the divisors.** -/
theorem summed (H : Nonstationary) (st : DiffTrace.StirlingRatio) (hgs : DiffTrace.GaussianShift)
    (j l : ℕ) {A : ℝ} (hξ : 0 < ξ) (hx : ξ ≤ 1/20) (hg : 2*ξ < η) (ha : 0 < A) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → 1 ≤ T J →
      T J = Real.log (K J * (J.D.q:ℝ)) → 2 ≤ ell J →
      ∀ {Q : ℕ} {D E : Primitive} (i : Period Q D) (e : Period Q E)
        (r : ℕ), (Q:ℝ)^2*r ≤ K J^(1-η) →
      ‖Window.exterior J (fun u v => DoublePoisson.Rank.finiteSum J i e j l u v ξ) r -
        Window.exterior J (fun u v => finite J j l i e u v ξ) r‖ ≤ C * K J ^ (-A) := by
  obtain ⟨D₀,K₁,h₁⟩ := amplitudes st hgs j l 4
  obtain ⟨C,K₂,hC,h₂⟩ := frequency_tail H D₀ (show 0 < A+1 by positivity) hξ hx hg j l
  refine ⟨8*π*C,max (1+Window.κ^2) (max K₁ K₂),by positivity,?_⟩
  intro J hk hT hTe hell Q D E i e r hr
  have hη : 0 < η := by linarith
  obtain ⟨hκ,hk'⟩ := max_le_iff.mp hk
  have hq : (0:ℝ) < (J.D.q:ℝ) := by exact_mod_cast J.D.positive
  have hq1 : (1:ℝ) ≤ (J.D.q:ℝ) := by exact_mod_cast J.D.positive
  have hk0 := zero_lt_one.trans (Arithmetic.Sieve.weight_gt J)
  have hTK : Real.log (K J) ≤ T J := by
    rw [hTe]
    exact Real.log_le_log hk0 (le_mul_of_one_le_right hk0.le hq1)
  apply restrict_sum J (qpos i) hη hr hC
  intro u v hu hv hs huk
  have hb := hs.trans ((Real.rpow_le_rpow_of_exponent_le
    (Arithmetic.Sieve.weight_gt J).le (by linarith : 1-η ≤ 1)).trans_eq (Real.rpow_one _))
  have hw : Window.Data (K J) Q v ξ :=
    ⟨(Arithmetic.Sieve.weight_gt J).le,by exact_mod_cast qpos i,by exact_mod_cast hv,hb,hx⟩
  exact h₂ J (le_of_max_le_right hk') i e u v hv hs
    (represented D₀ J j l i e u v ξ hw hκ hu huk hTK
      (fun b hb1 hb2 => h₁ J (le_of_max_le_left hk') hT hTe hell u hu b hb1 hb2)
      (fun c b => log_form J hT j l hu b))

end QuadraticTwists.Frequency.Rank
