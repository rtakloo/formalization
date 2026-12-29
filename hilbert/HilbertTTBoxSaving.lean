import HilbertTTChooseLengths
import HilbertTTShiftNormalize

/-! §27, v1 lines 6269–6273 and 6452–6461. Feed the chosen lengths
into the normalized fourth-moment inequality. The off-diagonal mass
enters through the averaged Poisson bound with its logarithmic loss
and the K⁻⁴ remainder; the cost of a box covers the trivial range. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Oscillation Boxes Real
open scoped Classical nonZeroDivisors
set_option maxHeartbeats 1000000

theorem tt_log_power {K τ : ℝ} (hk : 1 ≤ K) (ht : 0 < τ) (n : ℕ) :
    (1+Real.log K)^n ≤ (1+(n:ℝ)/τ)^n*K^τ := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simpa using one_le_rpow hk ht.le
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hs : 0 < τ/n := div_pos ht hn'
  have hk0 := zero_lt_one.trans_le hk
  have h1 := Real.log_le_rpow_div hk0.le hs
  have h2 := one_le_rpow hk hs.le
  have he : K^(τ/n)/(τ/n) = n/τ*K^(τ/n) := by
    field_simp
    ring
  have h3 : 1+Real.log K ≤ (1+n/τ)*K^(τ/n) := by
    rw [he] at h1
    rw [add_mul,one_mul]
    exact add_le_add h2 h1
  calc
    (1+Real.log K)^n ≤ ((1+n/τ)*K^(τ/n))^n :=
      pow_le_pow_left₀ (by linarith [Real.log_nonneg hk]) h3 n
    _ = _ := by rw [mul_pow,← rpow_mul_natCast hk0.le,div_mul_cancel₀ _ hn'.ne']

theorem tt_saving_fourth {K τ G H J a B c C E L X M F : ℝ} (n : ℕ)
    (hk : 1 ≤ K) (ht : 0 < τ) (hg : 0 < G) (hgk : G ≤ K) (ha : 0 < a) (hb : 0 < B)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hE : 0 ≤ E) (hL : 0 < L) (hX : 0 < X)
    (hh : a*G^2 ≤ B^2*H) (hj : a*(K^(-τ)*G^4) ≤ B*J) (hl : K^(-τ)*G^4 ≤ C*L)
    (hM : M ≤ H*J*X*(E*(1+Real.log K)^n/L+(K^4)⁻¹))
    (h : (F/X)^4 ≤ 2*c^9*(1/H^2+1/J+M/(H*J*X))) :
    let D := 2*c^9*(B^4/a^2+B/a+C*E*(1+(n:ℝ)/τ)^n+1)
    (F/X)^4 ≤ D*K^(2*τ)/G^4 ∧ F/X ≤ max 1 D*K^τ/G := by
  intro D
  have hk0 := zero_lt_one.trans_le hk
  have hH := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hh) (sq_nonneg B)
  have hJ := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hj) hb.le
  have hτ1 := one_le_rpow hk ht.le
  have hτ0 : 0 < K^τ := rpow_pos_of_pos hk0 _
  have h2τ : K^(2*τ) = K^τ*K^τ := by rw [two_mul,rpow_add hk0]
  have h2 : 1 ≤ K^(2*τ) := one_le_rpow hk (by positivity)
  have hg4 : 0 < G^4 := by positivity
  have hLinv : 1/L ≤ C*K^τ/G^4 := by
    rw [div_le_div_iff₀ hL hg4]
    rw [rpow_neg hk0.le] at hl
    have h' := mul_le_mul_of_nonneg_left hl hτ0.le
    rw [← mul_assoc,mul_inv_cancel₀ hτ0.ne',one_mul] at h'
    linarith
  have hlog := tt_log_power hk ht n
  have hn0 : 0 ≤ (1+(n:ℝ)/τ)^n := by positivity
  have hm : M/(H*J*X) ≤ E*(1+Real.log K)^n/L+(K^4)⁻¹ := by
    rw [div_le_iff₀' (by positivity)]
    exact hM
  have hk4 : (K^4)⁻¹ ≤ 1*K^(2*τ)/G^4 := by
    rw [one_mul,inv_eq_one_div,div_le_div_iff₀ (by positivity) hg4,one_mul]
    have h1 : G^4 ≤ K^4 := pow_le_pow_left₀ hg.le hgk 4
    nlinarith [pow_pos hk0 4]
  have hterm : E*(1+Real.log K)^n/L ≤ C*E*(1+(n:ℝ)/τ)^n*K^(2*τ)/G^4 := by
    calc
      E*(1+Real.log K)^n/L = E*(1+Real.log K)^n*(1/L) := by ring
      _ ≤ E*((1+(n:ℝ)/τ)^n*K^τ)*(C*K^τ/G^4) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlog hE) hLinv (by positivity) (by positivity)
      _ = _ := by rw [h2τ]; ring
  have hd := tt_qcs_gain hk ht.le hg ha hb hc hh hj h
  have hfin : (F/X)^4 ≤ D*K^(2*τ)/G^4 := by
    refine hd.trans ?_
    have h1 : (B^4/a^2+B/a)*K^τ/G^4 ≤ (B^4/a^2+B/a)*K^(2*τ)/G^4 := by
      apply div_le_div_of_nonneg_right _ hg4.le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [h2τ]
      exact le_mul_of_one_le_left hτ0.le hτ1
    have h9 : 0 ≤ 2*c^9 := by positivity
    calc
      _ ≤ 2*c^9*((B^4/a^2+B/a)*K^(2*τ)/G^4 +
          (C*E*(1+(n:ℝ)/τ)^n*K^(2*τ)/G^4 + 1*K^(2*τ)/G^4)) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 (hm.trans (add_le_add hterm hk4))) h9
      _ = _ := by unfold D; ring
  refine ⟨hfin,?_⟩
  have hD0 : 0 ≤ D := by unfold D; positivity
  have hD1 : 1 ≤ max 1 D := le_max_left _ _
  have hp : (F/X)^4 ≤ (max 1 D*K^τ/G)^4 := by
    refine hfin.trans ?_
    rw [div_pow,mul_pow]
    apply div_le_div_of_nonneg_right _ hg4.le
    have e : (K^τ)^4 = K^(2*τ)*K^(2*τ) := by rw [h2τ]; ring
    rw [e]
    have hD' : D ≤ (max 1 D)^4 :=
      (le_max_right 1 D).trans (le_self_pow₀ hD1 (by decide))
    calc
      D*K^(2*τ) ≤ (max 1 D)^4*K^(2*τ) := mul_le_mul_of_nonneg_right hD' (by positivity)
      _ ≤ (max 1 D)^4*(K^(2*τ)*K^(2*τ)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h2) (by positivity)
  exact le_of_pow_le_pow_left₀ (by decide)
    (div_nonneg (mul_nonneg (zero_le_one.trans hD1) hτ0.le) hg.le) hp

theorem tt_cost_saving {K T ρ ε τ D Q : ℝ} (hk : 1 ≤ K) (hT : 0 < T) (hr : 0 < ρ)
    (hD : 1 ≤ D) (hq0 : 0 ≤ Q) (hq1 : Q ≤ 1)
    (hq : K^τ < ttLengthGain K T ρ → Q ≤ D*K^τ/ttLengthGain K T ρ) :
    K^(-(1:ℝ)/2+ε)*T*ρ^((3:ℝ)/4)*Q ≤ D*(K^(-(1:ℝ)/3+ε+τ)*T^((1:ℝ)/2)) := by
  have hk0 := zero_lt_one.trans_le hk
  have hG : 0 < ttLengthGain K T ρ := by unfold ttLengthGain; positivity
  have hτ0 : 0 < K^τ := rpow_pos_of_pos hk0 _
  have e1 : K^(-(1:ℝ)/2+ε) = K^(-(1:ℝ)/3+ε)*K^(-(1:ℝ)/6) := by
    rw [← rpow_add hk0]
    congr 1
    ring
  have e2 : T = T^((1:ℝ)/2)*T^((1:ℝ)/2) := by
    rw [← rpow_add hT]
    norm_num
  have hid : K^(-(1:ℝ)/2+ε)*T*ρ^((3:ℝ)/4) =
      K^(-(1:ℝ)/3+ε)*T^((1:ℝ)/2)*ttLengthGain K T ρ := by
    have e3 : K^(-(1:ℝ)/2+ε)*T*ρ^((3:ℝ)/4) =
        K^(-(1:ℝ)/3+ε)*K^(-(1:ℝ)/6)*(T^((1:ℝ)/2)*T^((1:ℝ)/2))*ρ^((3:ℝ)/4) := by
      rw [← e2,← e1]
    rw [e3]
    unfold ttLengthGain
    ring
  have hGQ : ttLengthGain K T ρ*Q ≤ D*K^τ := by
    by_cases hc : K^τ < ttLengthGain K T ρ
    · have h' := hq hc
      rw [le_div_iff₀ hG] at h'
      linarith
    · push_neg at hc
      calc
        ttLengthGain K T ρ*Q ≤ K^τ*1 := mul_le_mul hc hq1 hq0 hτ0.le
        _ ≤ D*K^τ := by rw [mul_one]; exact le_mul_of_one_le_left hτ0.le hD
  rw [hid,rpow_add hk0 (-(1:ℝ)/3+ε) τ]
  calc
    K^(-(1:ℝ)/3+ε)*T^((1:ℝ)/2)*ttLengthGain K T ρ*Q =
        K^(-(1:ℝ)/3+ε)*T^((1:ℝ)/2)*(ttLengthGain K T ρ*Q) := by ring
    _ ≤ K^(-(1:ℝ)/3+ε)*T^((1:ℝ)/2)*(D*K^τ) :=
      mul_le_mul_of_nonneg_left hGQ (by positivity)
    _ = _ := by ring

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem tt_retained_saving (I : FractionalIdeal (𝓞 F)⁰ F) (p : F × F)
    (h : InfinitePlace F → ℕ) (hh : ∀ v, 2 ≤ h v) (T R c τ : ℝ)
    (ht : 1 ≤ T) (hR : 1 ≤ R) (hc : 0 < c) (hc' : c ≤ 1) (htau : 0 < τ)
    (hz : p.1 ∈ groupOf I) (hw : p.2 ∈ groupOf I) (hz0 : p.1 ≠ 0) (hw0 : p.2 ≠ 0)
    (ha : ∀ v, T^(1/(Fintype.card (InfinitePlace F):ℝ))/R ≤ arch IsTotallyReal.isReal (p.1+p.2) v) :
    let k := fun v => 2*(h v:ℝ)
    let K := ∏ v, k v
    let U := fun v => side ((ttSignedIndex p.1).1 v)
    let W := fun v => side ((ttSignedIndex p.2).1 v)
    let m := fun v => min (U v) (W v)
    let r := fun v => m v/max (U v) (W v)
    let ρ := ∏ v, r v
    let G := ttLengthGain K T ρ
    let A := ttActiveSet p
    let B := (4*R)^Fintype.card (InfinitePlace F)
    let C := max B ((c^2)^Fintype.card (InfinitePlace F))⁻¹
    let δ := K^(-τ)
    T ≤ K^((2:ℝ)/3) → ¬ttBadInactive h K p → C^τ⁻¹ ≤ K → K^τ < G →
    ∃ H J : InfinitePlace F → ℝ,
      (∀ v, 0 < H v ∧ H v ≤ c*m v ∧ 0 < J v ∧ J v ≤ c*U v) ∧
      let L := ∏ v ∈ A, max 1 (k v*√(r v)*(H v*J v)/(m v*U v))
      1 < L ∧ L ≤ δ*(∏ v, W v) ∧
      ∀ (c₁ E X M S : ℝ) (n : ℕ), 0 ≤ c₁ → 0 ≤ E → 0 < X →
        (S/X)^4 ≤ 2*c₁^9*(1/(∏ v, H v)^2+1/(∏ v, J v)+M/((∏ v, H v)*(∏ v, J v)*X)) →
        M ≤ (∏ v, H v)*(∏ v, J v)*X*(E*(1+Real.log K)^n/L+(K^4)⁻¹) →
        S/X ≤ max 1 (2*c₁^9*(B^4/(c^Fintype.card (InfinitePlace F))^2+B/c^Fintype.card (InfinitePlace F)+C*E*(1+(n:ℝ)/τ)^n+1))*K^τ/G := by
  intro k K U W m r ρ G A B C δ htu hi hlarge hg
  obtain ⟨_,H,J,hcap,hH,hJ,_,hLs⟩ := tt_choose_lengths I p h hh T R c τ ht hR hc hc' htau
    hz hw hz0 hw0 ha htu hi hlarge hg
  obtain ⟨_,hL1,hLc,hLW⟩ := hLs
  have hk : 1 ≤ K := by
    simpa only [prod_const_one] using prod_le_prod (s:=univ) (f:=fun _ : InfinitePlace F => (1:ℝ))
      (g:=k) (fun _ _ => zero_le_one) (fun v _ => by
        have hv : 2 ≤ (h v:ℝ) := by exact_mod_cast hh v
        change (1:ℝ) ≤ 2*(h v:ℝ)
        linarith)
  have hk0 := zero_lt_one.trans_le hk
  have hg0 := (rpow_pos_of_pos hk0 τ).trans hg
  have hm0 (v) : 0 < m v := lt_min (side_pos _) (side_pos _)
  have hmax0 (v) : 0 < max (U v) (W v) := (side_pos _).trans_le (le_max_left _ _)
  have hr (v) : 0 < r v := div_pos (hm0 v) (hmax0 v)
  have hr1 : ρ ≤ 1 := prod_le_one (fun v _ => (hr v).le)
    (fun v _ => (div_le_one (hmax0 v)).mpr ((min_le_left _ _).trans (le_max_left _ _)))
  have hr0 : 0 < ρ := prod_pos fun v _ => hr v
  have hgk : G ≤ K := by
    have h4 := (le_min_iff.mp (tt_length_gain hk ht htu hr0 hr1).2).1
    have h5 : K^((2:ℝ)/3)*√ρ ≤ K^4 := by
      calc
        K^((2:ℝ)/3)*√ρ ≤ K^(1:ℝ)*1 := mul_le_mul
          (rpow_le_rpow_of_exponent_le hk (by norm_num)) (sqrt_le_one.mpr hr1)
          (sqrt_nonneg _) (by positivity)
        _ = K := by rw [rpow_one,mul_one]
        _ ≤ K^4 := le_self_pow₀ hk (by decide)
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hk0.le (h4.trans h5)
  have hB : 0 < B := by positivity
  have hC : 0 ≤ C := hB.le.trans (le_max_left _ _)
  refine ⟨H,J,hcap,hL1,hLW,?_⟩
  intro c₁ E X M S n hc1 hE hX hcs hM
  exact (tt_saving_fourth n hk htau hg0 hgk (by positivity) hB hc1 hC hE
    (zero_lt_one.trans hL1) hX hH hJ hLc hM hcs).2

end QuadraticTwists.Hilbert.Hecke
