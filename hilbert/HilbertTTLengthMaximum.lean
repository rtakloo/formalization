import HilbertTTInactiveSum

/-! §27, v1 lines 6275–6306. Maximum shift lengths on a retained
signed box. Only the product of the weights must grow. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Oscillation Boxes Real
open scoped Classical
set_option maxHeartbeats 600000

def ttLengthGain (K T ρ : ℝ) := K^(-(1:ℝ)/6) * T^((1:ℝ)/2) * ρ^((3:ℝ)/4)

theorem tt_length_gain {K T ρ : ℝ} (hk : 1 ≤ K) (ht : 1 ≤ T)
    (htu : T ≤ K^((2:ℝ)/3)) (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    let G := ttLengthGain K T ρ
    G^4 = K^(-(2:ℝ)/3) * T^2 * ρ^3 ∧
    G^4 ≤ min (K^((2:ℝ)/3)*√ρ) (T*ρ) := by
  intro G
  have hk0 := zero_lt_one.trans_le hk
  have ht0 := zero_lt_one.trans_le ht
  have he : G^4 = K^(-(2:ℝ)/3) * T^2 * ρ^3 := by
    unfold G ttLengthGain
    rw [mul_pow,mul_pow,← rpow_mul_natCast hk0.le,← rpow_mul_natCast ht0.le,
      ← rpow_mul_natCast hr.le]
    norm_num
    left
    exact_mod_cast Real.rpow_natCast ρ 3
  have hb : K^(-(2:ℝ)/3)*T^2 ≤ T := by
    rw [neg_div,rpow_neg hk0.le,sq,← mul_assoc]
    exact mul_le_of_le_one_left ht0.le ((inv_mul_le_iff₀ (by positivity)).mpr (by simpa))
  have hρ : ρ^3 ≤ ρ := pow_le_of_le_one hr.le hr' (by decide)
  refine ⟨he,?_⟩
  rw [he]
  exact le_min (mul_le_mul (hb.trans htu) (hρ.trans (le_sqrt_of_sq_le
    (pow_le_of_le_one hr.le hr' (by decide)))) (by positivity) (by positivity))
    (mul_le_mul hb hρ (by positivity) ht0.le)

section Products
variable {ι : Type} [Fintype ι]
local notation "n" => Fintype.card ι

def ttLengthMax (A : Finset ι) (k r : ι → ℝ) (c : ℝ) :=
  ∏ v ∈ A, max 1 (c^2 * (k v * √(r v)))

theorem tt_length_maximum [Nonempty ι] (A : Finset ι) (k r : ι → ℝ)
    (hk : ∀ v, 1 ≤ k v) (hr : ∀ v, 0 < r v) (hr' : ∀ v, r v ≤ 1)
    (c : ℝ) (hc : 0 < c) (hc' : c ≤ 1)
    (hi : ∀ v ∉ A, k v * √(r v) ≤ (∏ w, k w)^(1/(10*(n:ℝ)):ℝ)) :
    let K := ∏ v, k v
    let ρ := ∏ v, r v
    (c^2)^n * (K^((9:ℝ)/10)*√ρ) ≤ ttLengthMax A k r c ∧
      ttLengthMax A k r c ≤ K := by
  intro K ρ
  have hk1 : 1 ≤ K := by
    simpa only [prod_const_one] using prod_le_prod (s:=univ) (f:=fun _ : ι => (1:ℝ))
      (g:=k) (fun _ _ => zero_le_one) (fun v _ => hk v)
  have hk0 := zero_lt_one.trans_le hk1
  have hρ : 0 < ρ := prod_pos fun v _ => hr v
  have hroot : (∏ v, √(r v)) = √ρ := by
    apply (sq_eq_sq₀ (prod_nonneg fun _ _ => sqrt_nonneg _) (sqrt_nonneg _)).mp
    rw [← prod_pow,sq_sqrt hρ.le]
    exact prod_congr rfl fun v _ => sq_sqrt (hr v).le
  let L := fun v => if v ∈ A then max 1 (c^2 * (k v * √(r v))) else 1
  have he : (∏ v, L v) = ttLengthMax A k r c := by
    unfold L ttLengthMax
    rw [← prod_filter]
    simp
  have hc2 : c^2 ≤ 1 := pow_le_one₀ hc.le hc'
  have hp (v) : 0 < k v * √(r v) := mul_pos (zero_lt_one.trans_le (hk v)) (sqrt_pos.mpr (hr v))
  have hL (v) : 1 ≤ L v := by unfold L; split; exact le_max_left _ _; exact le_rfl
  let X := K^(1/(10*(n:ℝ)):ℝ)
  have hx : 1 ≤ X := one_le_rpow hk1 (by positivity)
  have hn : (n:ℝ) ≠ 0 := by positivity
  have hx' : X^n = K^((1:ℝ)/10) := by
    unfold X
    rw [← rpow_mul_natCast hk0.le,show 1/(10*(n:ℝ))*n = 1/10 by field_simp; ring]
  rw [← he]
  constructor
  · have h : ∀ v, c^2 * (k v * √(r v)) ≤ X * L v := by
      intro v
      by_cases hv : v ∈ A
      · refine le_trans ?_ (le_mul_of_one_le_left (zero_le_one.trans (hL v)) hx)
        simp [L,hv]
      exact (mul_le_of_le_one_left (hp v).le hc2).trans ((hi v hv).trans
        (le_mul_of_one_le_right (zero_le_one.trans hx) (hL v)))
    have hh := prod_le_prod (s:=univ) (fun v _ => mul_nonneg (sq_nonneg c) (hp v).le)
      (fun v _ => h v)
    rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,hroot,
      prod_mul_distrib,prod_const,card_univ,hx'] at hh
    refine le_of_mul_le_mul_left ?_ (show 0 < K^((1:ℝ)/10) by positivity)
    convert hh using 1
    rw [mul_left_comm,← mul_assoc (K^((1:ℝ)/10)),← rpow_add hk0]
    norm_num [K]
  · apply prod_le_prod (fun v _ => zero_le_one.trans (hL v))
    intro v _
    unfold L
    split
    · exact max_le (hk v) ((mul_le_of_le_one_left (hp v).le hc2).trans
        (mul_le_of_le_one_right (zero_le_one.trans (hk v)) (sqrt_le_one.mpr (hr' v))))
    exact hk v

end Products

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "d" => Fintype.card (InfinitePlace F)

def ttActiveSet (p : F × F) :=
  univ.filter fun v : V => (ttSignedIndex p.1).2 v = true ∧ (ttSignedIndex p.2).2 v = true

theorem tt_length_retained (p : F × F) (h : V → ℕ) (hh : ∀ v, 2 ≤ h v)
    (T H c : ℝ) (ht : 1 ≤ T) (hH : 1 ≤ H) (hc : 0 < c) (hc' : c ≤ 1) :
    let k := fun v => 2*(h v:ℝ)
    let K := ∏ v, k v
    let U := fun v => side ((ttSignedIndex p.1).1 v)
    let W := fun v => side ((ttSignedIndex p.2).1 v)
    let m := ∏ v, min (U v) (W v)
    let r := fun v => min (U v) (W v)/max (U v) (W v)
    let ρ := ∏ v, r v
    let G := ttLengthGain K T ρ
    let A := ttActiveSet p
    let L := ttLengthMax A k r c
    T ≤ K^((2:ℝ)/3) → ¬ttBadInactive h K p →
    (∀ v, T^(1/(d:ℝ)) ≤ 4*H*max (U v) (W v)) →
    (c^2)^d * (K^((9:ℝ)/10)*√ρ) ≤ L ∧ L ≤ K ∧
    G^4 ≤ min (K^((2:ℝ)/3)*√ρ) (T*ρ) ∧ (c^2)^d * G^4 ≤ L ∧
    G^4 ≤ (4*H)^d * m ∧ m ≤ min (∏ v, U v) (∏ v, W v) ∧
    (1 < G → A.Nonempty) := by
  intro k K U W m r ρ G A L htu hi hl
  have hk (v) : 1 ≤ k v := by
    have hv : 2 ≤ (h v:ℝ) := by exact_mod_cast hh v
    unfold k
    linarith
  have hk1 : 1 ≤ K := by
    simpa only [prod_const_one] using prod_le_prod (s:=univ) (f:=fun _ : V => (1:ℝ))
      (g:=k) (fun _ _ => zero_le_one) (fun v _ => hk v)
  have hu (v) : 0 < U v := side_pos _
  have hw (v) : 0 < W v := side_pos _
  have hm (v) := lt_min (hu v) (hw v)
  have hM (v) := (hu v).trans_le (le_max_left (U v) (W v))
  have hr (v) : 0 < r v := div_pos (hm v) (hM v)
  have hr' (v) : r v ≤ 1 := (div_le_one (hM v)).mpr
    ((min_le_left _ _).trans (le_max_left _ _))
  have hρ : 0 < ρ := prod_pos fun v _ => hr v
  have hρ' : ρ ≤ 1 := prod_le_one (fun v _ => (hr v).le) (fun v _ => hr' v)
  have hcut (v) (hv : v ∉ A) : k v * √(r v) ≤ K^(1/(10*(d:ℝ)):ℝ) := by
    by_contra! hn
    exact hi ⟨v,fun h => hv (mem_filter.mpr ⟨mem_univ v,h⟩),hn⟩
  obtain ⟨h1,h2⟩ := tt_length_maximum A k r hk hr hr' c hc hc' hcut
  have h3 := (tt_length_gain hk1 ht htu hρ hρ').2
  have h4 : G^4 ≤ K^((9:ℝ)/10)*√ρ :=
    (le_min_iff.mp h3).1.trans (mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_exponent_le hk1 (by norm_num)) (sqrt_nonneg _))
  refine ⟨h1,h2,h3,(mul_le_mul_of_nonneg_left h4 (by positivity)).trans h1,?_,?_,?_⟩
  · have hD : 1 ≤ ttBoxStretch T U W := by
      unfold ttBoxStretch
      simpa only [prod_const_one] using prod_le_prod (s:=univ) (f:=fun _ : V => (1:ℝ))
        (g:=fun v => max 1 (max (U v) (W v) / T^(1/(d:ℝ))))
        (fun _ _ => zero_le_one) (fun _ _ => le_max_left _ _)
    have hbound := (le_mul_of_one_le_right (zero_le_one.trans ht) hD).trans
      (tt_stretch_bounds T H U W ht hH hM hl).2
    have hprod : ρ * (∏ v, max (U v) (W v)) = m := by
      unfold ρ r
      rw [prod_div_distrib,div_mul_cancel₀ _ (prod_pos (fun v _ => hM v)).ne']
    refine (le_min_iff.mp h3).2.trans ((mul_le_mul_of_nonneg_right hbound hρ.le).trans_eq ?_)
    rw [mul_assoc,mul_comm _ ρ,hprod]
  · exact le_min (prod_le_prod (fun v _ => (hm v).le) (fun _ _ => min_le_left _ _))
      (prod_le_prod (fun v _ => (hm v).le) (fun _ _ => min_le_right _ _))
  · intro hg
    rcases A.eq_empty_or_nonempty with he|he
    · exfalso
      have h5 := (tt_length_maximum A k r hk hr hr' 1 zero_lt_one le_rfl hcut).1
      simp only [he,ttLengthMax,prod_empty,one_pow,one_mul] at h5
      exact (not_lt_of_ge (h4.trans h5)) (one_lt_pow₀ hg (by decide))
    exact he

end QuadraticTwists.Hilbert.Hecke
