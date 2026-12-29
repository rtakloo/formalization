import HilbertTTLengthMaximum

/-! §27, v1 lines 6311–6322. Split the reduction of each local
product by a common real exponent. Use the target c^d δ G^4 / B,
where T ≤ B M and δ = K^(-τ), so no enlargement of K is required. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Real Finset
set_option maxHeartbeats 800000

theorem tt_length_six {K T ρ : ℝ} (hk : 0 < K) (ht : 0 < T)
    (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    ttLengthGain K T ρ ^ 6 * K ≤ ρ^2 * T^3 := by
  unfold ttLengthGain
  rw [mul_pow,mul_pow,← rpow_mul_natCast hk.le,← rpow_mul_natCast ht.le,
    ← rpow_mul_natCast hr.le,show -(1:ℝ)/6 * ↑(6:ℕ) = -1 by norm_num,
    show (1:ℝ)/2 * ↑(6:ℕ) = ↑(3:ℕ) by norm_num,rpow_natCast T,rpow_neg_one]
  have h : ρ^((3:ℝ)/4 * ↑(6:ℕ)) ≤ ρ^2 := by
    rw [← rpow_natCast ρ 2]
    exact rpow_le_rpow_of_exponent_ge hr hr' (by norm_num)
  calc
    _ = ρ^((3:ℝ)/4 * ↑(6:ℕ)) * T^3 := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

theorem tt_length_product {K T ρ m M U V B L δ : ℝ}
    (hk : 1 ≤ K) (ht : 1 ≤ T) (htu : T ≤ K^((2:ℝ)/3))
    (hr : 0 < ρ) (hr' : ρ ≤ 1) (hB : 1 ≤ B) (hM : T ≤ B*M)
    (hm : m = ρ*M) (hu : m ≤ U) (huv : U*V = m*M)
    (hl : 0 < L) (hl' : L ≤ K) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hg : 1 ≤ ttLengthGain K T ρ) :
    let G := ttLengthGain K T ρ
    G^4 ≤ B*m ∧ G^6*K ≤ B^3*(m*U*V) ∧
    δ*G^6 ≤ B^3*(m*U*(min L (δ*V)/L)) := by
  intro G
  have hk0 := zero_lt_one.trans_le hk
  have ht0 := zero_lt_one.trans_le ht
  have hb := zero_lt_one.trans_le hB
  have hM0 : 0 < M := pos_of_mul_pos_right (ht0.trans_le hM) hb.le
  have hm0 : 0 < m := hm.symm ▸ mul_pos hr hM0
  have hu0 := hm0.trans_le hu
  have h4 : G^4 ≤ B*m := by
    have h := (le_min_iff.mp (tt_length_gain hk ht htu hr hr').2).2
    exact h.trans ((mul_le_mul_of_nonneg_right hM hr.le).trans_eq (by rw [hm]; ring))
  have h6 : G^6*K ≤ B^3*(m*U*V) := by
    refine (tt_length_six hk0 ht0 hr hr').trans ?_
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le hM 3) (sq_nonneg ρ)).trans_eq ?_
    rw [mul_assoc m U V,huv,hm]
    ring
  refine ⟨h4,h6,?_⟩
  rcases le_total L (δ*V) with h|h
  · rw [min_eq_left h,div_self hl.ne',mul_one]
    calc
      _ ≤ G^6 := mul_le_of_le_one_left (by positivity) hd'
      _ ≤ G^8 := pow_le_pow_right₀ hg (by decide)
      _ = G^4*G^4 := by ring
      _ ≤ B*m*(B*U) := mul_le_mul h4
        (h4.trans (mul_le_mul_of_nonneg_left hu hb.le)) (by positivity) (by positivity)
      _ = B^2*(m*U) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (by decide)) (by positivity)
  rw [min_eq_right h,← mul_div_assoc,← mul_div_assoc]
  apply (le_div_iff₀ hl).mpr
  calc
    _ = δ*(G^6*L) := mul_assoc _ _ _
    _ ≤ δ*(B^3*(m*U*V)) := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hl' (by positivity)).trans h6) hd.le
    _ = _ := by ring

variable {ι : Type} [Fintype ι]
local notation "d" => Fintype.card ι

theorem tt_length_interpolate (H J : ℝ → ℝ) {a B δ G : ℝ}
    (ha : 0 < a) (hB : 1 ≤ B) (hd : 0 < δ) (hd' : δ ≤ 1) (hg : 1 ≤ G)
    (hc : Continuous J) (hh : a*G^4 ≤ B*H 0) (hj : a*G^4 ≤ B*J 1)
    (hp : ∀ b, a^2*(δ*G^6) ≤ B^3*(H b*J b)) :
    ∃ b ∈ Set.Icc (0:ℝ) 1, a*G^2 ≤ B^2*H b ∧ a*(δ*G^4) ≤ B*J b ∧
      (b = 0 ∨ B*J b = a*(δ*G^4)) := by
  have hb := zero_lt_one.trans_le hB
  have hg0 := zero_lt_one.trans_le hg
  rcases le_total (a*(δ*G^4)) (B*J 0) with h|h
  · refine ⟨0,⟨le_rfl,zero_le_one⟩,?_,h,Or.inl rfl⟩
    have hh0 : 0 < B*H 0 := lt_of_lt_of_le (by positivity) hh
    calc
      _ ≤ a*G^4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hg (by decide)) ha.le
      _ ≤ B*H 0 := hh
      _ ≤ B*(B*H 0) := le_mul_of_one_le_left hh0.le hB
      _ = _ := by ring
  have hj' : a*(δ*G^4) ≤ B*J 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hd') ha.le).trans hj
  obtain ⟨b,hb',he⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1)
    (continuous_const.mul hc : Continuous (fun x => B*J x)).continuousOn
    (show a*(δ*G^4) ∈ Set.Icc (B*J 0) (B*J 1) from ⟨h,hj'⟩)
  change B*J b = a*(δ*G^4) at he
  refine ⟨b,hb',?_,he.ge,Or.inr he⟩
  refine le_of_mul_le_mul_right ?_ (show 0 < a*(δ*G^4) by positivity)
  calc
    _ = a^2*(δ*G^6) := by ring
    _ ≤ B^3*(H b*J b) := hp b
    _ = B^2*H b*(B*J b) := by ring
    _ = _ := by rw [he]

theorem tt_length_split (m U s : ι → ℝ) (c B δ G : ℝ)
    (hm : ∀ v, 0 < m v) (hu : ∀ v, m v ≤ U v)
    (hs : ∀ v, 0 < s v ∧ s v ≤ 1) (hc : 0 < c) (hB : 1 ≤ B)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hg : 1 ≤ G)
    (h4 : G^4 ≤ B*(∏ v, m v))
    (h6 : δ*G^6 ≤ B^3*((∏ v, m v)*(∏ v, U v)*(∏ v, s v))) :
    ∃ b ∈ Set.Icc (0:ℝ) 1,
      let H := fun v => c*m v*s v^b
      let J := fun v => c*U v*s v^(1-b)
      (∀ v, 0 < H v ∧ H v ≤ c*m v ∧ 0 < J v ∧ J v ≤ c*U v ∧
        H v*J v = c^2*(m v*U v)*s v) ∧
      (∏ v, H v)*(∏ v, J v) = (c^d)^2*((∏ v, m v)*(∏ v, U v)*(∏ v, s v)) ∧
      (c^d)^2*(δ*G^6) ≤ B^3*((∏ v, H v)*(∏ v, J v)) ∧
      c^d*G^2 ≤ B^2*(∏ v, H v) ∧ c^d*(δ*G^4) ≤ B*(∏ v, J v) ∧
      (b = 0 ∨ B*(∏ v, J v) = c^d*(δ*G^4)) := by
  let H := fun b : ℝ => ∏ v, c*m v*s v^b
  let J := fun b : ℝ => ∏ v, c*U v*s v^(1-b)
  have he (b : ℝ) (v : ι) : c*m v*s v^b * (c*U v*s v^(1-b)) =
      c^2*(m v*U v)*s v := by
    rw [mul_mul_mul_comm,← rpow_add (hs v).1,add_sub_cancel, rpow_one]
    ring
  have hp (b : ℝ) : H b*J b = (c^d)^2*((∏ v, m v)*(∏ v, U v)*(∏ v, s v)) := by
    unfold H J
    rw [← prod_mul_distrib]
    simp_rw [he b]
    rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,prod_mul_distrib]
    ring
  have hp' (b : ℝ) : (c^d)^2*(δ*G^6) ≤ B^3*(H b*J b) := by
    rw [hp]
    exact (mul_le_mul_of_nonneg_left h6 (sq_nonneg (c^d))).trans_eq (by ring)
  have hj : Continuous J := by
    unfold J
    exact continuous_finset_prod _ fun v _ => continuous_const.mul
      (continuous_const.rpow (continuous_const.sub continuous_id) (fun _ => Or.inl (hs v).1.ne'))
  have h0 : c^d*G^4 ≤ B*H 0 := by
    simp only [H,rpow_zero,mul_one,prod_mul_distrib,prod_const,card_univ]
    exact (mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ c^d)).trans_eq (by ring)
  have h1 : c^d*G^4 ≤ B*J 1 := by
    simp only [J,sub_self,rpow_zero,mul_one,prod_mul_distrib,prod_const,card_univ]
    refine (mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left
      (prod_le_prod (fun v _ => (hm v).le) (fun v _ => hu v)) (zero_le_one.trans hB)))
      (by positivity : 0 ≤ c^d)).trans_eq ?_
    ring
  obtain ⟨b,hb,hrest⟩ := tt_length_interpolate H J (by positivity) hB hd hd' hg hj h0 h1 hp'
  refine ⟨b,hb,?_,hp b,hp' b,hrest⟩
  intro v
  have hcm := mul_pos hc (hm v)
  have hcu := mul_pos hc ((hm v).trans_le (hu v))
  exact ⟨mul_pos hcm (rpow_pos_of_pos (hs v).1 _),
    mul_le_of_le_one_right hcm.le (rpow_le_one (hs v).1.le (hs v).2 hb.1),
    mul_pos hcu (rpow_pos_of_pos (hs v).1 _),
    mul_le_of_le_one_right hcu.le (rpow_le_one (hs v).1.le (hs v).2 (sub_nonneg.mpr hb.2)),he b v⟩

end QuadraticTwists.Hilbert.Hecke
