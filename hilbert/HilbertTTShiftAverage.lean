import HilbertTTActualBandwidth
import HilbertTTBoxCounting

/-! §27, v1 lines 6436–6450. The average of the reciprocal bandwidths
over nonzero pairs of shifts. Dyadic classes of the coordinates, norm
separation and the lattice count give HJ/L with one logarithm for each
coordinate of each shift. No coordinate of a nonzero shift vanishes. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Real Finset Oscillation
open scoped Classical nonZeroDivisors
set_option maxHeartbeats 1000000

theorem tt_dyadic_reciprocal {α ι : Type} [Fintype ι] (R : Finset α) (f : α → ι → ℝ)
    (H : ι → ℝ) (c : ℝ) (hc : 0 ≤ c) (hH : ∀ v, 0 < H v)
    (hf : ∀ x ∈ R, ∀ v, 0 < f x v ∧ f x v ≤ H v)
    (hcount : ∀ l : ι → ℝ, (∀ v, 0 < l v) →
      ((R.filter fun x => ∀ v, f x v ≤ l v).card:ℝ) ≤ c*∏ v, l v) :
    ∑ x ∈ R, ∏ v, H v/f x v ≤ c*2^Fintype.card ι*(∏ v, H v) *
      (1+Real.logb 2 (max 1 (c*∏ v, H v)))^Fintype.card ι := by
  have hP1 : 1 ≤ max 1 (c*∏ v, H v) := le_max_left _ _
  have hHp : 0 < ∏ v, H v := prod_pos fun v _ => hH v
  let E := ⌊Real.logb 2 (max 1 (c*∏ v, H v))⌋₊
  let e : α → ι → ℕ := fun x v => ⌊Real.logb 2 (H v/f x v)⌋₊
  have ht1 : ∀ x ∈ R, ∀ v, 1 ≤ H v/f x v :=
    fun x hx v => (one_le_div (hf x hx v).1).mpr (hf x hx v).2
  have htP : ∀ x ∈ R, ∀ v, H v/f x v ≤ max 1 (c*∏ v, H v) := by
    intro x hx v
    have h1 : (1:ℝ) ≤ c*∏ u, f x u := by
      refine le_trans ?_ (hcount (f x) (fun u => (hf x hx u).1))
      have hm : x ∈ R.filter fun y => ∀ u, f y u ≤ f x u :=
        mem_filter.mpr ⟨hx,fun u => le_rfl⟩
      exact Nat.one_le_cast.mpr (card_pos.mpr ⟨x,hm⟩)
    rw [← mul_prod_erase univ (f x) (mem_univ v)] at h1
    have h2 : ∏ u ∈ univ.erase v, f x u ≤ ∏ u ∈ univ.erase v, H u :=
      prod_le_prod (fun u _ => (hf x hx u).1.le) (fun u _ => (hf x hx u).2)
    have h3 : (∏ u, H u) = H v * ∏ u ∈ univ.erase v, H u :=
      (mul_prod_erase univ H (mem_univ v)).symm
    refine le_trans ?_ (le_max_right _ _)
    rw [div_le_iff₀ (hf x hx v).1,h3]
    have h4 : 1 ≤ c*(f x v*∏ u ∈ univ.erase v, H u) :=
      h1.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h2 (hf x hx v).1.le) hc)
    calc
      H v = H v*1 := (mul_one _).symm
      _ ≤ H v*(c*(f x v*∏ u ∈ univ.erase v, H u)) :=
        mul_le_mul_of_nonneg_left h4 (hH v).le
      _ = _ := by ring
  have hpow : ∀ x ∈ R, ∀ v, (2:ℝ)^(e x v) ≤ H v/f x v ∧ H v/f x v < 2^(e x v+1) := by
    intro x hx v
    have h1 := ht1 x hx v
    have h0 : 0 < H v/f x v := zero_lt_one.trans_le h1
    have hy := Real.logb_nonneg one_lt_two h1
    have he := Real.rpow_logb zero_lt_two (by norm_num) h0
    constructor
    · calc
        (2:ℝ)^(e x v) = (2:ℝ)^((e x v:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ 2^(Real.logb 2 (H v/f x v)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.floor_le hy)
        _ = _ := he
    · calc
        H v/f x v = 2^(Real.logb 2 (H v/f x v)) := he.symm
        _ < (2:ℝ)^(((e x v+1:ℕ)):ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two
            (by push_cast; exact Nat.lt_floor_add_one _)
        _ = _ := Real.rpow_natCast _ _
  have hmap : ∀ x ∈ R, e x ∈ Fintype.piFinset fun _ : ι => range (E+1) := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro v
    rw [mem_range,Nat.lt_succ_iff]
    exact Nat.floor_le_floor (Real.logb_le_logb_of_le one_lt_two
      (zero_lt_one.trans_le (ht1 x hx v)) (htP x hx v))
  rw [← sum_fiberwise_of_maps_to hmap]
  have hfib : ∀ ε ∈ Fintype.piFinset fun _ : ι => range (E+1),
      ∑ x ∈ R.filter (fun x => e x = ε), ∏ v, H v/f x v ≤
        c*2^Fintype.card ι*∏ v, H v := by
    intro ε _
    have h1 : ∀ x ∈ R.filter (fun x => e x = ε),
        ∏ v, H v/f x v ≤ ∏ v, (2:ℝ)^(ε v+1) := by
      intro x hx
      obtain ⟨hx',he'⟩ := mem_filter.mp hx
      subst he'
      exact prod_le_prod (fun v _ => (zero_le_one.trans (ht1 x hx' v)))
        (fun v _ => (hpow x hx' v).2.le)
    have h2 : ((R.filter (fun x => e x = ε)).card:ℝ) ≤ c*∏ v, H v/2^(ε v) := by
      refine le_trans ?_ (hcount (fun v => H v/2^(ε v))
        (fun v => div_pos (hH v) (by positivity)))
      refine Nat.cast_le.mpr (card_le_card ?_)
      intro x hx
      obtain ⟨hx',he'⟩ := mem_filter.mp hx
      subst he'
      refine mem_filter.mpr ⟨hx',fun v => ?_⟩
      rw [le_div_iff₀ (by positivity)]
      have h' := (hpow x hx' v).1
      rw [le_div_iff₀ (hf x hx' v).1] at h'
      linarith
    calc
      _ ≤ (R.filter (fun x => e x = ε)).card • ∏ v, (2:ℝ)^(ε v+1) :=
        sum_le_card_nsmul _ _ _ h1
      _ = ((R.filter (fun x => e x = ε)).card:ℝ) * ∏ v, (2:ℝ)^(ε v+1) :=
        nsmul_eq_mul _ _
      _ ≤ (c*∏ v, H v/2^(ε v)) * ∏ v, (2:ℝ)^(ε v+1) :=
        mul_le_mul_of_nonneg_right h2 (prod_nonneg fun v _ => by positivity)
      _ = c*∏ v, (2*H v) := by
        rw [mul_assoc,← prod_mul_distrib]
        congr 1
        refine prod_congr rfl fun v _ => ?_
        rw [pow_succ,← mul_assoc,div_mul_cancel₀ _ (by positivity : (2:ℝ)^(ε v) ≠ 0),mul_comm]
      _ = _ := by rw [prod_mul_distrib,prod_const,card_univ]; ring
  refine (sum_le_sum hfib).trans ?_
  rw [sum_const,Fintype.card_piFinset,nsmul_eq_mul]
  simp only [card_range,prod_const,card_univ]
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg hc (by positivity)) hHp.le)
  push_cast
  apply pow_le_pow_left₀ (by positivity)
  rw [add_comm]
  exact add_le_add_left (Nat.floor_le (Real.logb_nonneg one_lt_two hP1)) 1

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem tt_reciprocal_box (I : FractionalIdeal (𝓞 F)⁰ F) :
    ∃ c : ℝ, 0 < c ∧ ∀ (H : InfinitePlace F → ℝ) (R : Finset F), (∀ v, 0 < H v) →
    (∀ x ∈ R, x ∈ groupOf I ∧ x ≠ 0 ∧ ∀ v, |arch IsTotallyReal.isReal x v| ≤ H v) →
    ∑ x ∈ R, ∏ v, H v/|arch IsTotallyReal.isReal x v| ≤
      c*2^Fintype.card (InfinitePlace F)*(∏ v, H v) *
      (1+Real.logb 2 (max 1 (c*∏ v, H v)))^Fintype.card (InfinitePlace F) := by
  obtain ⟨c,hc,h⟩ := tt_lattice_symmetric I
  refine ⟨c,hc,?_⟩
  intro H R hH hR
  refine tt_dyadic_reciprocal R (fun x v => |arch IsTotallyReal.isReal x v|) H c hc.le hH
    (fun x hx v => ⟨abs_pos.mpr ((map_ne_zero (InfinitePlace.embedding_of_isReal
      (IsTotallyReal.isReal v))).mpr (hR x hx).2.1),(hR x hx).2.2 v⟩) ?_
  intro l hl
  obtain ⟨s,hs,hn⟩ := h l (fun v => (hl v).le)
  have h0 : (0:F) ∈ s := (hs 0).mpr ⟨(groupOf I).zero_mem,fun v => by
    simpa [arch] using (hl v).le⟩
  have hsub : R.filter (fun x => ∀ v, |arch IsTotallyReal.isReal x v| ≤ l v) ⊆ s.erase 0 := by
    intro x hx
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨(hR x hx).2.1,(hs x).mpr ⟨(hR x hx).1,hb⟩⟩
  have hcard : ((s.erase 0).card:ℝ) = s.card - 1 := by
    rw [card_erase_of_mem h0,Nat.cast_sub (card_pos.mpr ⟨0,h0⟩),Nat.cast_one]
  have hle := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hsub)
  linarith

theorem tt_bandwidth_reciprocal (A : Finset (InfinitePlace F))
    (k U W H J : InfinitePlace F → ℝ) (h j : F)
    (hu : ∀ v, 0 < U v) (hw : ∀ v, 0 < W v)
    (hh : ∀ v, |arch IsTotallyReal.isReal h v| ≤ H v)
    (hj : ∀ v, |arch IsTotallyReal.isReal j v| ≤ J v) (hh0 : h ≠ 0) (hj0 : j ≠ 0) :
    (∏ v, max 1 (ttActualEll A k U W h j v))⁻¹ ≤
      (∏ v, H v/|arch IsTotallyReal.isReal h v|) *
      (∏ v, J v/|arch IsTotallyReal.isReal j v|) /
      ∏ v ∈ A, max 1 (k v*√(min (U v) (W v)/max (U v) (W v))*(H v*J v)/
        (min (U v) (W v)*U v)) := by
  have hha (v : InfinitePlace F) : 0 < |arch IsTotallyReal.isReal h v| :=
    abs_pos.mpr ((map_ne_zero (InfinitePlace.embedding_of_isReal
      (IsTotallyReal.isReal v))).mpr hh0)
  have hja (v : InfinitePlace F) : 0 < |arch IsTotallyReal.isReal j v| :=
    abs_pos.mpr ((map_ne_zero (InfinitePlace.embedding_of_isReal
      (IsTotallyReal.isReal v))).mpr hj0)
  have hs (v : InfinitePlace F) : 1 ≤ H v/|arch IsTotallyReal.isReal h v| *
      (J v/|arch IsTotallyReal.isReal j v|) :=
    one_le_mul_of_one_le_of_one_le ((one_le_div (hha v)).mpr (hh v))
      ((one_le_div (hja v)).mpr (hj v))
  have hL : 0 < ∏ v ∈ A, max 1 (k v*√(min (U v) (W v)/max (U v) (W v))*(H v*J v)/
      (min (U v) (W v)*U v)) := prod_pos fun v _ => zero_lt_one.trans_le (le_max_left _ _)
  have hE : 0 < ∏ v, max 1 (ttActualEll A k U W h j v) :=
    prod_pos fun v _ => zero_lt_one.trans_le (le_max_left _ _)
  rw [inv_eq_one_div,div_le_div_iff₀ hE hL,one_mul,← prod_mul_distrib,← prod_mul_distrib]
  refine le_trans (b:=∏ v ∈ A, H v/|arch IsTotallyReal.isReal h v| *
      (J v/|arch IsTotallyReal.isReal j v|) * max 1 (ttActualEll A k U W h j v)) ?_ ?_
  · refine prod_le_prod (fun v _ => zero_le_one.trans (le_max_left _ _)) fun v hv => ?_
    rw [ttActualEll,if_pos hv,ttEll]
    have hD : 0 < min (U v) (W v)*U v := mul_pos (lt_min (hu v) (hw v)) (hu v)
    have e : k v*√(min (U v) (W v)/max (U v) (W v))*(H v*J v)/(min (U v) (W v)*U v) =
        H v/|arch IsTotallyReal.isReal h v| * (J v/|arch IsTotallyReal.isReal j v|) *
        (k v*√(min (U v) (W v)/max (U v) (W v)) *
          |arch IsTotallyReal.isReal h v*arch IsTotallyReal.isReal j v| /
          (min (U v) (W v)*U v)) := by
      rw [abs_mul]
      have h1 := (hha v).ne'
      have h2 := (hja v).ne'
      field_simp
      ring
    refine max_le ((hs v).trans (le_mul_of_one_le_right (zero_le_one.trans (hs v))
      (le_max_left _ _))) ?_
    rw [e]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans (hs v))
  · have hsd := prod_le_prod (s:=univ \ A) (f:=fun _ : InfinitePlace F => (1:ℝ))
      (g:=fun v => H v/|arch IsTotallyReal.isReal h v| *
        (J v/|arch IsTotallyReal.isReal j v|) * max 1 (ttActualEll A k U W h j v))
      (fun _ _ => zero_le_one)
      (fun v _ => one_le_mul_of_one_le_of_one_le (hs v) (le_max_left _ _))
    rw [prod_const_one] at hsd
    rw [← prod_sdiff (subset_univ A)]
    exact le_mul_of_one_le_left (prod_nonneg fun v _ => mul_nonneg
      (zero_le_one.trans (hs v)) (zero_le_one.trans (le_max_left _ _))) hsd

theorem tt_qaverage (I : FractionalIdeal (𝓞 F)⁰ F) :
    ∃ c : ℝ, 0 < c ∧ ∀ (A : Finset (InfinitePlace F))
    (k U W H J : InfinitePlace F → ℝ) (R Q : Finset F),
    (∀ v, 0 < U v) → (∀ v, 0 < W v) → (∀ v, 0 < H v) → (∀ v, 0 < J v) →
    (∀ x ∈ R, x ∈ groupOf I ∧ ∀ v, |arch IsTotallyReal.isReal x v| ≤ H v) →
    (∀ x ∈ Q, x ∈ groupOf I ∧ ∀ v, |arch IsTotallyReal.isReal x v| ≤ J v) →
    let L := ∏ v ∈ A, max 1 (k v*√(min (U v) (W v)/max (U v) (W v))*(H v*J v)/
      (min (U v) (W v)*U v))
    ∑ h ∈ R.erase 0, ∑ j ∈ Q.erase 0, (∏ v, max 1 (ttActualEll A k U W h j v))⁻¹ ≤
      c^2*4^Fintype.card (InfinitePlace F)*((∏ v, H v)*(∏ v, J v)/L) *
      ((1+Real.logb 2 (max 1 (c*∏ v, H v)))*(1+Real.logb 2 (max 1 (c*∏ v, J v)))) ^
        Fintype.card (InfinitePlace F) := by
  obtain ⟨c,hc,hrec⟩ := tt_reciprocal_box I
  refine ⟨c,hc,?_⟩
  intro A k U W H J R Q hu hw hH hJ hR hQ L
  have hR' : ∀ x ∈ R.erase 0, x ∈ groupOf I ∧ x ≠ 0 ∧
      ∀ v, |arch IsTotallyReal.isReal x v| ≤ H v := fun x hx =>
    ⟨(hR x (mem_of_mem_erase hx)).1,ne_of_mem_erase hx,(hR x (mem_of_mem_erase hx)).2⟩
  have hQ' : ∀ x ∈ Q.erase 0, x ∈ groupOf I ∧ x ≠ 0 ∧
      ∀ v, |arch IsTotallyReal.isReal x v| ≤ J v := fun x hx =>
    ⟨(hQ x (mem_of_mem_erase hx)).1,ne_of_mem_erase hx,(hQ x (mem_of_mem_erase hx)).2⟩
  have h1 := hrec H (R.erase 0) hH hR'
  have h2 := hrec J (Q.erase 0) hJ hQ'
  have hL : 0 < L := prod_pos fun v _ => zero_lt_one.trans_le (le_max_left _ _)
  have n1 : 0 ≤ ∑ x ∈ R.erase 0, ∏ v, H v/|arch IsTotallyReal.isReal x v| :=
    sum_nonneg fun x _ => prod_nonneg fun v _ => div_nonneg (hH v).le (abs_nonneg _)
  have n2 : 0 ≤ ∑ x ∈ Q.erase 0, ∏ v, J v/|arch IsTotallyReal.isReal x v| :=
    sum_nonneg fun x _ => prod_nonneg fun v _ => div_nonneg (hJ v).le (abs_nonneg _)
  have e4 : (4:ℝ)^Fintype.card (InfinitePlace F) =
      2^Fintype.card (InfinitePlace F)*2^Fintype.card (InfinitePlace F) := by
    rw [← mul_pow]
    norm_num
  calc
    _ ≤ ∑ h ∈ R.erase 0, ∑ j ∈ Q.erase 0,
        (∏ v, H v/|arch IsTotallyReal.isReal h v|) *
        (∏ v, J v/|arch IsTotallyReal.isReal j v|)/L :=
      sum_le_sum fun h hh => sum_le_sum fun j hj =>
        tt_bandwidth_reciprocal A k U W H J h j hu hw (hR' h hh).2.2 (hQ' j hj).2.2
          (hR' h hh).2.1 (hQ' j hj).2.1
    _ = (∑ h ∈ R.erase 0, ∏ v, H v/|arch IsTotallyReal.isReal h v|) *
        (∑ j ∈ Q.erase 0, ∏ v, J v/|arch IsTotallyReal.isReal j v|)/L := by
      rw [sum_mul_sum,sum_div]
      refine sum_congr rfl fun h _ => ?_
      rw [sum_div]
    _ ≤ (c*2^Fintype.card (InfinitePlace F)*(∏ v, H v) *
          (1+Real.logb 2 (max 1 (c*∏ v, H v)))^Fintype.card (InfinitePlace F)) *
        (c*2^Fintype.card (InfinitePlace F)*(∏ v, J v) *
          (1+Real.logb 2 (max 1 (c*∏ v, J v)))^Fintype.card (InfinitePlace F))/L :=
      div_le_div_of_nonneg_right (mul_le_mul h1 h2 n2 (n1.trans h1)) hL.le
    _ = _ := by rw [mul_pow,e4]; ring

end QuadraticTwists.Hilbert.Hecke
