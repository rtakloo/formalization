import HilbertAbsoluteWW
import HilbertTTShiftMassAverage
import HilbertTTBoxSaving
import HilbertTTBoxCost

/-! §26, lines 5829–5841. Count in the varying inverse ideal directly
by product separation, retaining the denominator norm explicitly. This
bounds both reciprocal sums without choosing generators of principal ideals. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Oscillation FractionalIdeal Real Boxes
open scoped Classical nonZeroDivisors
set_option maxHeartbeats 1600000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "a₀" => arch IsTotallyReal.isReal
local notation "d" => Fintype.card (InfinitePlace F)
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
local notation "N" => Ideal.absNorm

theorem tt_inverse_floor (L : Ideal (𝓞 F)) (hl : L ≠ 0)
    (x : F) (hx : x ≠ 0) (hm : x ∈ groupOf ((1:J)/(L:J))) :
    1/(N L:ℝ) ≤ ∏ v : V, |a₀ x v| := by
  have hL : (L:J) ≠ 0 := coeIdeal_ne_zero.mpr hl
  let Z := spanSingleton (𝓞 F)⁰ x
  have hZ : Z ≠ 0 := spanSingleton_ne_zero_iff.mpr hx
  have h1 : Z * (L:J) ≤ 1 := (le_div_iff_mul_le hL).mp (spanSingleton_le_iff_mem.mpr hm)
  obtain ⟨I,hI⟩ := le_one_iff_exists_coeIdeal.mp h1
  have hi : I ≠ 0 := coeIdeal_ne_zero.mp (hI.symm ▸ mul_ne_zero hZ hL)
  have hn := congrArg (FractionalIdeal.absNorm : J →*₀ ℚ) hI
  rw [coeIdeal_absNorm,map_mul,coeIdeal_absNorm,show Z = _ from rfl,
    FractionalIdeal.absNorm_span_singleton] at hn
  have hn' := congrArg (fun x : ℚ => (x:ℝ)) hn
  simp only [Rat.cast_natCast,Rat.cast_mul] at hn'
  have hp : 0 < (N L:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hl))
  rw [div_le_iff₀ hp,arch_norm,← hn']
  exact Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hi))

theorem tt_inverse_count (L : Ideal (𝓞 F)) (hl : L ≠ 0) (s : Finset F)
    (hs : ∀ x ∈ s, x ∈ groupOf ((1:J)/(L:J)) ∧ x ≠ 0)
    (l : V → ℝ) (h : ∀ v, 0 < l v) :
    ((s.filter fun x => ∀ v, |a₀ x v| ≤ l v).card:ℝ) ≤
      2^d*(N L:ℝ)*∏ v, l v := by
  let r := s.filter fun x => ∀ v, |a₀ x v| ≤ l v
  have hp : 0 < (N L:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hl))
  have hz : (0:F) ∉ r := fun h' => (hs 0 (mem_filter.mp h').1).2 rfl
  have hr (x : F) (hx : x ∈ insert 0 r) :
      x ∈ groupOf ((1:J)/(L:J)) ∧ ∀ v, |a₀ x v| ≤ l v := by
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨(groupOf _).zero_mem,fun v => by simpa [arch] using (h v).le⟩
    exact ⟨(hs x (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
  have hb := Boxes.count (insert 0 r) a₀ (fun v => -l v) (fun v => 2*l v)
    (Classical.arbitrary V) (by positivity : 0 < 1/(N L:ℝ))
    (fun v => by have := h v; positivity)
    (fun x hx v => by
      rw [show -l v + 2*l v = l v by ring]
      exact abs_le.mp ((hr x hx).2 v))
    (fun x hx y hy hxy => by
      have ht := tt_inverse_floor L hl (x-y) (sub_ne_zero.mpr hxy)
        ((groupOf _).sub_mem (hr x hx).1 (hr y hy).1)
      simpa only [arch,map_sub] using ht)
  rw [card_insert_of_not_mem hz,prod_mul_distrib,prod_const,card_univ] at hb
  have hn : 0 < ∏ v, l v := prod_pos fun v _ => h v
  refine (Nat.cast_le (α:=ℝ) |>.mpr (Nat.le_of_succ_le_succ hb)).trans
    ((Nat.floor_le (by positivity)).trans_eq ?_)
  field_simp
  ring

theorem tt_inverse_reciprocal (L : Ideal (𝓞 F)) (hl : L ≠ 0)
    (H : V → ℝ) (hH : ∀ v, 0 < H v) (s : Finset F)
    (hs : ∀ x ∈ s, x ∈ groupOf ((1:J)/(L:J)) ∧ x ≠ 0 ∧ ∀ v, |a₀ x v| ≤ H v) :
    (∑ x ∈ s, 1/(∏ v, |a₀ x v|)) ≤
      2^d*(N L:ℝ)*2^d*(1+logb 2 (max 1 (2^d*(N L:ℝ)*∏ v, H v)))^d := by
  have hb := tt_dyadic_reciprocal s (fun x v => |a₀ x v|) H (2^d*(N L:ℝ))
    (by positivity) hH (fun x hx v => ⟨abs_pos.mpr ((map_ne_zero
      (InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal v))).mpr (hs x hx).2.1),
      (hs x hx).2.2 v⟩)
    (tt_inverse_count L hl s (fun x hx => ⟨(hs x hx).1,(hs x hx).2.1⟩))
  apply le_of_mul_le_mul_right _ (prod_pos fun v (_ : v ∈ univ) => hH v)
  rw [sum_mul,mul_right_comm _ _ (∏ v, H v)]
  refine le_trans (sum_le_sum fun x _ => le_of_eq ?_) hb
  rw [prod_div_distrib,one_div,mul_comm,div_eq_mul_inv]

theorem tt_inverse_pair (L : Ideal (𝓞 F)) (hl : L ≠ 0)
    (H : V → ℝ) (hH : ∀ v, 0 < H v) (s : Finset F)
    (hs : ∀ x ∈ s, ∀ u ∈ ({x,1+x} : Set F),
      u ∈ groupOf ((1:J)/(L:J)) ∧ u ≠ 0 ∧ ∀ v, |a₀ u v| ≤ H v) :
    (∑ x ∈ s, 1/√(∏ v, |a₀ (x*(1+x)) v|)) ≤
      2^d*(N L:ℝ)*2^d*(1+logb 2 (max 1 (2^d*(N L:ℝ)*∏ v, H v)))^d := by
  let P := fun x : F => ∏ v, |a₀ x v|
  have hp (x : F) (hx : x ≠ 0) : 0 < P x :=
    prod_pos fun v _ => abs_pos.mpr ((map_ne_zero
      (InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal v))).mpr hx)
  have ha := tt_inverse_reciprocal L hl H hH s (fun x hx => hs x hx x (by simp))
  have hb := tt_inverse_reciprocal L hl H hH (s.image fun x => 1+x) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hs x hx _ (by simp))
  rw [sum_image (fun _ _ _ _ he => add_left_cancel he)] at hb
  apply le_of_mul_le_mul_left _ zero_lt_two
  rw [two_mul (2^d*(N L:ℝ)*2^d*_)]
  refine le_trans ?_ (add_le_add ha hb)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  have h₁ := hp x (hs x hx x (by simp)).2.1
  have h₂ := hp (1+x) (hs x hx (1+x) (by simp)).2.1
  have hmul : P (x*(1+x)) = P x * P (1+x) := by
    simp only [P,arch,map_mul,abs_mul,prod_mul_distrib]
  change 2*(1/√(P (x*(1+x)))) ≤ 1/P x + 1/P (1+x)
  rw [hmul,Real.sqrt_mul h₁.le]
  have he (a : ℝ) (ha : 0 < a) : 1/a = (√a)⁻¹^2 := by rw [one_div,inv_pow,Real.sq_sqrt ha.le]
  rw [he _ h₁,he _ h₂,one_div,mul_inv]
  nlinarith [sq_nonneg ((√(P x))⁻¹-(√(P (1+x)))⁻¹)]

variable (F) in
theorem tt_inverse_pair_power
    {e : ℝ} (he : 0 < e) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (L : Ideal (𝓞 F)) (H : V → ℝ) (s : Finset F), L ≠ 0 →
    (∀ v, 1 ≤ H v) → (∀ x ∈ s, ∀ u ∈ ({x,1+x} : Set F),
      u ∈ groupOf ((1:J)/(L:J)) ∧ u ≠ 0 ∧ ∀ v, |a₀ u v| ≤ H v) →
    (∑ x ∈ s, 1/√(∏ v, |a₀ (x*(1+x)) v|)) ≤
      B*(N L:ℝ)^(1+e)*(∏ v, H v)^e := by
  let A := 1+logb 2 (max 1 (2^d))+1/log 2
  have ha : 0 ≤ A := by
    unfold A
    have := logb_nonneg one_lt_two (le_max_left (1:ℝ) (2^d))
    have := log_pos one_lt_two
    positivity
  refine ⟨2^d*2^d*A^d*(1+(d:ℝ)/e)^d,by positivity,?_⟩
  intro L H s hl hH hs
  have hm : 1 ≤ (N L:ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hl))
  have hp : 1 ≤ ∏ v, H v := by
    simpa only [prod_const_one] using prod_le_prod (s:=univ) (f:=fun _ : V => (1:ℝ))
      (g:=H) (fun _ _ => zero_le_one) (fun v _ => hH v)
  have hk := one_le_mul_of_one_le_of_one_le hm hp
  have hm0 := zero_lt_one.trans_le hm
  have hp0 := zero_lt_one.trans_le hp
  have hlog := tt_log_poly (c:=2^d) (x:=2^d*(N L:ℝ)*∏ v, H v) hk zero_le_one
    (by rw [rpow_one,mul_assoc])
  have hb := pow_le_pow_left₀ (by
    have := logb_nonneg one_lt_two (le_max_left (1:ℝ) (2^d*(N L:ℝ)*∏ v, H v))
    positivity) hlog d
  rw [mul_pow] at hb
  have hc := hb.trans (mul_le_mul_of_nonneg_left (tt_log_power hk he d) (pow_nonneg ha _))
  refine (tt_inverse_pair L hl H (fun v => zero_lt_one.trans_le (hH v)) s hs).trans ?_
  refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2^d*(N L:ℝ)*2^d)).trans_eq ?_
  rw [mul_rpow hm0.le hp0.le,rpow_add hm0,rpow_one]
  unfold A
  ring

def ttAbsHeight (x : F) (v : V) := max 1 (max |a₀ x v| |a₀ (1+x) v|)

theorem tt_abs_profile {e : ℝ} (he : e ≤ 1/4) (a : ℤ) (ha : 1 ≤ side a) :
    (side a)^(-(1:ℝ)/2)*(side a)^e ≤ profile (1/4) a := by
  have h := side_pos a
  have ht : side a ^ (-(3:ℝ)/2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)
  rw [← rpow_add h,profile,min_eq_right ht,← rpow_add h]
  exact Real.rpow_le_rpow_of_exponent_le ha (by linarith)

variable (F) in
theorem tt_abs_levels
    {e : ℝ} (he : 0 < e) (he' : e ≤ 1/4) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (L : Ideal (𝓞 F)) (s : Finset F), L ≠ 0 →
    (∀ x ∈ s, ∀ u ∈ ({x,1+x} : Set F), u ∈ groupOf ((1:J)/(L:J)) ∧ u ≠ 0) →
    (∑ x ∈ s, (∏ v, ttAbsHeight x v)^(-(1:ℝ)/2) *
      (1/√(∏ v, |a₀ (x*(1+x)) v|))) ≤ B*(N L:ℝ)^(1+e) := by
  obtain ⟨B,hB,hpair⟩ := tt_inverse_pair_power F he
  have hsum : 0 ≤ ∑' n, profile (1/4) n := tsum_nonneg fun n => profile_nonneg _ _
  let c := ((2:ℝ)^d)^((1:ℝ)/2)
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨c*B*(∑' n, profile (1/4) n)^d,by positivity,?_⟩
  intro L s hl hs
  let f := fun x : F => fun v : V => dyadic (ttAbsHeight x v)
  have h1 (x : F) (v : V) : 1 ≤ ttAbsHeight x v := le_max_left _ _
  have hdy (x : F) (v : V) := dyadic_box (zero_lt_one.trans_le (h1 x v))
  rw [← sum_fiberwise_of_maps_to (g:=f) (t:=s.image f)
    (fun _ h => mem_image_of_mem _ h),mul_right_comm (c*B)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (shell_bound (by norm_num : (0:ℝ)<1/4)
    (by norm_num) (s.image f)) (by positivity : 0 ≤ c*B*(N L:ℝ)^(1+e)))
  rw [mul_sum]
  refine sum_le_sum fun a ha => ?_
  let H := fun v => side (a v)
  have hH (v : V) : 1 ≤ H v := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    exact (h1 x v).trans (hdy x v).1
  have hH0 (v : V) := zero_lt_one.trans_le (hH v)
  have hP := prod_pos (s:=univ) fun v _ => hH0 v
  let t := s.filter fun x => f x = a
  have hd (x : F) (hx : x ∈ t) (v : V) :
      ttAbsHeight x v ≤ H v ∧ H v ≤ 2*ttAbsHeight x v := by
    unfold H
    rw [← (mem_filter.mp hx).2]
    exact hdy x v
  have hb := hpair L H t hl hH (by
    intro x hx u hu
    refine ⟨(hs x (mem_filter.mp hx).1 u hu).1,(hs x (mem_filter.mp hx).1 u hu).2,?_⟩
    intro v
    refine le_trans ?_ (hd x hx v).1
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
    rcases hu with rfl|rfl
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _))
  have hw (x : F) (hx : x ∈ t) :
      (∏ v, ttAbsHeight x v)^(-(1:ℝ)/2) ≤ c*(∏ v, H v)^(-(1:ℝ)/2) := by
    have hle := prod_le_prod (s:=univ) (fun v _ => (hH0 v).le) (fun v _ => (hd x hx v).2)
    rw [prod_mul_distrib,prod_const,card_univ] at hle
    have hx0 := prod_pos (s:=univ) fun v _ => zero_lt_one.trans_le (h1 x v)
    rw [neg_div,rpow_neg hx0.le,rpow_neg hP.le,← div_eq_mul_inv,inv_le_iff_one_le_mul₀' (by positivity)]
    rw [← mul_div_assoc,one_le_div (by positivity),mul_comm _ c]
    unfold c
    rw [← Real.mul_rpow (by positivity) hx0.le]
    exact Real.rpow_le_rpow hP.le hle (by norm_num)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ c*(∏ v, H v)^(-(1:ℝ)/2))).trans ?_)
  · rw [mul_sum]
    exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hw x hx) (by positivity)
  have hp := prod_le_prod (s:=univ) (fun v _ =>
    mul_nonneg (Real.rpow_nonneg (hH0 v).le (-(1:ℝ)/2)) (Real.rpow_nonneg (hH0 v).le e))
    (fun v _ => tt_abs_profile he' (a v) (hH v))
  rw [prod_mul_distrib,Real.finset_prod_rpow _ H (fun v _ => (hH0 v).le),
    Real.finset_prod_rpow _ H (fun v _ => (hH0 v).le)] at hp
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hp
    (by positivity : 0 ≤ c*B*(N L:ℝ)^(1+e)))
  ring

theorem tt_abs_consolidate {e m P H : ℝ} (he : 0 < e) (he' : e ≤ 1/4)
    (hm : 0 < m) (hp : 0 ≤ P) (hh : 1 ≤ H) (hph : P ≤ H^2) :
    m^(-(1:ℝ)/2)*(m^2*P)^e * H⁻¹ ≤ m^(-(1:ℝ)/2+2*e)*H^(-(1:ℝ)/2) := by
  have hh0 := zero_lt_one.trans_le hh
  have ht : P^e * H⁻¹ ≤ H^(-(1:ℝ)/2) := by
    refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp hph he.le)
      (inv_nonneg.mpr hh0.le)).trans ?_
    rw [← Real.rpow_neg_one,← Real.rpow_natCast_mul hh0.le,← Real.rpow_add hh0]
    apply Real.rpow_le_rpow_of_exponent_le hh
    push_cast
    linarith
  rw [Real.mul_rpow (sq_nonneg _) hp,← Real.rpow_natCast_mul hm.le,Real.rpow_add hm]
  push_cast
  rw [← mul_assoc,mul_assoc _ (P^e)]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

local notation "Reg" => {t : F // t ≠ 0 ∧ t ≠ 1}

/-- Product of the §26 finite and real majorants, omitting their constants.
Here b is the fixed support denominator at the exceptional places. -/
def ttAbsOrbitCost (b m : Ideal (𝓞 F)) (e : ℝ) (t : Reg) : ℝ :=
  let x := t.val/(1-t.val)
  let P := ∏ v, |a₀ (x*(1+x)) v|
  let H := ∏ v, ttAbsHeight x v
  if ∀ u ∈ ({x,1+x} : Set F), u ∈ groupOf ((1:J)/((↑(b*m)):J)) then
    (N m:ℝ)^(-(1:ℝ)/2)*((N m:ℝ)^2*P)^e * H⁻¹ * (1/√P)
  else 0

theorem tt_absolute_dyadic_sum (b : Ideal (𝓞 F)) (hb : b ≠ 0)
    {e : ℝ} (he : 0 < e) (he' : e ≤ 1/4) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ m : Ideal (𝓞 F), m ≠ 0 →
      Summable (ttAbsOrbitCost b m e) ∧
      ∑' t, ttAbsOrbitCost b m e t ≤ D*(N m:ℝ)^((1:ℝ)/2+3*e) := by
  obtain ⟨B,hB,hlevels⟩ := tt_abs_levels F he he'
  refine ⟨B*(N b:ℝ)^(1+e),by positivity,?_⟩
  intro m hm
  let x := fun t : Reg => t.val/(1-t.val)
  let P := fun y : F => ∏ v, |a₀ (y*(1+y)) v|
  let H := fun y : F => ∏ v, ttAbsHeight y v
  let p := fun t : Reg => ∀ u ∈ ({x t,1+x t} : Set F),
    u ∈ groupOf ((1:J)/((↑(b*m)):J))
  have hH (y : F) : 1 ≤ H y := by
    simpa only [prod_const_one] using prod_le_prod (s:=univ) (f:=fun _ : V => (1:ℝ))
      (g:=ttAbsHeight y) (fun _ _ => zero_le_one) (fun _ _ => le_max_left _ _)
  have hP (y : F) : P y ≤ H y ^ 2 := by
    unfold P H
    rw [sq,← prod_mul_distrib]
    refine prod_le_prod (fun v _ => abs_nonneg _) fun v _ => ?_
    simp only [arch,map_mul,abs_mul]
    exact mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) (abs_nonneg _) (zero_le_one.trans (le_max_left _ _))
  have hx : Function.Injective x := by
    intro t r h
    have htr := (div_eq_div_iff (sub_ne_zero.mpr t.property.2.symm)
      (sub_ne_zero.mpr r.property.2.symm)).mp h
    exact Subtype.ext (by linear_combination htr)
  have hnn (t : Reg) : 0 ≤ ttAbsOrbitCost b m e t := by
    have h₁ : 0 ≤ H (x t) := zero_le_one.trans (hH _)
    have h₂ : 0 ≤ P (x t) := prod_nonneg fun _ _ => abs_nonneg _
    change 0 ≤ if p t then (N m:ℝ)^(-(1:ℝ)/2)*((N m:ℝ)^2*P (x t))^e *
      (H (x t))⁻¹ * (1/√(P (x t))) else 0
    split <;> positivity
  have hm0 : 0 < (N m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hm))
  have hfin (s : Finset Reg) :
      ∑ t ∈ s, ttAbsOrbitCost b m e t ≤ B*(N b:ℝ)^(1+e)*(N m:ℝ)^((1:ℝ)/2+3*e) := by
    let r := s.filter p
    have hs : ∑ t ∈ r, ttAbsOrbitCost b m e t = ∑ t ∈ s, ttAbsOrbitCost b m e t := by
      refine sum_subset (filter_subset _ _) fun t ht h => ?_
      have hn : ¬p t := fun hh => h (mem_filter.mpr ⟨ht,hh⟩)
      exact if_neg hn
    have hu := hlevels (b*m) (r.image x) (mul_ne_zero hb hm) (by
      intro y hy u hu
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
      refine ⟨(show p t from (mem_filter.mp ht).2) u hu,?_⟩
      have hd := sub_ne_zero.mpr t.property.2.symm
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
      rcases hu with rfl|rfl
      · exact div_ne_zero t.property.1 hd
      · rw [show 1+x t = (1-t.val)⁻¹ by unfold x; field_simp]
        exact inv_ne_zero hd)
    rw [sum_image hx.injOn,map_mul,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) hm0.le] at hu
    rw [← hs]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hu
      (by positivity : 0 ≤ (N m:ℝ)^(-(1:ℝ)/2+2*e))).trans_eq ?_)
    · rw [mul_sum]
      refine sum_le_sum fun t ht => ?_
      have ht' : p t := (mem_filter.mp ht).2
      unfold ttAbsOrbitCost
      dsimp only
      rw [if_pos ht',← mul_assoc]
      exact mul_le_mul_of_nonneg_right (tt_abs_consolidate he he' hm0
        (prod_nonneg fun _ _ => abs_nonneg _) (hH _) (hP _)) (by positivity)
    · rw [show (1:ℝ)/2+3*e = (-1/2+2*e)+(1+e) by ring,Real.rpow_add hm0 (-1/2+2*e) (1+e)]
      ring
  have ht := summable_of_sum_le hnn hfin
  exact ⟨ht,le_of_tendsto ht.hasSum (Filter.Eventually.of_forall hfin)⟩

end QuadraticTwists.Hilbert.Hecke
