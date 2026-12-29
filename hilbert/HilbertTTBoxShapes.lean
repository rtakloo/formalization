import HilbertTTBoxCounting
import HilbertWWShells
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! §27, v1 lines 6196–6206. Count signed dyadic rectangles meeting
the nonzero lattice in both coordinates, for stretch at most twice
the block parameter. The bound allows arbitrary negative exponents. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Oscillation Boxes Real
open scoped Classical nonZeroDivisors
set_option maxHeartbeats 1600000

theorem tt_exponent_window {V : Type} [Fintype V] (i : V → ℤ) (c X : ℝ)
    (hc : 0 < c) (hx : 1 ≤ X) (hl : c ≤ ∏ v, side (i v))
    (hu : ∀ v, side (i v) ≤ X) (v : V) :
    |(i v : ℝ)| ≤ |logb 2 c| + ((Fintype.card V:ℝ)+1)*logb 2 X := by
  have h2 : (1:ℝ) < 2 := by norm_num
  have hs (j : ℤ) : logb 2 (side j) = (j:ℝ) :=
    logb_rpow (by norm_num) (by norm_num)
  have hb (u : V) : (i u : ℝ) ≤ logb 2 X :=
    (hs _).symm.le.trans (logb_le_logb_of_le h2 (side_pos _) (hu u))
  have ha := logb_le_logb_of_le h2 hc hl
  rw [logb_prod _ _ (fun j _ => (side_pos (i j)).ne')] at ha
  simp only [hs] at ha
  have he := single_le_sum (s:=univ) (f:=fun j => logb 2 X - (i j : ℝ))
    (fun j _ => sub_nonneg.mpr (hb j)) (mem_univ v)
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at he
  have hn := logb_nonneg h2 hx
  have hmul := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card V)) hn
  change logb 2 X - (i v : ℝ) ≤ _ at he
  apply abs_le.mpr
  constructor <;> linarith [hb v,neg_le_abs (logb 2 c),abs_nonneg (logb 2 c)]

abbrev ttShape (V : Type) := (V → ℤ) × (V → Bool)

theorem tt_signed_windows (V : Type) [Fintype V] (R : ℝ) (hr : 0 ≤ R) :
    ∃ s : Finset (ttShape V × ttShape V),
      (s.card:ℝ) ≤ (2*(2*R+1))^(2*Fintype.card V) ∧
      ∀ i j : ttShape V, (∀ v, |(i.1 v:ℝ)| ≤ R) → (∀ v, |(j.1 v:ℝ)| ≤ R) → (i,j) ∈ s := by
  let n := ⌊R⌋₊
  let U := Finset.Icc (-(n:ℤ)) (n:ℤ)
  let A := (V → ↥U) × (V → Bool)
  let f : A → ttShape V := fun a => (fun v => (a.1 v).val,a.2)
  have h (i : ttShape V) (hi : ∀ v, |(i.1 v:ℝ)| ≤ R) : ∃ a, f a = i := by
    have hm (v : V) : i.1 v ∈ U := by
      have hle : (i.1 v).natAbs ≤ n := by
        apply Nat.le_floor
        rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
        exact hi v
      rw [mem_Icc]
      omega
    exact ⟨(fun v => ⟨_,hm v⟩,i.2),rfl⟩
  refine ⟨univ.image (Prod.map f f),?_,?_⟩
  · refine (Nat.cast_le (α:=ℝ) |>.mpr card_image_le).trans ?_
    have hu : U.card = 2*n+1 := by unfold U; rw [Int.card_Icc]; omega
    rw [card_univ,Fintype.card_prod]
    have ha : Fintype.card A = (2*n+1)^Fintype.card V * 2^Fintype.card V := by
      simp [A,Fintype.card_fun,hu]
    rw [ha,← mul_pow,← sq,← pow_mul,mul_comm (Fintype.card V) 2,Nat.cast_pow]
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith [show (n:ℝ) ≤ R from Nat.floor_le hr]
  · intro i j hi hj
    obtain ⟨a,rfl⟩ := h i hi
    obtain ⟨b,rfl⟩ := h j hj
    exact mem_image.mpr ⟨(a,b),mem_univ _,rfl⟩

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "a₀" => arch IsTotallyReal.isReal
local notation "d" => Fintype.card (InfinitePlace F)

theorem tt_box_shapes (I : FractionalIdeal (𝓞 F)⁰ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T D : ℝ, 1 ≤ T → 1 ≤ D →
    ∃ s : Finset (ttShape V × ttShape V),
      (s.card:ℝ) ≤ (2*(2*(C+((d:ℝ)+1)*logb 2 (2*T*D))+1))^(2*d) ∧
      ∀ (i j : ttShape V) (z y : F), z ∈ groupOf I → y ∈ groupOf I → z ≠ 0 → y ≠ 0 →
        (∀ v, |a₀ z v| < 2*side (i.1 v)) → (∀ v, |a₀ y v| < 2*side (j.1 v)) →
        ttBoxStretch T (fun v => side (i.1 v)) (fun v => side (j.1 v)) ≤ 2*D →
        (i,j) ∈ s := by
  obtain ⟨c,hc,hfloor⟩ := tt_side_floor I
  refine ⟨|logb 2 c|,abs_nonneg _,?_⟩
  intro T D ht hd
  have hx : 1 ≤ 2*T*D := by nlinarith
  have hn := logb_nonneg (by norm_num : (1:ℝ)<2) hx
  obtain ⟨s,hs,hh⟩ := tt_signed_windows V
    (|logb 2 c|+((d:ℝ)+1)*logb 2 (2*T*D)) (by positivity)
  refine ⟨s,hs,?_⟩
  intro i j z y hz hy hz0 hy0 hu hw hD
  let P := T^(1/(d:ℝ))
  have ht0 := zero_lt_one.trans_le ht
  have hp : 0 < P := by unfold P; positivity
  have hp' : P ≤ T := (Real.rpow_le_rpow_of_exponent_le ht
    (show 1/(d:ℝ) ≤ 1 by
      have hcard : 1 ≤ (d:ℝ) := by exact_mod_cast Fintype.card_pos (α:=V)
      exact one_div_le_one_div_of_le zero_lt_one hcard |>.trans_eq one_div_one)).trans_eq (rpow_one _)
  let M := fun v => max (side (i.1 v)) (side (j.1 v))
  let L := fun v => max 1 (M v/P)
  have hl (v : V) : 1 ≤ L v := le_max_left _ _
  have hmax (v : V) : M v ≤ 2*T*D := by
    have hrest : 1 ≤ ∏ j ∈ univ.erase v, L j := by
      simpa using prod_le_prod (s:=univ.erase v) (fun _ _ => zero_le_one) (fun u _ => hl u)
    have hv : L v ≤ 2*D := by
      refine le_trans ?_ (show (∏ j, L j) ≤ 2*D from hD)
      rw [← mul_prod_erase _ L (mem_univ v)]
      exact le_mul_of_one_le_right (zero_le_one.trans (hl v)) hrest
    exact ((div_le_iff₀ hp).mp ((le_max_right _ _).trans hv)).trans
      ((mul_le_mul_of_nonneg_left hp' (by positivity : 0 ≤ 2*D)).trans_eq (by ring))
  exact hh i j
    (tt_exponent_window _ c _ hc hx (hfloor z _ hz hz0 hu)
      (fun v => (le_max_left _ _).trans (hmax v)))
    (tt_exponent_window _ c _ hc hx (hfloor y _ hy hy0 hw)
      (fun v => (le_max_right _ _).trans (hmax v)))

end QuadraticTwists.Hilbert.Hecke
