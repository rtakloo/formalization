import HilbertTwoShifts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! §27 lines 6324–6372. The sum coefficient disappears after the
skew shift. The second coordinate coefficient disappears after
weighted horizontal Cauchy. Keep the final phase sum intact. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset Real Boxes
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1700000
variable {L : Type} [AddCommGroup L]

def ttOsc (x : ℝ) := Complex.exp (↑x * Complex.I)

def ttSkewPhase (Φ : L → L → ℝ) (h z w : L) := Φ (z+h) (w-h) - Φ z w

def ttDoublePhase (Φ : L → L → ℝ) (h j z w : L) :=
  ttSkewPhase Φ h (z+j) w - ttSkewPhase Φ h z w

def ttShiftCoeff (A : L → ℂ) (h z : L) := A (z+h)*conj (A z)

def ttTriSum (Z W : Finset L) (A B C : L → ℂ) (Φ : L → L → ℝ) :=
  ∑ p ∈ Z ×ˢ W, C (p.1+p.2) * (A p.1 * B p.2 * ttOsc (Φ p.1 p.2))

def ttSkewSum (Z W : Finset L) (A B : L → ℂ) (Φ : L → L → ℝ) (h : L) :=
  ∑ p ∈ Z ×ˢ W, ttShiftCoeff B (-h) p.2 *
    (ttShiftCoeff A h p.1 * ttOsc (ttSkewPhase Φ h p.1 p.2))

def ttStar (Z : Finset L) (h j : L) :=
  Z.filter (fun z => z+h ∈ Z ∧ z+j ∈ Z ∧ z+j+h ∈ Z)

def ttShiftMass (Z Y : Finset L) (Ω : L → ℝ) (Φ : L → L → ℝ) (h j : L) :=
  ∑ z ∈ ttStar Z h j, ‖∑ w ∈ Y, (Ω w:ℂ) * ttOsc (ttDoublePhase Φ h j z w)‖

theorem tt_osc_sub (x y : ℝ) : ttOsc x * conj (ttOsc y) = ttOsc (x-y) := by
  simp only [ttOsc,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    ← Complex.exp_add,Complex.ofReal_sub]
  congr 1
  ring

theorem tt_shift_coeff_bound (A : L → ℂ) (ha : ∀ z, ‖A z‖ ≤ 1) (h z : L) :
    ‖ttShiftCoeff A h z‖ ≤ 1 := by
  rw [ttShiftCoeff,norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (ha _) (norm_nonneg _) (ha _)

theorem tt_skew_cs (Z W S R : Finset L) (D : Finset (L × L))
    (A B C : L → ℂ) (Φ : L → L → ℝ)
    (ha : ∀ z, ‖A z‖ ≤ 1) (hb : ∀ w, ‖B w‖ ≤ 1) (hc : ∀ x, ‖C x‖ ≤ 1)
    (hz : ∀ z ∉ Z, A z = 0) (hw : ∀ w ∉ W, B w = 0)
    (hs : S.Nonempty) (hr : ∀ a ∈ S, ∀ b ∈ S, a-b ∈ R)
    (hd : ∀ b ∈ S, ∀ z ∈ Z, ∀ w ∈ W, (z-b,w+b) ∈ D) :
    (S.card:ℝ) * ‖ttTriSum Z W A B C Φ‖^2 ≤
      D.card * (((Z.card:ℝ)*W.card) + ∑ h ∈ R.erase 0, ‖ttSkewSum Z W A B Φ h‖) := by
  let f := fun p : L × L => A p.1 * B p.2 * ttOsc (Φ p.1 p.2)
  have h1 : ∀ p ∉ Z ×ˢ W, f p = 0 := by
    intro p hp
    by_cases h : p.1 ∈ Z
    · simp [f,hw _ (fun h' => hp (mem_product.mpr ⟨h,h'⟩))]
    simp [f,hz _ h]
  have h2 : ∀ b ∈ S, ∀ p ∈ Z ×ˢ W, p-(b,-b) ∈ D := by
    intro b h p hp
    obtain ⟨h3,h4⟩ := mem_product.mp hp
    change (p.1-b,p.2- -b) ∈ D
    simpa only [Prod.mk_sub_mk,sub_neg_eq_add] using hd b h _ h3 _ h4
  have he (h : L) : corr (Z ×ˢ W) f (fun _ => 1) (h,-h) = ttSkewSum Z W A B Φ h := by
    refine sum_congr rfl fun p _ => ?_
    simp only [f,Prod.fst_add,Prod.snd_add,ttShiftCoeff,ttSkewPhase,sub_eq_add_neg,
      Complex.ofReal_one,map_mul,← sub_eq_add_neg,← tt_osc_sub]
    ring
  have H := skew_cs D (Z ×ˢ W) S R f C h2 h1 hc hr
  simp_rw [he] at H
  obtain ⟨b,hb'⟩ := hs
  have h0 : (0:L) ∈ R := by simpa using hr b hb' b hb'
  have H0 : ‖ttSkewSum Z W A B Φ 0‖ ≤ (Z.card:ℝ)*W.card := by
    unfold ttSkewSum
    refine (norm_sum_le _ _).trans ?_
    have ht (p : L × L) : ‖ttShiftCoeff B (-0) p.2 *
        (ttShiftCoeff A 0 p.1 * ttOsc (ttSkewPhase Φ 0 p.1 p.2))‖ ≤ 1 := by
      rw [norm_mul,norm_mul,ttOsc,Complex.norm_exp_ofReal_mul_I,mul_one]
      exact mul_le_one₀ (tt_shift_coeff_bound B hb _ _) (norm_nonneg _)
        (tt_shift_coeff_bound A ha _ _)
    simpa [card_product] using sum_le_sum (s:=Z ×ˢ W) (fun p _ => ht p)
  rw [← add_sum_erase _ _ h0,mul_pow] at H
  have hp : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨b,hb'⟩)
  apply le_of_mul_le_mul_left _ hp
  unfold ttTriSum
  rw [← mul_assoc,← sq,mul_left_comm (S.card:ℝ)]
  exact H.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add_right H0 _) hp.le) (by positivity))

def ttHoriz (Y : Finset L) (A : L → ℂ) (Φ : L → L → ℝ) (h : L) (p : L × L) :=
  if p.2 ∈ Y then ttShiftCoeff A h p.1 * ttOsc (ttSkewPhase Φ h p.1 p.2) else 0

theorem tt_horizontal_corr (Z Y : Finset L) (A : L → ℂ) (Φ : L → L → ℝ)
    (Ω : L → ℝ) (h j : L) (ha : ∀ z, ‖A z‖ ≤ 1) (hz : ∀ z ∉ Z, A z = 0) :
    ‖corr (Z ×ˢ Y) (ttHoriz Y A Φ h) (fun p => Ω p.2) (j,0)‖ ≤
      ttShiftMass Z Y Ω Φ h j := by
  let c := fun z => ttShiftCoeff (ttShiftCoeff A h) j z
  let g := fun z => ∑ w ∈ Y, (Ω w:ℂ) * ttOsc (ttDoublePhase Φ h j z w)
  have he : corr (Z ×ˢ Y) (ttHoriz Y A Φ h) (fun p => Ω p.2) (j,0) =
      ∑ z ∈ Z, c z * g z := by
    rw [corr,sum_product]
    refine sum_congr rfl fun z _ => ?_
    unfold g
    rw [mul_sum]
    refine sum_congr rfl fun w hw => ?_
    simp only [ttHoriz,Prod.fst_add,Prod.snd_add,add_zero,hw,if_true,c,
      ttDoublePhase,← tt_osc_sub,map_mul]
    unfold ttShiftCoeff
    ring
  have hc (z) (hz' : z ∈ Z) (hs : z ∉ ttStar Z h j) : c z * g z = 0 := by
    simp only [ttStar,mem_filter,hz',true_and] at hs
    by_cases h1 : z+h ∈ Z
    · by_cases h2 : z+j ∈ Z
      · have h3 : z+j+h ∉ Z := fun hh => hs ⟨h1,h2,hh⟩
        simp [c,ttShiftCoeff,hz _ h3]
      simp [c,ttShiftCoeff,hz _ h2]
    simp [c,ttShiftCoeff,hz _ h1]
  rw [he,← sum_subset (show ttStar Z h j ⊆ Z from filter_subset _ _) hc]
  refine (norm_sum_le _ _).trans (sum_le_sum fun z _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (tt_shift_coeff_bound _ (tt_shift_coeff_bound A ha h) j z)

theorem tt_horizontal_cs (Z W Y S R D : Finset L)
    (A B : L → ℂ) (Φ : L → L → ℝ) (Ω : L → ℝ) (h : L)
    (ha : ∀ z, ‖A z‖ ≤ 1) (hb : ∀ w, ‖B w‖ ≤ 1)
    (hz : ∀ z ∉ Z, A z = 0) (hw : ∀ w ∉ W, B w = 0)
    (hy : W ⊆ Y) (ho : ∀ w, 0 ≤ Ω w) (ho' : ∀ w ∈ W, 1 ≤ Ω w)
    (hs : S.Nonempty) (hr : ∀ a ∈ S, ∀ b ∈ S, a-b ∈ R)
    (hd : ∀ b ∈ S, ∀ z ∈ Z, z-b ∈ D) :
    (S.card:ℝ) * ‖ttSkewSum Z W A B Φ h‖^2 ≤
      ((D.card:ℝ)*Y.card) * (((Z.card:ℝ)*∑ w ∈ Y, Ω w) +
        ∑ j ∈ R.erase 0, ttShiftMass Z Y Ω Φ h j) := by
  let f := ttHoriz Y A Φ h
  let b := ttShiftCoeff B (-h)
  have h1 (p : L × L) (hp : p ∉ Z ×ˢ Y) : f p = 0 := by
    by_cases h' : p.2 ∈ Y
    · have hz' : p.1 ∉ Z := fun e => hp (mem_product.mpr ⟨e,h'⟩)
      simp [f,ttHoriz,ttShiftCoeff,hz _ hz']
    simp [f,ttHoriz,h']
  have h2 (a) (ha : a ∈ S) (p : L × L) (hp : p ∈ Z ×ˢ Y) : p-(a,0) ∈ D ×ˢ Y := by
    obtain ⟨h3,h4⟩ := mem_product.mp hp
    exact mem_product.mpr ⟨hd a ha p.1 h3,by simpa using h4⟩
  have h3 (w) (hn : b w ≠ 0) : 1 ≤ Ω w := by
    apply ho'
    exact Classical.byContradiction fun e => hn (by simp [b,ttShiftCoeff,hw _ e])
  have H := horizontal_cs (D ×ˢ Y) (Z ×ˢ Y) S R f b Ω h2 h1 ho h3 hr
  have he : ∑ p ∈ Z ×ˢ Y, b p.2 * f p = ttSkewSum Z W A B Φ h := by
    rw [← sum_subset (show Z ×ˢ W ⊆ Z ×ˢ Y from product_subset_product_right hy)
      (fun p hp hn => by
        have h' : p.2 ∉ W := fun e => hn (mem_product.mpr ⟨(mem_product.mp hp).1,e⟩)
        simp [b,ttShiftCoeff,hw _ h'])]
    refine sum_congr rfl fun p hp => ?_
    simp only [f,ttHoriz,hy (mem_product.mp hp).2,if_true,b]
  have hc : (∑ p ∈ D ×ˢ Y, (‖b p.2‖ / √(Ω p.2))^2) ≤ (D.card:ℝ)*Y.card := by
    have hi (w : L) : (‖b w‖ / √(Ω w))^2 ≤ 1 := by
      by_cases hn : b w = 0
      · simp [hn]
      have he' : 1 ≤ √(Ω w) := Real.one_le_sqrt.mpr (h3 w hn)
      exact pow_le_one₀ (by positivity) ((div_le_one (zero_lt_one.trans_le he')).mpr
        ((tt_shift_coeff_bound B hb _ _).trans he'))
    simpa [card_product] using sum_le_sum (s:=D ×ˢ Y) (fun p _ => hi p.2)
  have hm : ttShiftMass Z Y Ω Φ h 0 ≤ (Z.card:ℝ)*∑ w ∈ Y, Ω w := by
    unfold ttShiftMass
    refine le_trans (sum_le_sum_of_subset_of_nonneg
      (show ttStar Z h 0 ⊆ Z from filter_subset _ _) (fun _ _ _ => norm_nonneg _)) ?_
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro z _
    refine (norm_sum_le _ _).trans (sum_le_sum fun w _ => ?_)
    rw [norm_mul,ttOsc,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (ho w)]
  obtain ⟨a,ha'⟩ := hs
  have h0 : (0:L) ∈ R := by simpa using hr a ha' a ha'
  have hp : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨a,ha'⟩)
  rw [he,mul_pow] at H
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc,← sq,mul_left_comm (S.card:ℝ)]
  refine H.trans (mul_le_mul hc (mul_le_mul_of_nonneg_left ?_ hp.le)
    (mul_nonneg hp.le (sum_nonneg fun _ _ => norm_nonneg _)) (by positivity))
  refine (sum_le_sum (s:=R) (fun j _ => tt_horizontal_corr Z Y A Φ Ω h j ha hz)).trans ?_
  rw [← add_sum_erase _ _ h0]
  exact add_le_add_right hm _

theorem tt_two_shift_cs (Z W Y S R J Q D : Finset L) (E : Finset (L × L))
    (A B C : L → ℂ) (Φ : L → L → ℝ) (Ω : L → ℝ)
    (ha : ∀ z, ‖A z‖ ≤ 1) (hb : ∀ w, ‖B w‖ ≤ 1) (hc : ∀ x, ‖C x‖ ≤ 1)
    (hz : ∀ z ∉ Z, A z = 0) (hw : ∀ w ∉ W, B w = 0)
    (hy : W ⊆ Y) (ho : ∀ w, 0 ≤ Ω w) (ho' : ∀ w ∈ W, 1 ≤ Ω w)
    (hs : S.Nonempty) (hr : ∀ a ∈ S, ∀ b ∈ S, a-b ∈ R)
    (he : ∀ b ∈ S, ∀ z ∈ Z, ∀ w ∈ W, (z-b,w+b) ∈ E)
    (hj : J.Nonempty) (hq : ∀ a ∈ J, ∀ b ∈ J, a-b ∈ Q)
    (hd : ∀ b ∈ J, ∀ z ∈ Z, z-b ∈ D) :
    let H := R.erase 0
    (J.card:ℝ)*S.card^2*‖ttTriSum Z W A B C Φ‖^4 ≤
      2*(E.card:ℝ)^2 * (J.card*((Z.card:ℝ)*W.card)^2 +
        H.card*((D.card:ℝ)*Y.card) * (H.card*((Z.card:ℝ)*∑ w ∈ Y, Ω w) +
          ∑ h ∈ H, ∑ j ∈ Q.erase 0, ttShiftMass Z Y Ω Φ h j)) := by
  intro H
  let f := fun h => ‖ttSkewSum Z W A B Φ h‖
  let N := (Z.card:ℝ)*W.card
  let U := (D.card:ℝ)*Y.card
  let V := (Z.card:ℝ)*∑ w ∈ Y, Ω w
  let M := fun h => ∑ j ∈ Q.erase 0, ttShiftMass Z Y Ω Φ h j
  have h1 := tt_skew_cs Z W S R E A B C Φ ha hb hc hz hw hs hr he
  have h2 : (J.card:ℝ)*(∑ h ∈ H, f h^2) ≤ U*(H.card*V+∑ h ∈ H, M h) := by
    rw [mul_sum,← nsmul_eq_mul,← sum_const,← sum_add_distrib,mul_sum]
    exact sum_le_sum fun h _ => tt_horizontal_cs Z W Y J Q D A B Φ Ω h ha hb hz hw hy ho ho' hj hq hd
  have h3 : (∑ h ∈ H, f h)^2 ≤ (H.card:ℝ)*∑ h ∈ H, f h^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq H (fun _ => (1:ℝ)) f
  have h4 : (J.card:ℝ)*(∑ h ∈ H, f h)^2 ≤ H.card*U*(H.card*V+∑ h ∈ H, M h) := by
    refine (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (J.card:ℝ))).trans ?_
    rw [mul_left_comm,mul_assoc (H.card:ℝ) U]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  calc
    _ = (J.card:ℝ)*((S.card:ℝ)*‖ttTriSum Z W A B C Φ‖^2)^2 := by ring
    _ ≤ (J.card:ℝ)*((E.card:ℝ)*(N+∑ h ∈ H, f h))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 2) (by positivity)
    _ ≤ 2*(E.card:ℝ)^2 * (J.card*N^2 + J.card*(∑ h ∈ H, f h)^2) := by
      linarith only [mul_nonneg (show 0 ≤ (J.card:ℝ)*(E.card:ℝ)^2 by positivity)
        (sq_nonneg (N-∑ h ∈ H, f h))]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left h4 _) (by positivity)

end QuadraticTwists.Hilbert.Hecke
