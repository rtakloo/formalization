import QuadraticTwists.PrimePowers

/-! # The third absolute moment of the semiprime detector, §§14–15 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint
open Sieve Transfer TraceError Filter Topology Real Finset Projection PrimeMoment
open scoped Classical

namespace Third
variable {J : ℕ → Instance} {P : Finset ℕ}
  {U V W : ∀ k, Fin (J k).F.d → ℝ} {A B C : ℝ}

theorem mix_high (hω : ∀ k i, 0 < weight (J k).F i)
    (hu : HighOn J P U A) (hv : HighOn J P V B)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : a*A + b*B ≤ C)
    (hw : ∀ k i, W k i ≤ a * U k i + b * V k i) : HighOn J P W C := by
  intro f hf hn η he
  filter_upwards [hu f hf hn (η/2/a) (by positivity),hv f hf hn (η/2/b) (by positivity)]
    with k h₁ h₂
  have hm : 0 ≤ mean (J k).F (f (J k).F) :=
    sum_nonneg fun i _ => mul_nonneg (hω k i).le (hn _ _)
  have hl := mul_le_mul_of_nonneg_right hc hm
  have h₃ := mul_le_mul_of_nonneg_left h₁ ha.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ hb.le
  rw [mul_add,mul_div_cancel₀ _ ha.ne'] at h₃
  rw [mul_add,mul_div_cancel₀ _ hb.ne'] at h₄
  refine le_trans (b := a*mean (J k).F (fun i => f (J k).F i * U k i) +
      b*mean (J k).F (fun i => f (J k).F i * V k i)) ?_ (by linarith only [hl,h₃,h₄])
  simp only [mean,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hw k i)
    (hn _ _)) (hω k i).le).trans_eq (by ring)

def Bound (J : ℕ → Instance) (P : Finset ℕ)
    (Y : ∀ k, Fin (J k).F.d → ℝ) (c : ℝ) :=
  HighOn J P (fun k i => |Y k i| ^ 3) (c^3)

theorem product66 (hω : ∀ k i, 0 < weight (J k).F i)
    (hu : HighOn J P (fun k i => |U k i|^6) A)
    (hv : HighOn J P (fun k i => |V k i|^6) B)
    (t : ℝ) (ht : 0 < t) (hc : 1/(2*t)*A + t/2*B ≤ C^3) :
    Bound J P (fun k i => U k i * V k i) C := by
  refine mix_high hω hu hv (by positivity) (by positivity) hc ?_
  intro k i
  rw [abs_mul,mul_pow]
  field_simp
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (|U k i|^3-t*|V k i|^3)]

theorem product124 (hω : ∀ k i, 0 < weight (J k).F i)
    (hu : HighOn J P (fun k i => |U k i|^12) A)
    (hv : HighOn J P (fun k i => |V k i|^4) B)
    (t : ℝ) (ht : 0 < t) (hc : 1/(4*t^3)*A + 3*t/4*B ≤ C^3) :
    Bound J P (fun k i => U k i * V k i) C := by
  refine mix_high hω hu hv (by positivity) (by positivity) hc ?_
  intro k i
  rw [abs_mul,mul_pow]
  field_simp
  rw [le_div_iff₀ (by positivity)]
  have h : 0 ≤ (|U k i|^3-t*|V k i|)^2 *
      (|U k i|^6+2*t*|U k i|^3*|V k i|+3*t^2*|V k i|^2) := by positivity
  linarith only [h]

theorem add_bound (hω : ∀ k i, 0 < weight (J k).F i)
    (hu : Bound J P U A) (hv : Bound J P V B) (ha : 0 < A) (hb : 0 < B) :
    Bound J P (fun k i => U k i + V k i) (A+B) := by
  refine mix_high hω hu hv (a := (A+B)^2/A^2) (b := (A+B)^2/B^2)
    (by positivity) (by positivity) (by apply le_of_eq; field_simp; ring) ?_
  intro k i
  apply (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) 3).trans
  field_simp
  rw [le_div_iff₀ (by positivity)]
  have h : 0 ≤ (B*|U k i|-A*|V k i|)^2 *
      (B*(2*A+B)*|U k i| + A*(A+2*B)*|V k i|) := by positivity
  linarith only [h]

theorem neg_bound (hu : Bound J P U A) : Bound J P (fun k i => -U k i) A := by
  simpa only [Bound,abs_neg] using hu

theorem split_region (t u c : ℝ) :
    (if Region t u then c * b₂ t u else 0) =
      (if (1/2 < t ∧ t ≤ 1) ∧ (1/2 < u ∧ u ≤ 1) then
        if t < u then c * (t+u-1) else 0 else 0) +
      (if (1/100 ≤ t ∧ t ≤ 1/2) ∧ (1 < u ∧ u ≤ 3/2) then c * t else 0) +
      (if (1/4 < t ∧ t ≤ 1/2) ∧ (3/4 < u ∧ u ≤ 1) then c * (t+u-1) else 0) := by
  by_cases h : Region t u
  · rw [if_pos h]
    rcases h with ⟨ht,hu,hv⟩|⟨ht,hu,hv,hw⟩|⟨ht,hu,hv,hw⟩
    · simp [-one_div,ht,hu,hv,ht.trans hu,hu.le.trans hv,not_le.mpr ht,
        b₂_overlap (hu.le.trans hv) hv (by linarith)]
    · simp [-one_div,ht,hu,hv,hw,not_lt.mpr hu,not_le.mpr hv,
        b₂_separated (t := t) (u := u) (by linarith) (by linarith) hv.le]
    · simp [-one_div,ht,hu,hv,hw,not_lt.mpr hu,not_lt.mpr hw,
        b₂_overlap (t := t) (u := u) (by linarith) hw (by linarith)]
  · have h₂ : ¬((1/100 ≤ t ∧ t ≤ 1/2) ∧ (1 < u ∧ u ≤ 3/2)) :=
      fun ht => h (.inr (.inl ⟨ht.1.1,ht.1.2,ht.2⟩))
    have h₃ : ¬((1/4 < t ∧ t ≤ 1/2) ∧ (3/4 < u ∧ u ≤ 1)) :=
      fun ht => h (.inr (.inr ⟨ht.1.1,ht.1.2,ht.2⟩))
    rw [if_neg h,if_neg h₂,if_neg h₃,add_zero,add_zero]
    split
    · rename_i ht
      rw [if_neg (fun hu => h (.inl ⟨ht.1.1,hu,ht.2.2⟩))]
    · rfl


variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

def z (I : Instance) (i : Fin I.F.d) (p : ℕ) := alpha I.D p * eigen I.F i p

def lin (I : Instance) (S : Finset ℕ) (a b : ℝ) (i : Fin I.F.d) :=
  poly S (affine I a b) I.F i

def diag (I : Instance) (i : Fin I.F.d) :=
  ∑ p ∈ I1 (X I), (time (X I) p - 1/2) * z I i p ^ 2

theorem lin_eq (I : Instance) (S : Finset ℕ) (a b : ℝ) (i : Fin I.F.d) :
    lin I S a b i = ∑ p ∈ S, z I i p * (a*time (X I) p+b) :=
  sum_congr rfl fun p _ => by unfold z affine; ring

theorem triangle (I : Instance) (i : Fin I.F.d) :
    let t := time (X I)
    let S := I1 (X I)
    (∑ p ∈ S, ∑ r ∈ S, if t p < t r then z I i p * z I i r * (t p+t r-1) else 0) =
    lin I S 1 (-1/2) i * lin I S 0 1 i - diag I i := by
  intro t S
  have hi : Set.InjOn t ↑S := by
    intro p hp r hr he
    have hpos (n : ℕ) (hn : n ∈ S) : (n:ℝ) ∈ Set.Ioi (0:ℝ) :=
      Set.mem_Ioi.mpr (Nat.cast_pos.mpr (I1_bounds hn).1.pos)
    exact Nat.cast_injective (R := ℝ) (Real.log_injOn_pos (hpos p hp) (hpos r hr)
      ((div_left_inj' (log_pos (show 1 < X I from one_lt_rpow (weight_gt I)
        (by linarith only [dl.pos,dl.lt]))).ne').mp he))
  rw [ordered_half S t hi (fun p r => z I i p * z I i r * (t p+t r-1)) (by intros; ring)]
  let g := fun p r => z I i p * (t p-1/2) * z I i r
  have hr : (∑ p ∈ S, ∑ r ∈ S, z I i p * z I i r * (t p+t r-1)) =
      2 * (lin I S 1 (-1/2) i * lin I S 0 1 i) := by
    have he : lin I S 1 (-1/2) i * lin I S 0 1 i = ∑ p ∈ S, ∑ r ∈ S, g p r := by
      simp only [lin_eq,sum_mul]; simp only [mul_sum]
      exact sum_congr rfl fun p _ => sum_congr rfl fun r _ => by unfold g t; ring
    rw [he,two_mul]
    conv_rhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun r _ => by unfold g; ring
  have hd : (∑ p ∈ S, z I i p * z I i p * (t p+t p-1)) = 2*diag I i := by
    rw [diag,mul_sum]
    exact sum_congr rfl fun p _ => by unfold t; ring
  rw [hr,hd]
  ring

theorem decompose (H : SecondStart.Hecke) (I : Instance) (i : Fin I.F.d) :
    let x := X I
    semi I i =
      (lin I (I1 x) 1 (-1/2) i * lin I (I1 x) 0 1 i + -diag I i) +
      lin I (I0 x) 1 0 i * lin I (I2 x) 0 1 i +
      (lin I (I3 x) 1 (-1/4) i * lin I (I4 x) 0 1 i +
       lin I (I3 x) 0 1 i * lin I (I4 x) 1 (-3/4) i) := by
  intro x
  let t := time x
  let f := z I i
  have h : semi I i =
      (∑ p ∈ I1 x, ∑ r ∈ I1 x, if t p < t r then f p*f r*(t p+t r-1) else 0) +
      (∑ p ∈ I0 x, ∑ r ∈ I2 x, f p*f r*t p) +
      (∑ p ∈ I3 x, ∑ r ∈ I4 x, f p*f r*(t p+t r-1)) := by
    simp only [semi,I0,I1,I2,I3,I4,window,DetectorSplit.rectangle,
      if_true,Bool.false_eq_true,if_false]
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun r hr => ?_
    rw [← split_region (t p) (t r) (f p*f r)]
    by_cases h : Region (t p) (t r)
    · have hp' := (mem_filter.mp hp).2
      have hr' := (mem_filter.mp hr).2
      have hn : p ≠ r := fun e => (support h).2.1.ne (congrArg t e)
      change (if Region (t p) (t r) then _ else _) = _
      rw [if_pos h,if_pos h,SecondStart.alpha_mul,
        eigen_coprime H I.F i hp'.pos hr'.pos ((Nat.coprime_primes hp' hr').mpr hn)]
      unfold f z t x X
      ring
    · exact (if_neg h).trans (if_neg h).symm
  rw [h,triangle,sub_eq_add_neg]
  congr 1
  · congr 1
    simp only [lin_eq,sum_mul]; simp only [mul_sum]
    exact sum_congr rfl fun p _ => sum_congr rfl fun r _ => by unfold f t x; ring
  · simp only [lin_eq,sum_mul]; simp only [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun p _ => sum_congr rfl fun r _ => by unfold f t x; ring


theorem diag_le (D : Ramanujan) (I : Instance) (i : Fin I.F.d) :
    |diag I i| ≤ 4 * (wm (X I) I.D I.D (I1 (X I)) 1 -
      wm (X I) I.D I.D (I1 (X I)) 0 / 2) := by
  simp only [diag,wm,sum_div,← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp',hl,_⟩ := I1_bounds hp
  have h := pow_le_pow_left₀ (abs_nonneg _) (D I.F i p hp') 2
  rw [sq_abs] at h
  have ht := sub_nonneg.mpr hl.le
  rw [abs_of_nonneg (mul_nonneg ht (sq_nonneg _)),z,wt]
  have hh := mul_le_mul_of_nonneg_left h (mul_nonneg ht (sq_nonneg (alpha I.D p)))
  linarith only [hh]

theorem diag_bound (E : PrimeEstimates) (D : Ramanujan)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hω : ∀ k i, 0 < weight (J k).F i) (hd : ∀ k, (J k).D = (J 0).D)
    (P : Finset ℕ) : Bound J P (fun k => diag (J k)) 0.62 := by
  have hm := self_windows (J 0).D E
  have h₁ := hm.one (1/2) 1 (by norm_num) (by norm_num) (by norm_num) false
  have h₂ := hm.zero (1/2) 1 (by norm_num) (by norm_num) (by norm_num) false
  have ht := ((h₁.sub (h₂.div_const 2)).const_mul 4).comp
    ((tendsto_rpow_atTop (by linarith only [dl.pos,dl.lt] : 0 < dl.a)).comp hw)
  have hl := ht.eventually (gt_mem_nhds
    (show (4:ℝ)*(1*(1-1/2)-1*log (1/(1/2))/2) < 0.62 by
      rw [show (1:ℝ)/(1/2)=2 by norm_num]; linarith [log_two_bounds.1]))
  intro f _ hf η hη
  filter_upwards [hl] with k hk
  apply le_add_of_le_of_nonneg _ hη.le
  rw [mean,mean,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hb := diag_le D (J k) i
  rw [hd k] at hb
  have hle : |diag (J k) i| ≤ 0.62 := hb.trans (le_of_lt hk)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) hle 3) (hf _ _)) (hω k i).le).trans_eq (by ring)


section
variable (E : PrimeEstimates) (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hω : ∀ k i, 0 < weight (J k).F i) (hd : ∀ k, (J k).D = (J 0).D)
include E H hh hw hω hd

theorem triangle_left (P : Finset ℕ) :
    HighOn J P (fun k i => |lin (J k) (I1 (X (J k))) 1 (-1/2) i|^6) (15 * 0.0483^3) := by
  have h := affine_high E H hh hw hω hd P 3 (1/2) 1 1 (-1/2) 0.0483 false
    (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith only [dl.pos,dl.lt])
    (by intro t hl hu; rw [abs_le]; constructor <;> linarith)
    (by rw [integral,show (1:ℝ)/(1/2) = 2 by norm_num]; linarith [log_two_bounds.2])
  rw [constants.2.1] at h
  exact h

theorem triangle_right (P : Finset ℕ) :
    HighOn J P (fun k i => |lin (J k) (I1 (X (J k))) 0 1 i|^6) (15 * 0.6932^3) := by
  have h := affine_high E H hh hw hω hd P 3 (1/2) 1 0 1 0.6932 false
    (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith only [dl.pos,dl.lt])
    (by intro t hl hu; rw [abs_le]; constructor <;> linarith)
    (by rw [integral,show (1:ℝ)/(1/2) = 2 by norm_num]; linarith [log_two_bounds.2])
  rw [constants.2.1] at h
  exact h

theorem separated_left (P : Finset ℕ) :
    HighOn J P (fun k i => |lin (J k) (I0 (X (J k))) 1 0 i|^12) (10395 * 0.125^6) := by
  have h := affine_high E H hh hw hω hd P 6 (1/100) (1/2) 1 0 0.125 true
    (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith only [dl.pos,dl.lt])
    (by intro t hl hu; rw [abs_le]; constructor <;> linarith)
    (by norm_num [integral])
  rw [constants.2.2] at h
  exact h

theorem separated_right (P : Finset ℕ) :
    HighOn J P (fun k i => |lin (J k) (I2 (X (J k))) 0 1 i|^4) (3 * 0.4055^2) := by
  have h := affine_high E H hh hw hω hd P 2 1 (3/2) 0 1 0.4055 false
    (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith only [dl.pos,dl.lt])
    (by intro t hl hu; rw [abs_le]; constructor <;> linarith)
    (by rw [integral,show ((3/2):ℝ)/1 = 3/2 by norm_num]; linarith [log_three_halves_bounds.2])
  rw [constants.1] at h
  exact h

theorem lower_shift (P : Finset ℕ) :
    HighOn J P (fun k i => |lin (J k) (I3 (X (J k))) 1 (-1/4) i|^6) (15 * 0.0121^3) := by
  have h := affine_high E H hh hw hω hd P 3 (1/4) (1/2) 1 (-1/4) 0.0121 false
    (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith only [dl.pos,dl.lt])
    (by intro t hl hu; rw [abs_le]; constructor <;> linarith)
    (by rw [integral,show ((1/2):ℝ)/(1/4) = 2 by norm_num]; linarith [log_two_bounds.2])
  rw [constants.2.1] at h
  exact h

theorem upper_mass (P : Finset ℕ) :
    HighOn J P (fun k i => |lin (J k) (I4 (X (J k))) 0 1 i|^6) (15 * 0.2877^3) := by
  have h := affine_high E H hh hw hω hd P 3 (3/4) 1 0 1 0.2877 false
    (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith only [dl.pos,dl.lt])
    (by intro t hl hu; rw [abs_le]; constructor <;> linarith)
    (by rw [integral,show (1:ℝ)/(3/4) = 4/3 by norm_num]; linarith [log_four_thirds_bounds.2])
  rw [constants.2.1] at h
  exact h

theorem lower_mass (P : Finset ℕ) :
    HighOn J P (fun k i => |lin (J k) (I3 (X (J k))) 0 1 i|^6) (15 * 0.6932^3) := by
  have h := affine_high E H hh hw hω hd P 3 (1/4) (1/2) 0 1 0.6932 false
    (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith only [dl.pos,dl.lt])
    (by intro t hl hu; rw [abs_le]; constructor <;> linarith)
    (by rw [integral,show ((1/2):ℝ)/(1/4) = 2 by norm_num]; linarith [log_two_bounds.2])
  rw [constants.2.1] at h
  exact h

theorem upper_shift (P : Finset ℕ) :
    HighOn J P (fun k i => |lin (J k) (I4 (X (J k))) 1 (-3/4) i|^6) (15 * 0.0056^3) := by
  have h := affine_high E H hh hw hω hd P 3 (3/4) 1 1 (-3/4) 0.0056 false
    (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith only [dl.pos,dl.lt])
    (by intro t hl hu; rw [abs_le]; constructor <;> linarith)
    (by rw [integral,show (1:ℝ)/(3/4) = 4/3 by norm_num]; linarith [log_four_thirds_bounds.2])
  rw [constants.2.1] at h
  exact h

end

theorem combined (E : PrimeEstimates) (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (D : Ramanujan) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hω : ∀ k i, 0 < weight (J k).F i) (hd : ∀ k, (J k).D = (J 0).D)
    (P : Finset ℕ) : Bound J P (fun k => semi (J k)) 2.04 := by
  have h₁ := product66 (C := 0.46) hω (triangle_left E H hh hw hω hd P)
    (triangle_right E H hh hw hω hd P) 0.0184 (by norm_num) (by norm_num)
  have h₂ := product124 (C := 0.65) hω (separated_left E H hh hw hω hd P)
    (separated_right E H hh hw hω hd P) 0.5325 (by norm_num) (by norm_num)
  have h₃ := product66 (C := 0.15) hω (lower_shift E H hh hw hω hd P)
    (upper_mass E H hh hw hω hd P) 0.0086 (by norm_num) (by norm_num)
  have h₄ := product66 (C := 0.16) hω (lower_mass E H hh hw hω hd P)
    (upper_shift E H hh hw hω hd P) 1377 (by norm_num) (by norm_num)
  have h₅ := neg_bound (diag_bound E D hw hω hd P)
  have h₆ := add_bound hω h₁ h₅ (by norm_num) (by norm_num)
  have h₇ := add_bound hω h₆ h₂ (by norm_num) (by norm_num)
  have h₈ := add_bound hω h₃ h₄ (by norm_num) (by norm_num)
  have ht := add_bound hω h₇ h₈ (by norm_num) (by norm_num)
  rw [show (0.46:ℝ)+0.62+0.65+(0.15+0.16)=2.04 by norm_num] at ht
  convert ht using 1
  funext k i
  exact decompose hh (J k) i

end Third

section
variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

theorem semiprime_third (J : ℕ → Instance) (E : PrimeEstimates)
    (H : Petersson.Inputs) (hh : SecondStart.Hecke) (D : Ramanujan)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hω : ∀ k i, 0 < weight (J k).F i) (hd : ∀ k, (J k).D = (J 0).D)
    (P : Finset ℕ) : SemiThird J P :=
  ⟨2.04^3,by norm_num,by norm_num,Third.combined E H hh D hw hω hd P⟩

end

/-- Theorem 1.1 in both measures, with the same lower bound for the
simultaneous strict size event. All detector estimates are derived. -/

theorem pair_of_transfer (R : ℕ → Pair) (E : PrimeEstimates)
    (H : SquareTrace.External) (F : Active.Fourier)
    (T : Inputs (fun k => (R k).F)) (D : Ramanujan)
    (hw : Tendsto (fun k => K (left R k)) atTop atTop)
    (h₁ : ∀ k, (R k).D₁ = (R 0).D₁) (h₂ : ∀ k, (R k).D₂ = (R 0).D₂)
    (d : MixedInput.AdditiveDavenport) :
    BothProbabilities R (fun k => (R k).simultaneous) ∧
      ∀ ε : ℝ, 0 < ε → BothProbabilities R (fun k => pairSize (R k) ε) := by
  apply pair_of_third R E H F T D hw h₁ h₂ d
  intro j hj
  exact ⟨semiprime_third (left R) E H.first.petersson H.hecke D hw T.pos h₁ _,
    semiprime_third (right R) E H.first.petersson H.hecke D hw T.pos h₂ _⟩


/-- Theorem 1.1 with the external trace and symmetric-square inputs displayed. -/
theorem theorem_1_1 (R : ℕ → Pair) (E : PrimeEstimates)
    (H : SquareTrace.External) (F : Active.Fourier) (D : Ramanujan)
    (hω : ∀ k i, 0 < weight (R k).F i)
    {L : ∀ k, Fin (R k).F.d → ℝ} {A : ℤ → ℝ}
    (heich : EichlerSelberg (fun k => (R k).F) A)
    (hsym : SymmetricSquare (fun k => (R k).F) L)
    (hw : Tendsto (fun k => K (left R k)) atTop atTop)
    (h₁ : ∀ k, (R k).D₁ = (R 0).D₁) (h₂ : ∀ k, (R k).D₂ = (R 0).D₂)
    (d : MixedInput.AdditiveDavenport) :
    BothProbabilities R (fun k => (R k).simultaneous) ∧
      ∀ ε : ℝ, 0 < ε → BothProbabilities R (fun k => pairSize (R k) ε) :=
  pair_of_transfer R E H F
    (from_formulas (left R) H.first.petersson hw hω heich hsym) D hw h₁ h₂ d

end QuadraticTwists.Arithmetic.Joint
