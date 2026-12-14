import QuadraticTwists.QuadraticWindow

/-! # Transport of the quadratic traces through fixed local indices in §16 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.WalkTrace
open Finset Real Filter Topology Sieve TraceError PrimeMoment ShortGaussian
open Sieve.MixedTransport HarmonicBox

/-- Coefficient of the offset in the logarithmic square trace. -/
def slope (J : Instance) (n : ℕ) := 4 * cq J.D * alpha J.D n * tau n

variable {s : ℕ} {T P : Finset ℕ}

theorem square_shift (J : Instance) (hs : 0 < s) (n : ℕ) (hn : 0 < n)
    (hc : s.Coprime n) :
    squareMain J (s*n) = alpha J.D s * tau s *
      (squareMain J n - log s / 2 * slope J n) := by
  have ht : tau (s*n) = tau s * tau n := by
    simp only [tau,← Nat.map_div_right_divisors,Finset.card_map,
      hc.card_divisors_mul,Nat.cast_mul]
  have he (m : ℕ) : squareMain J m = slope J m * (Cq J - log m/2) := by
    unfold squareMain slope alpha
    ring
  rw [he,he,slope,ht,SecondStart.alpha_mul,Nat.cast_mul,log_mul (by positivity) (by positivity)]
  unfold slope
  ring

/-- The local index is inert under every up and down step outside its support. -/
theorem act_shift (hp : ∀ p ∈ T, Nat.Prime p ∧ p.Coprime s)
    (a : ℕ → ℝ) (u v : ℝ) (f g : ℕ → ℝ)
    (h : ∀ n : ℕ, 0 < n → s.Coprime n → f (s*n) = u * (f n - v * g n))
    (i n : ℕ) (hn : 0 < n) (hc : s.Coprime n) :
    act T a i f (s*n) = u * (act T a i f n - v * act T a i g n) := by
  induction i generalizing n with
  | zero => exact h n hn hc
  | succ i ih =>
    simp only [act,step,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun p hpt => ?_
    obtain ⟨hpr,hps⟩ := hp p hpt
    have hd : p ∣ s*n ↔ p ∣ n :=
      ⟨hps.dvd_of_dvd_mul_left,fun hpn => dvd_mul_of_dvd_right hpn _⟩
    rw [mul_left_comm p s n,ih _ (Nat.mul_pos hpr.pos hn) (hps.symm.mul_right hc)]
    simp only [hd]
    by_cases hm : p ∣ n
    · rw [if_pos hm,if_pos hm,if_pos hm,Nat.mul_div_assoc s hm,
        ih _ (Nat.div_pos (Nat.le_of_dvd hn hm) hpr.pos)
          (hc.of_dvd_right (Nat.div_dvd_of_dvd hm))]
      ring
    · simp only [if_neg hm]
      ring

theorem applied_shift (J : Instance) (D E : Twist) (i j : ℕ)
    (hs : LocalIndex P s) (n : ℕ) (hn : 0 < n) (hc : s.Coprime n) :
    applied J P D E i j (squareMain J) (s*n) = alpha J.D s * tau s *
      (applied J P D E i j (squareMain J) n - log s / 2 * applied J P D E i j (slope J) n) := by
  have hp : ∀ p ∈ supportSet P (K J), Nat.Prime p ∧ p.Coprime s := by
    intro p h
    obtain ⟨ha,hb⟩ := mem_sdiff.mp h
    have hpr := (mem_filter.mp ha).2
    exact ⟨hpr,hpr.coprime_iff_not_dvd.mpr fun hd => hb (hs.2 p hpr hd)⟩
  exact act_shift hp _ _ _ _ _ (act_shift hp _ _ _ _ _ (square_shift J hs.1) j) i n hn hc

variable (A : Sieve.Box) (D E : Twist) (i j : ℕ)

def scalar (f : ℕ → ℝ) :=
  mainTerm A A {1} (fun _ => 1) D E i j f

theorem main_shift (hs : LocalIndex A.P s) :
    mainTerm A A {s} (fun _ => 1) D E i j (squareMain A.J) =
      alpha A.J.D s * tau s * (scalar A D E i j (squareMain A.J) -
        log s / 2 * scalar A D E i j (slope A.J)) := by
  simp only [scalar,mainTerm,form,sum_singleton,one_mul,← mul_div_assoc,← sub_div]
  congr 1
  simp only [paired,contract,one_mul,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => sum_congr rfl fun b hb => ?_
  obtain ⟨_,_,hn,hc⟩ := SharpDiagonal.reduced (ix_pos A m) (ix_pos A n)
    (local_index_coprime A m hs.2) (local_index_coprime A n hs.2) hb
  rw [applied_shift _ _ _ _ _ hs _ hn hc]
  ring

open SharpDiagonal

theorem offset_eval (C : ℝ) :
    scalar A D E 0 0 (piece A.J.D C) =
      (C * A.normalizer + Squarefree.logTerm A.p A.X) / (4*A.normalizer*A.normalizer) := by
  simp only [scalar,mainTerm,form,sum_singleton,one_mul,applied,insertPair,act,paired,contract]
  rw [Box.normalizer,← Squarefree.quadratic A.p A.prime_gt]
  simp_rw [← diag_eq_kernel]
  rfl

theorem slope_zero :
    scalar A D E 0 0 (slope A.J) = cq A.J.D / A.normalizer := by
  have he : scalar A D E 0 0 (slope A.J) = 4 * cq A.J.D *
      (scalar A D E 0 0 (piece A.J.D 1) - scalar A D E 0 0 (piece A.J.D 0)) := by
    simp only [scalar,mainTerm,form,sum_singleton,one_mul,applied,insertPair,act,
      ← sub_div,← mul_div_assoc]
    congr 1
    simp only [paired,contract,one_mul,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => sum_congr rfl fun b _ => ?_
    unfold slope piece
    ring
  rw [he,offset_eval,offset_eval]
  by_cases h : A.normalizer = 0
  · simp [h]
  field_simp
  ring

variable (J : ℕ → Instance) (P : Finset ℕ) {a : ℝ}

theorem slope_zero_limit (H : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (ha : 0 < a) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hd : ∀ k, (J k).D = (J 0).D) :
    Tendsto (fun k => scalar (box (J k) P a) D E 0 0 (slope (J k))) atTop (𝓝 0) := by
  have hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ ((J 0).D.q:ℝ)*K (J k)^(0:ℝ) := by
    filter_upwards with k
    rw [hd k,rpow_zero,mul_one]
  have hm : 0 < ((J 0).D.q:ℝ) := by exact_mod_cast (J 0).D.positive
  have hb := lower_normalizer_excluding J P H hp ha le_rfl hm
    (by norm_num : (0:ℝ) < 1/2) hw hq
  have ht : Tendsto (fun k => (box (J k) P a).normalizer) atTop atTop :=
    tendsto_atTop_mono' _ hb ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1-1/2)).comp
      (Real.tendsto_log_atTop.comp hw))
  apply ((tendsto_const_nhds (x := cq (J 0).D)).div_atTop ht).congr
  intro k
  change _ = scalar (box (J k) P a) D E 0 0 (slope (box (J k) P a).J)
  rw [slope_zero]
  change _ = cq (J k).D / _
  rw [hd k]

open Gaussian

def unitComparison (a : ℝ) : Prop :=
  ∀ i j, Tendsto (fun k => let A := box (J k) P a
    scalar A D E i j (squareMain (J k)) -
      wick i * wick j * scalar A D E 0 0 (squareMain (J k))) atTop (𝓝 0)

/-- Only needed when a local index has a nonzero logarithmic coefficient. -/
def slopeDecay (a : ℝ) : Prop :=
  ∀ i j, Tendsto (fun k => scalar (box (J k) P a) D E i j (slope (J k))) atTop (𝓝 0)

def shiftCoeff (D : Twist) (s : ℕ) := alpha D s * tau s * (log s / 2)

theorem stable_iff_unit (H : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (ha : 0 < a) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hd : ∀ k, (J k).D = (J 0).D) :
    Stable J J P a D E (fun k => squareMain (J k)) ↔
      unitComparison D E J P a ∧
      ((∃ s, LocalIndex P s ∧ shiftCoeff (J 0).D s ≠ 0) → slopeDecay D E J P a) := by
  have hz := slope_zero_limit D E J P H hp ha hw hd
  have eq (i j s : ℕ) (hs : LocalIndex P s) (k : ℕ) :
      let B := box (J k) P a
      mainTerm B B {s} (fun _ => 1) D E i j (squareMain (J k)) -
        wick i * wick j * mainTerm B B {s} (fun _ => 1) D E 0 0 (squareMain (J k)) =
      alpha (J 0).D s * tau s *
        (scalar B D E i j (squareMain (J k)) - wick i * wick j * scalar B D E 0 0 (squareMain (J k))) -
      shiftCoeff (J 0).D s *
        (scalar B D E i j (slope (J k)) - wick i * wick j * scalar B D E 0 0 (slope (J k))) := by
    intro B
    have h (l m : ℕ) := main_shift B D E l m (s := s) (show LocalIndex B.P s from hs)
    change mainTerm B B _ _ _ _ _ _ (squareMain B.J) -
      _ * mainTerm B B _ _ _ _ _ _ (squareMain B.J) = _
    rw [h,h]
    unfold shiftCoeff
    rw [show B.J.D = (J 0).D from hd k]
    change _ = _ * (scalar B D E i j (squareMain B.J) - _ * scalar B D E 0 0 (squareMain B.J)) -
      _ * (scalar B D E i j (slope B.J) - _ * scalar B D E 0 0 (slope B.J))
    ring
  constructor
  · intro h
    have hu : unitComparison D E J P a := fun i j => h i j 1
      ⟨one_pos,fun p hpr hdv => False.elim (hpr.ne_one (Nat.eq_one_of_dvd_one hdv))⟩
    refine ⟨hu, ?_⟩
    rintro ⟨s,hs,hn⟩ i j
    have ht := (((hu i j).const_mul (alpha (J 0).D s * tau s)).sub
      (h i j s hs)).div_const (shiftCoeff (J 0).D s)
    have hv := ht.add (hz.const_mul (wick i * wick j))
    simp only [mul_zero,sub_zero,zero_div,add_zero] at hv
    apply hv.congr
    intro k
    rw [eq i j s hs k,sub_sub_cancel,mul_div_cancel_left₀ _ hn,sub_add_cancel]
  · rintro ⟨hu,hdc⟩ i j s hs
    have ht := (hu i j).const_mul (alpha (J 0).D s * tau s)
    by_cases hn : shiftCoeff (J 0).D s = 0
    · rw [mul_zero] at ht
      apply ht.congr
      intro k
      rw [eq i j s hs k,hn,zero_mul,sub_zero]
    have hv := ht.sub (((hdc ⟨s,hs,hn⟩ i j).sub (hz.const_mul (wick i * wick j))).const_mul
      (shiftCoeff (J 0).D s))
    simp only [mul_zero,sub_zero] at hv
    exact hv.congr fun k => (eq i j s hs k).symm

/-- The mixed trace is multiplicative up to its constant, with no logarithmic shift. -/
theorem mixed_applied_shift (R : Pair) (hs : LocalIndex P s)
    (n : ℕ) (hn : 0 < n) (hc : s.Coprime n) :
    applied (first R) P D E i j (mixedMain R) (s*n) =
      crossCoeff R.D₁ R.D₂ s * applied (first R) P D E i j (mixedMain R) n := by
  have hp : ∀ p ∈ supportSet P (K (first R)), Nat.Prime p ∧ p.Coprime s := by
    intro p h
    obtain ⟨ha,hb⟩ := mem_sdiff.mp h
    have hpr := (mem_filter.mp ha).2
    exact ⟨hpr,hpr.coprime_iff_not_dvd.mpr fun hd => hb (hs.2 p hpr hd)⟩
  have he (m : ℕ) (_ : 0 < m) (hm : s.Coprime m) : mixedMain R (s*m) =
      crossCoeff R.D₁ R.D₂ s * (mixedMain R m - 0 * mixedMain R m) := by
    rw [mixedMain_eq,mixedMain_eq,crossCoeff_coprime _ _ hm]
    ring
  simpa only [zero_mul,sub_zero] using
    act_shift hp (ShortGaussian.coeff D (K (first R))) _ _ _ _
      (act_shift hp (ShortGaussian.coeff E (K (first R))) _ _ _ _ he j) i n hn hc

theorem mixed_main_shift (R : Pair) (a : ℝ) (hs : LocalIndex P s) :
    let B := box (first R) P a
    let C := box (second R) P a
    mainTerm B C {s} (fun _ => 1) D E i j (mixedMain R) =
      crossCoeff R.D₁ R.D₂ s * mainTerm B C {1} (fun _ => 1) D E i j (mixedMain R) := by
  intro B C
  simp only [mainTerm,form,sum_singleton,one_mul,← mul_div_assoc]
  congr 1
  simp only [paired,contract,one_mul,mul_sum]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => sum_congr rfl fun b hb => ?_
  obtain ⟨_,_,hn,hc⟩ := SharpDiagonal.reduced (ix_pos B m) (ix_pos C n)
    (local_index_coprime B m hs.2) (local_index_coprime C n hs.2) hb
  have h : applied B.J B.P D E i j (mixedMain R) (s*_) =
      crossCoeff R.D₁ R.D₂ s * applied B.J B.P D E i j (mixedMain R) _ :=
    mixed_applied_shift D E i j P R hs _ hn hc
  rw [h]
  ring

variable (U : ℕ → Pair)

def mixedUnit (a : ℝ) : Prop :=
  ∀ i j, Tendsto (fun k => let B := box (first (U k)) P a
    let C := box (second (U k)) P a
    mainTerm B C {1} (fun _ => 1) D E i j (mixedMain (U k)) -
      wick i * wick j * mainTerm B C {1} (fun _ => 1) D E 0 0 (mixedMain (U k))) atTop (𝓝 0)

theorem mixed_stable_iff_unit (h₁ : ∀ k, (U k).D₁ = (U 0).D₁)
    (h₂ : ∀ k, (U k).D₂ = (U 0).D₂) :
    Stable (Joint.left U) (Joint.right U) P a D E (fun k => mixedMain (U k)) ↔
      mixedUnit D E P U a := by
  constructor
  · exact fun h i j => h i j 1
      ⟨one_pos,fun p hpr hdv => False.elim (hpr.ne_one (Nat.eq_one_of_dvd_one hdv))⟩
  intro h i j s hs
  have ht := (h i j).const_mul (crossCoeff (U 0).D₁ (U 0).D₂ s)
  rw [mul_zero] at ht
  apply ht.congr
  intro k
  simp only [Joint.left,Joint.right]
  rw [mixed_main_shift D E i j P (U k) a hs,mixed_main_shift D E 0 0 P (U k) a hs,h₁ k,h₂ k]
  ring

/-- The two scalar conditions for one square, including the degenerate case. -/
def squareUnit (a : ℝ) : Prop :=
  unitComparison D E J P a ∧
    ((∃ s, LocalIndex P s ∧ shiftCoeff (J 0).D s ≠ 0) → slopeDecay D E J P a)

theorem comparisons_iff_units (H : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (ha : 0 < a) (hw : Tendsto (fun k => K (first (U k))) atTop atTop)
    (h₁ : ∀ k, (U k).D₁ = (U 0).D₁) (h₂ : ∀ k, (U k).D₂ = (U 0).D₂) :
    Comparisons U P a ↔
      squareUnit (U 0).D₁ (U 0).D₂ (Joint.left U) P a ∧
      squareUnit (U 0).D₁ (U 0).D₂ (Joint.right U) P a ∧
      mixedUnit (U 0).D₁ (U 0).D₂ P U a := by
  have hx := stable_iff_unit (U 0).D₁ (U 0).D₂ (Joint.left U) P H hp ha hw h₁
  have hy := stable_iff_unit (U 0).D₁ (U 0).D₂ (Joint.right U) P H hp ha hw h₂
  have hm := mixed_stable_iff_unit (a := a) (U 0).D₁ (U 0).D₂ P U h₁ h₂
  exact ⟨fun h => ⟨hx.mp h.xx,hy.mp h.ww,hm.mp h.xw⟩,
    fun ⟨x,y,z⟩ => ⟨hx.mpr x,hy.mpr y,hm.mpr z⟩⟩

end QuadraticTwists.Arithmetic.Joint.WalkTrace
