import Manin.EntropyAuxiliarySampleBridge
import Manin.EntropyAttainedFiber
import Manin.EntropyStageIndependence
import Manin.EntropyTelescoping

/-! Proposition 30.2, probability argument on the named sample. -/
namespace Manin

open Finset Real
open scoped Classical
noncomputable section

section Finite
variable {Ω A I J Z : Type} [Fintype Ω] [Fintype A] [Fintype I] [Fintype J]
  [Fintype Z] [DecidableEq A] [DecidableEq I] [DecidableEq J] [DecidableEq Z]

private theorem gain_mono {w : Ω → ℝ} (hw : ∀ s, 0 ≤ w s)
    (P : Ω → I) (F : Ω → J) (X : Ω → A)
    (h : ∀ s t, 0 < w s → 0 < w t → P s = P t → F s = F t) (u : ℝ) :
    entropyExcess w F X u ≤ entropyExcess w P X u := by
  rw [← entropy_excess_positive_support hw F X, ← entropy_excess_positive_support hw P X]
  let S := EntropyPositiveSupport w
  let Q := fun s : S => P s.val
  let G := fun s : S => F s.val
  by_cases hs : Nonempty S
  · let proj : I → J := fun i => if hi : ∃ s, Q s = i then G hi.choose else G hs.some
    have he : proj ∘ Q = G := by
      funext s
      simp only [Function.comp_apply, proj, dif_pos (show ∃ t, Q t = Q s from ⟨s, rfl⟩)]
      have hau : ∃ t, Q t = Q s := ⟨s,rfl⟩
      exact h _ _ hau.choose.property s.property hau.choose_spec
    have hm := entropy_refinement_mono (w := fun s : S => w s.val) (fun s : S => s.property) Q (fun s => X s.val) proj u
    rw [he] at hm
    exact hm
  · letI : IsEmpty (EntropyPositiveSupport w) := not_nonempty_iff.mp hs
    simp [entropyExcess]

omit [Fintype I] in
private theorem gain_equiv (w : Ω → ℝ) (e : Ω ≃ Ω) (he : ∀ s, w (e s) = w s)
    (F : Ω → I) (X : Ω → A) (hx : ∀ s, X (e s) = X s) (u : ℝ) :
    entropyExcess w F X u = entropyExcess w (F ∘ e) X u := by
  have hr (i : I) (x : A) :
      entropyRelative w (F ∘ e) X i x = entropyRelative w F X i x := by
    simp only [entropyRelative, sum_filter]
    congr 1 <;> apply Fintype.sum_equiv e <;> intro s <;> simp [hx, he]
  symm
  unfold entropyExcess
  apply Fintype.sum_equiv e
  intro s
  simp only [hr, Function.comp_apply, he]

omit [Fintype A] [Fintype I] in
/-- Conditioning on an independent positive-mass tuple does not affect
the observed law in a prefix cell, even when the prefix reads all copies. -/
theorem entropy_gain_conditional (p : Ω → ℝ) (v : Z → ℝ) (hv : ∀ z, 0 < v z)
    (hone : ∑ z, v z = 1) (P : Ω → I) (X : Ω → A) (i : I) (z : Z) (x : A) :
    entropyRelative (fun s : Ω × Z => p s.1 * v s.2)
      (fun s => (P s.1, s.2)) (fun s => X s.1) (i, z) x =
    entropyRelative (fun s : Ω × Z => p s.1 * v s.2)
      (fun s => P s.1) (fun s => X s.1) i x := by
  simp only [entropyRelative, sum_filter, Fintype.sum_prod_type, Prod.mk.injEq,
    and_iff_right_iff_imp, ite_and]
  simp only [← ite_sum_zero, sum_ite_eq', mem_univ, if_true, ← mul_sum, hone, mul_one]
  have aux (q : Prop) [Decidable q] (r : ℝ) : (if q then r * v z else 0) = (if q then r else 0) * v z := by split <;> simp
  simp only [aux, ← sum_mul]
  exact mul_div_mul_right _ _ (hv z).ne'

omit [Fintype I] in
private theorem gain_with_later (p : Ω → ℝ) (v : Z → ℝ) (hv : ∀ z, 0 < v z)
    (hone : ∑ z, v z = 1) (P : Ω → I) (X : Ω → A) (u : ℝ) :
    entropyExcess (fun s : Ω × Z => p s.1 * v s.2)
      (fun s => (P s.1, s.2)) (fun s => X s.1) u =
    entropyExcess (fun s : Ω × Z => p s.1 * v s.2)
      (fun s => P s.1) (fun s => X s.1) u := by
  simp only [entropyExcess, entropy_gain_conditional p v hv hone P X]

end Finite

variable {E A I J : Type} {d T n : ℕ} {B : Fin d → Type}
abbrev GainRaw (E : Type) {d : ℕ} (B : Fin d → Type) (T : ℕ) :=
  E × (Fin (T+1) → EntropyTail B)
abbrev GainPoint (E : Type) {d : ℕ} (B : Fin d → Type) (T n : ℕ) :=
  GainRaw E B T × (Fin n → Fin T)
abbrev GainSample (E : Type) {d : ℕ} (B : Fin d → Type) (T n : ℕ) :=
  EntropyAuxiliarySample E B T × (Fin n → Fin T)

def entropyGainSwap (a : Fin T) (s : GainPoint E B T n) : GainPoint E B T n :=
  ((s.1.1, fun j => s.1.2 (Equiv.swap (0 : Fin (T+1)) a.succ j)), s.2)

def gainRawMass (e : E → ℝ) (b : ∀ i, B i → ℝ) (s : GainRaw E B T) : ℝ :=
  e s.1 * ∏ j, ∏ i, b i (s.2 j i)

def gainPointMass (e : E → ℝ) (b : ∀ i, B i → ℝ) (s : GainPoint E B T n) : ℝ :=
  gainRawMass e b s.1 * (1 / T : ℝ) ^ n

def gainSampleMass (e : E → ℝ) (b : ∀ i, B i → ℝ) (s : GainSample E B T n) : ℝ :=
  entropyAuxiliaryWeight e b s.1 * (1 / T : ℝ) ^ n

def gainPoint (s : GainSample E B T n) : GainPoint E B T n :=
  ((s.1.earlier, s.1.tails), s.2)

def gainTag (F : Fin T → GainPoint E B T n → I) (s : GainSample E B T n) : Fin T × I :=
  (s.1.stage, F s.1.stage (gainPoint s))

variable [Fintype E] [∀ i, Fintype (B i)] [Fintype A] [Fintype I] [Fintype J]
  [DecidableEq A] [DecidableEq I] [DecidableEq J]

theorem entropy_gain_slice (e : E → ℝ) (b : ∀ i, B i → ℝ)
    (a : Fin T) (G : GainPoint E B T n → ℝ) :
    (∑ s : GainSample E B T n, if s.1.stage = a then
      gainSampleMass e b s * G (gainPoint s) else 0) =
    (∑ s, gainPointMass e b s * G s) / T := by
  simp only [Fintype.sum_prod_type, gainSampleMass, gainPointMass, gainRawMass, gainPoint]
  rw [sum_comm]
  trans ∑ z : Fin n → Fin T, ∑ x : E, ∑ y : Fin (T+1) → EntropyTail B,
    e x * (∏ j, ∏ i, b i (y j i)) / T * ((1 / T : ℝ)^n * G ((x,y),z))
  · apply sum_congr rfl
    intro z _
    simpa only [mul_assoc] using entropy_auxiliary_stage_slice e b
      (fun x y => (1 / T : ℝ)^n * G ((x,y),z)) a
  rw [sum_comm]
  simp only [sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  ring

omit [Fintype A] [Fintype I] in
private theorem gain_tag_relative (e : E → ℝ) (b : ∀ i, B i → ℝ)
    (F : Fin T → GainPoint E B T n → I) (X : GainPoint E B T n → A)
    (a : Fin T) (i : I) (x : A) :
    entropyRelative (gainSampleMass e b) (gainTag F) (X ∘ gainPoint) (a,i) x =
      entropyRelative (gainPointMass e b) (F a) X i x := by
  have aux (g : GainPoint E B T n → ℝ) :
      (∑ s : GainSample E B T n, if gainTag F s = (a,i) then
        gainSampleMass e b s * g (gainPoint s) else 0) =
      (∑ s, if F a s = i then gainPointMass e b s * g s else 0) / T := by
    rw [← show (∑ s, gainPointMass e b s * (if F a s = i then g s else 0)) =
        (∑ s, if F a s = i then gainPointMass e b s * g s else 0) by simp [mul_ite]]
    rw [← entropy_gain_slice e b a (fun s => if F a s = i then g s else 0)]
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : s.1.stage = a <;> simp [gainTag, hs, mul_ite]
  have h1 := aux (fun s => if X s = x then 1 else 0)
  have h2 := aux (fun _ => 1)
  simp only [mul_ite, mul_one, mul_zero] at h1 h2
  simp only [entropyRelative, sum_filter, Function.comp_apply]
  rw [h1, h2, div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt a.isLt)))]

omit [Fintype I] in
private theorem gain_tag_excess (e : E → ℝ) (b : ∀ i, B i → ℝ)
    (F : Fin T → GainPoint E B T n → I) (X : GainPoint E B T n → A) (u : ℝ) :
    entropyExcess (gainSampleMass e b) (gainTag F) (X ∘ gainPoint) u =
      (∑ a, entropyExcess (gainPointMass e b) (F a) X u) / T := by
  unfold entropyExcess
  rw [← sum_fiberwise univ (fun s : GainSample E B T n => s.1.stage), sum_div]
  refine sum_congr rfl fun a _ => ?_
  let g := fun s => ∑ x, max (entropyRelative (gainPointMass e b) (F a) X (F a s) x - u) 0
  have h := entropy_gain_slice e b a g
  simp only [g, mul_sum] at h
  rw [← h, ← sum_filter]
  refine sum_congr rfl fun s hs => ?_
  have hh : gainTag F s = (a,F a (gainPoint s)) := by
    simp [gainTag, (mem_filter.mp hs).2]
  simp only [hh, gain_tag_relative]

variable (e : E → ℝ) (b : ∀ i, B i → ℝ) (P : ℕ → GainRaw E B T → I)
  (D : Fin T → GainPoint E B T n → J) (X : E → A)

def gainFine (a : Fin T) (s : GainPoint E B T n) := (P a s.1, D a s)

def gainCoarse (s : GainSample E B T n) := (s.1.stage, P s.1.stage (gainPoint s).1)

def gainDelta (u : ℝ) :=
  entropyExcess (gainSampleMass e b) (gainTag (gainFine P D)) (fun s => X s.1.earlier) u -
  entropyExcess (gainSampleMass e b) (gainCoarse (n := n) P) (fun s => X s.1.earlier) u

def gainPrefix (n : ℕ) (u : ℝ) (a : ℕ) :=
  entropyExcess (gainPointMass e b : GainPoint E B T n → ℝ)
    (fun s => P a s.1) (fun s => X s.1.1) u

def GainReplay : Prop :=
  ∀ (a : Fin T) (s t : GainPoint E B T n), 0 < gainPointMass e b s →
    0 < gainPointMass e b t → (P (a.val+1) s.1, s.2) = (P (a.val+1) t.1, t.2) →
      gainFine P D a (entropyGainSwap a s) = gainFine P D a (entropyGainSwap a t)

variable (hT : 0 < T) (he : ∀ x, 0 ≤ e x) (hb : ∀ i x, 0 ≤ b i x)
  (he1 : ∑ x, e x = 1) (hb1 : ∀ i, ∑ x, b i x = 1) (hr : GainReplay e b P D)

include he hb in
omit [Fintype E] [∀ i, Fintype (B i)] in
private theorem gain_point_nonneg (s : GainPoint E B T n) : 0 ≤ gainPointMass e b s :=
  mul_nonneg (mul_nonneg (he _) (prod_nonneg fun _ _ => prod_nonneg fun _ _ => hb _ _))
    (by positivity)

include hT he1 hb1 in
private theorem gain_point_one :
    ∑ s : GainPoint E B T n, gainPointMass e b s = 1 := by
  have h : (∑ t : EntropyTail B, ∏ i, b i (t i)) = 1 := by
    rw [← Fintype.prod_sum]; simp [hb1]
  have hh : (∑ y : Fin (T+1) → EntropyTail B, ∏ j, ∏ i, b i (y j i)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin (T+1)) (y : EntropyTail B) => ∏ i, b i (y i))]
    simp [h]
  have hl : (∑ _ : Fin n → Fin T, (1 / T : ℝ)^n) = 1 := by
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, ← mul_pow]
    simp [hT.ne']
  simp only [gainPointMass, gainRawMass, Fintype.sum_prod_type, ← mul_sum, hl, mul_one, hh, he1]

include hT he hb hr in
theorem entropy_gain_average (u : ℝ) :
    gainDelta e b P D X u ≤
      (∑ a ∈ range T, (gainPrefix e b P X n u (a+1) - gainPrefix e b P X n u a)) / T := by
  let f := fun s : GainPoint E B T n => X s.1.1
  change entropyExcess (gainSampleMass e b) (gainTag (gainFine P D)) (f ∘ gainPoint) u -
    entropyExcess (gainSampleMass e b) (gainTag (fun a : Fin T => fun s : GainPoint E B T n => P a s.1)) (f ∘ gainPoint) u ≤ _
  rw [gain_tag_excess e b (gainFine P D) f u,
      gain_tag_excess e b (fun a : Fin T => fun s : GainPoint E B T n => P a s.1) f u,
      ← sub_div, ← sum_sub_distrib, ← Fin.sum_univ_eq_sum_range]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sum_le_sum fun a _ => sub_le_sub ?_ (le_refl _)
  let τ : GainPoint E B T n ≃ GainPoint E B T n :=
    (show Function.Involutive (entropyGainSwap (n := n) (E := E) (B := B) a) from by
      intro s
      simp [entropyGainSwap, Equiv.swap_apply_self]).toPerm
  have hm (s : GainPoint E B T n) : gainPointMass e b (τ s) = gainPointMass e b s := by
    change gainPointMass e b (entropyGainSwap a s) = _
    unfold gainPointMass gainRawMass entropyGainSwap
    simp only
    rw [Equiv.prod_comp (Equiv.swap (0 : Fin (T+1)) a.succ)
      (fun j => ∏ i, b i (s.1.2 j i))]
  rw [gain_equiv (gainPointMass e b) τ hm (gainFine P D a) f (fun _ => rfl) u]
  refine (gain_mono (gain_point_nonneg e b he hb)
    (fun s : GainPoint E B T n => (P (a.val+1) s.1, s.2))
    (gainFine P D a ∘ τ) f (hr a) u).trans_eq ?_
  exact gain_with_later (gainRawMass e b) (fun _ : Fin n → Fin T => (1 / T : ℝ)^n)
    (fun _ => by positivity) (by
      simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, ← mul_pow]
      simp [hT.ne']) (P (a.val+1)) (fun s => X s.1) u


include hT he hb he1 hb1 hr in
theorem entropy_gain_increment {u : ℝ} (hu : 0 ≤ u) :
    gainDelta e b P D X u ≤ min 1 ((Fintype.card A : ℝ) * u) / T := by
  let g := gainPrefix e b P X n u
  have bounds (a : ℕ) : 0 ≤ 1 - g a ∧ 1 - g a ≤ min 1 ((Fintype.card A : ℝ) * u) := by
    let w : GainPoint E B T n → ℝ := gainPointMass e b
    have hn := gain_point_nonneg (T := T) (n := n) e b he hb
    unfold g gainPrefix
    rw [← entropy_excess_positive_support hn]
    exact entropy_excess_bounds (w := fun z : EntropyPositiveSupport w => w z.val)
      (fun z => z.property) _ _ (entropy_positive_support_mass_one hn
        (gain_point_one e b hT he1 hb1)) hu
  apply entropy_excess_increment T (Fintype.card A) hT u _ (fun a => g a - g 0)
  · simp
  · linarith [(bounds T).1, (bounds 0).2]
  simp only [sub_sub_sub_cancel_right]
  exact entropy_gain_average e b P D X hT he hb hr u

/-- A geometric majorant on the whole grid. -/
theorem entropy_gain_grid {t m : ℝ} (ht : 0 < t) (hm : 1 ≤ m) :
    Summable (fun k => min 1 (m * entropyGrid t k)) ∧
    (∑' k, min 1 (m * entropyGrid t k)) ≤ 12 * log (2*m) / entropyStep t := by
  let L := 1 + log m
  let δ := entropyStep t / L
  have hh := entropy_step_pos ht
  have hl : 1 ≤ L := le_add_of_nonneg_right (log_nonneg hm)
  have hl0 : 0 < L := by linarith
  have hd : 0 < δ := div_pos hh hl0
  have hd1 : δ ≤ 1 := (div_le_iff₀ hl0).mpr (by
    have hh1 : entropyStep t ≤ 1 / 4 := div_le_div_of_nonneg_right (min_le_right t 1) (by norm_num)
    linarith only [hh1, hl])
  have he := exp_lt_one_iff.mpr (neg_lt_zero.mpr hd)
  have hg := summable_geometric_of_lt_one (exp_pos (-δ)).le he
  have hmaj (k : ℕ) : min 1 (m * entropyGrid t k) ≤ exp 1 * exp (-δ)^k := by
    rw [← exp_nat_mul, ← exp_add]
    have hx : (k : ℝ) * δ * L = (k : ℝ) * entropyStep t := by
      rw [mul_assoc, show δ * L = entropyStep t by exact div_mul_cancel₀ _ hl0.ne']
    by_cases hk : (k : ℝ) * δ ≤ 1
    · exact (min_le_left _ _).trans (one_le_exp_iff.mpr (by linarith))
    apply (min_le_right _ _).trans
    unfold entropyGrid
    rw [← exp_log (show 0 < m by linarith), ← exp_add]
    apply exp_le_exp.mpr
    have hu := mul_nonneg (sub_nonneg.mpr (le_of_not_ge hk)) (sub_nonneg.mpr hl)
    unfold L at hu hx
    linarith
  have hs := Summable.of_nonneg_of_le (fun k => le_min zero_le_one
    (mul_nonneg (show 0 ≤ m by linarith) (exp_pos _).le)) hmaj (hg.mul_left _)
  refine ⟨hs,(hs.tsum_le_tsum hmaj (hg.mul_left _)).trans ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (exp_pos _).le he]
  have hd2 : δ ≤ 2 * (1 - exp (-δ)) := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp δ) (exp_pos (-δ)).le
    rw [← exp_add, add_neg_cancel, exp_zero] at h
    nlinarith [mul_le_mul_of_nonneg_right hd1 (sub_nonneg.mpr he.le)]
  have hL : L ≤ 2 * log (2*m) := by
    rw [log_mul (by norm_num) (show m ≠ 0 by linarith)]
    unfold L
    linarith [log_two_gt_d9, log_nonneg hm]
  calc
    _ ≤ 3 * (2 / δ) := by
      have hpos := sub_pos.mpr he
      apply mul_le_mul (by linarith [exp_one_lt_d9]) _ (by positivity) (by norm_num)
      rw [← one_div, div_le_div_iff₀ hpos hd]
      linarith
    _ = 6 * L / entropyStep t := by unfold δ; field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hh.le

def gainBad (t : ℝ) (s : GainSample E B T n) : Prop :=
  exp t * entropyRelative (gainSampleMass e b) (gainCoarse (n := n) P)
    (fun z => X z.1.earlier) (gainCoarse (n := n) P s) (X s.1.earlier) <
  entropyRelative (gainSampleMass e b) (gainTag (gainFine P D))
    (fun z => X z.1.earlier) (gainTag (gainFine P D) s) (X s.1.earlier)

include hT he hb he1 hb1 hr in
theorem entropy_gain_stage {t : ℝ} (ht : 0 < t) :
    (∑ s, if gainBad e b P D X t s then gainSampleMass e b s else 0) ≤
      192 * log (2 * (Fintype.card A : ℝ)) / (T * t * min t 1) := by
  let w : GainSample E B T n → ℝ := gainSampleMass e b
  have hw (s : GainSample E B T n) : 0 ≤ w s := by
    exact mul_nonneg (div_nonneg (mul_nonneg (he _)
      (prod_nonneg fun _ _ => prod_nonneg fun _ _ => hb _ _)) (Nat.cast_nonneg _))
      (by positivity)
  have hone : ∑ s, w s = 1 := by
    have hl : (∑ _ : Fin n → Fin T, (1 / T : ℝ)^n) = 1 := by
      simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, ← mul_pow]
      simp [hT.ne']
    simp only [w, gainSampleMass, Fintype.sum_prod_type, ← mul_sum, hl, mul_one]
    exact entropy_auxiliary_weight_sum e b hT he1 hb1
  have hm : (1 : ℝ) ≤ Fintype.card A := by
    haveI : Nonempty A := by
      by_contra ha
      haveI : IsEmpty E := ⟨fun x => ha ⟨X x⟩⟩
      simp at he1
    exact_mod_cast Fintype.card_pos (α := A)
  let F := gainTag (gainFine P D)
  let Y := fun s : GainSample E B T n => X s.1.earlier
  let proj := fun z : Fin T × I × J => (z.1, z.2.1)
  have hlemma : t * (∑ s, if gainBad e b P D X t s then w s else 0) ≤
      4 * ∑' k, gainDelta e b P D X (entropyGrid t k) :=
    entropy_refinement_nonneg hw hone F Y proj ht
  obtain ⟨hs,hg⟩ := entropy_gain_grid ht hm
  have hnn (k : ℕ) : 0 ≤ gainDelta e b P D X (entropyGrid t k) :=
    sub_nonneg.mpr (gain_mono hw F (proj ∘ F) Y
      (fun _ _ _ _ h => congrArg proj h) _)
  have hbd (k : ℕ) := entropy_gain_increment e b P D X hT he hb he1 hb1 hr
    (u := entropyGrid t k) (exp_pos _).le
  have hsum := Summable.of_nonneg_of_le hnn hbd (hs.div_const T)
  have hle := hlemma.trans (mul_le_mul_of_nonneg_left
    (hsum.tsum_le_tsum hbd (hs.div_const T)) (by norm_num))
  rw [tsum_div_const] at hle
  have hmin := lt_min ht zero_lt_one
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < T * t * min t 1)).mpr
  have hh := (le_div_iff₀ (entropy_step_pos ht)).mp hg
  unfold entropyStep at hh
  rw [← mul_div_assoc] at hle
  have hle' := (le_div_iff₀ (Nat.cast_pos.mpr hT : (0:ℝ) < T)).mp hle
  change (∑ s, if gainBad e b P D X t s then w s else 0) * _ ≤ _
  linarith [mul_le_mul_of_nonneg_right hle' hmin.le]

/-- The finite data may vary with b. One map per stage from a common
law is enough for the union bound. No independence across b is used. -/
structure GainStage (Ω A : Type) (T : ℕ) where
  d : ℕ
  n : ℕ
  E : Type
  B : Fin d → Type
  I : Type
  J : Type
  [fe : Fintype E]
  [fb : ∀ i, Fintype (B i)]
  [fi : Fintype I]
  [fj : Fintype J]
  early : E → ℝ
  block : ∀ i, B i → ℝ
  prefixMap : ℕ → GainRaw E B T → I
  extra : Fin T → GainPoint E B T n → J
  observe : E → A
  read : Ω → GainSample E B T n
  early_nonneg : ∀ x, 0 ≤ early x
  block_nonneg : ∀ i x, 0 ≤ block i x
  early_one : ∑ x, early x = 1
  block_one : ∀ i, ∑ x, block i x = 1

attribute [local instance] GainStage.fe GainStage.fb GainStage.fi GainStage.fj

variable {Ω K : Type} [Fintype Ω] [Fintype K]

def GainStage.bad (S : GainStage Ω A T) (t : ℝ) (ω : Ω) :=
  gainBad S.early S.block S.prefixMap S.extra S.observe t (S.read ω)

def GainStage.law (S : GainStage Ω A T) (w : Ω → ℝ) : Prop :=
  ∀ g : GainSample S.E S.B T S.n → ℝ,
    (∑ ω, w ω * g (S.read ω)) = ∑ s, gainSampleMass S.early S.block s * g s

include hT in
/-- (30.4) for any common sample with the prescribed stage laws and replay.
The cardinality comparison is separated from the probability argument. -/
theorem entropy_gain_union (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (S : K → GainStage Ω A T) (hlaw : ∀ k, (S k).law w)
    (hreplay : ∀ k, GainReplay (S k).early (S k).block (S k).prefixMap (S k).extra)
    {C Q : ℝ} (hcard : log (2 * (Fintype.card A : ℝ)) ≤ C * log (2 * Q))
    {t : ℝ} (ht : 0 < t) :
    (∑ ω, if ∃ k, (S k).bad t ω then w ω else 0) ≤
      (Fintype.card K : ℝ) * 192 * C * log (2 * Q) / (T * t * min t 1) := by
  have hstage (k : K) :
      (∑ ω, if (S k).bad t ω then w ω else 0) ≤
      192 * (C * log (2 * Q)) / (T * t * min t 1) := by
    let s := S k
    have h := entropy_gain_stage s.early s.block s.prefixMap s.extra s.observe hT
      s.early_nonneg s.block_nonneg s.early_one s.block_one (hreplay k) ht
    have hpush := hlaw k (fun z => if gainBad s.early s.block s.prefixMap s.extra
      s.observe t z then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at hpush
    exact hpush.trans_le (h.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcard (by norm_num)) (by positivity)))
  calc
    _ ≤ ∑ ω, ∑ k, if (S k).bad t ω then w ω else 0 := by
      refine sum_le_sum fun ω _ => ?_
      have hn (k : K) (_ : k ∈ univ) : 0 ≤ (if (S k).bad t ω then w ω else 0) := by
        split <;> simp [hw]
      split_ifs with h
      · obtain ⟨k,hk⟩ := h
        simpa only [if_pos hk] using single_le_sum hn (mem_univ k)
      · exact sum_nonneg hn
    _ ≤ ∑ _ : K, 192 * (C * log (2 * Q)) / (T * t * min t 1) := by
      rw [sum_comm]
      exact sum_le_sum fun k _ => hstage k
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

#print axioms entropy_gain_conditional
#print axioms entropy_gain_slice
#print axioms entropy_gain_average
#print axioms entropy_gain_increment
#print axioms entropy_gain_grid
#print axioms entropy_gain_stage
#print axioms entropy_gain_union

end
end Manin
