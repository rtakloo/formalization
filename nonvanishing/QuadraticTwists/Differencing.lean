import QuadraticTwists.Lattice

/-! # Finite van der Corput differencing with an invariant weight

Average the translates before applying Cauchy–Schwarz on the ambient
rectangle. This removes the weight from every autocorrelation. -/
noncomputable section
namespace QuadraticTwists.Lattice
open Finset ComplexConjugate

namespace Difference

variable {s T : Finset Pt} {d : Pt} {H : ℕ} {N X Y : ℝ}

def rectangle (X Y : ℝ) := Icc (0:ℤ) ⌊X⌋ ×ˢ Icc (0:ℤ) ⌊Y⌋

theorem length_bound (hx : 0 ≤ X) : ((Icc (0:ℤ) ⌊X⌋).card:ℝ) ≤ X+1 := by
  have hc := Int.floor_nonneg.mpr hx
  rw [Int.card_Icc,sub_zero,← Int.cast_natCast (R := ℝ),Int.toNat_of_nonneg (by omega)]
  push_cast
  exact add_le_add_right (Int.floor_le X) _

theorem rectangle_bound (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    ((rectangle X Y).card:ℝ) ≤ (X+1)*(Y+1) := by
  rw [rectangle,card_product,Nat.cast_mul]
  exact mul_le_mul (length_bound hx) (length_bound hy) (Nat.cast_nonneg _) (by positivity)

def back (d : Pt) (t : ℕ) (p : Pt) : Pt :=
  (p.1-d.1*t,p.2-d.2*t)

def Contains (T s : Finset Pt) (d : Pt) (H : ℕ) :=
  ∀ t ∈ range H, ∀ p ∈ s, back d t p ∈ T

theorem contains
    (h : ∀ p ∈ s, ∀ t : ℕ, t < H →
      0 ≤ (p.1:ℝ) - d.1*t ∧ (p.1:ℝ) - d.1*t ≤ X ∧
      0 ≤ (p.2:ℝ) - d.2*t ∧ (p.2:ℝ) - d.2*t ≤ Y) :
    Contains (rectangle X Y) s d H := by
  intro t ht p hp
  obtain ⟨a,b,c,e⟩ := h p hp t (mem_range.mp ht)
  simp only [rectangle,back,mem_product,mem_Icc,Int.le_floor]
  exact ⟨⟨by exact_mod_cast a,by simpa using b⟩,⟨by exact_mod_cast c,by simpa using e⟩⟩

def extend (s : Finset Pt) (f : Pt → ℂ) (p : Pt) := if p ∈ s then f p else 0

theorem translate (hc : Contains T s d H) {t : ℕ} (ht : t ∈ range H) (f : Pt → ℂ) :
    ∑ p ∈ T, extend s f (step d t p) = ∑ p ∈ s, f p := by
  unfold extend
  rw [← sum_filter]
  refine sum_bij' (fun p _ => step d t p) (fun p _ => back d t p) ?_ ?_ ?_ ?_ ?_
  · exact fun p hp => (mem_filter.mp hp).2
  · intro p hp
    exact mem_filter.mpr ⟨hc t ht p hp,by simpa [step,back] using hp⟩
  · intro p _; simp [step,back]
  · intro p _; simp [step,back]
  · intros; rfl

theorem average (hc : Contains T s d H) (w f : Pt → ℂ)
    (hi : ∀ p t, w (step d t p) = w p) :
    (H:ℂ) * (∑ p ∈ s, w p * f p) =
      ∑ p ∈ T, w p * ∑ t ∈ range H, extend s f (step d t p) := by
  simp_rw [mul_sum (range H)]
  rw [sum_comm]
  conv_lhs => rw [← card_range H,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun t ht => ?_
  rw [← translate hc ht (fun p => w p * f p)]
  refine sum_congr rfl fun p _ => ?_
  simp only [extend,hi,mul_ite,mul_zero]

def cross (T : Finset Pt) (F : ℕ → Pt → ℂ) (t u : ℕ) :=
  ∑ p ∈ T, F t p * conj (F u p)

theorem cross_symm (F : ℕ → Pt → ℂ) (t u : ℕ) :
    ‖cross T F t u‖ = ‖cross T F u t‖ := by
  rw [← RCLike.norm_conj (cross T F t u)]
  simp only [cross,map_sum,map_mul,starRingEnd_self_apply,mul_comm]

def vector (s : Finset Pt) (d : Pt) (f : Pt → ℂ) (t : ℕ) (p : Pt) :=
  extend s f (step d t p)

theorem cross_eq (hc : Contains T s d H) (f : Pt → ℂ)
    {t u : ℕ} (hu : u ∈ range H) (h : u ≤ t) :
    cross T (vector s d f) t u = ∑ p ∈ both s d (t-u), corr f d (t-u) p := by
  rw [both,sum_filter,← translate hc hu]
  refine sum_congr rfl fun p _ => ?_
  have he : step d (t-u) (step d u p) = step d t p := by
    simp only [step,Nat.cast_sub h]
    congr 1 <;> ring
  simp only [vector,extend,corr,he]
  split_ifs <;> simp


theorem cross_sum (T : Finset Pt) (H : ℕ) (F : ℕ → Pt → ℂ) :
    (∑ p ∈ T, ‖∑ t ∈ range H, F t p‖ ^ 2) ≤
      ∑ t ∈ range H, ∑ u ∈ range H, ‖cross T F t u‖ := by
  have he : ∑ t ∈ range H, ∑ u ∈ range H, cross T F t u =
      ((∑ p ∈ T, ‖∑ t ∈ range H, F t p‖ ^ 2 : ℝ):ℂ) := by
    rw [Complex.ofReal_sum]
    unfold cross
    simp_rw [sum_comm (s := range H) (t := T)]
    apply sum_congr rfl
    intro p _
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,sum_mul]
    simp_rw [mul_sum]
  have hn : 0 ≤ ∑ p ∈ T, ‖∑ t ∈ range H, F t p‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [← abs_of_nonneg hn,← Real.norm_eq_abs,← Complex.norm_real,← he]
  exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)

theorem indexed_bound {A : Finset ℕ} (k : ℕ → ℕ) (g b : ℕ → ℝ)
    (hb : ∀ h, 0 ≤ b h) (hinj : Set.InjOn k ↑A) (hmem : ∀ u ∈ A, k u < H)
    (he : ∀ u ∈ A, g u = b (k u)) :
    ∑ u ∈ A, g u ≤ ∑ h ∈ range H, b h := by
  have sub : A.image k ⊆ range H := by
    intro n hn
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (hmem u hu)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun h _ _ => hb h)
  rw [sum_image hinj]
  exact (sum_congr rfl he).le

theorem row_bound (hc : Contains T s d H) (f : Pt → ℂ) {t : ℕ} (ht : t ∈ range H) :
    ∑ u ∈ range H, ‖cross T (vector s d f) t u‖ ≤
      2 * ∑ h ∈ range H, ‖∑ p ∈ both s d h, corr f d h p‖ := by
  have lt := mem_range.mp ht
  rw [← sum_filter_add_sum_filter_not _ (fun u => u ≤ t),two_mul]
  apply add_le_add
  · apply indexed_bound (fun u => t-u) _ _ (fun _ => norm_nonneg _)
    · intro u hu v hv h
      have := (mem_filter.mp hu).2
      have := (mem_filter.mp hv).2
      dsimp at *
      omega
    · intro u _; omega
    · intro u hu
      obtain ⟨hu,hle⟩ := mem_filter.mp hu
      rw [cross_eq hc f hu hle]
  · apply indexed_bound (fun u => u-t) _ _ (fun _ => norm_nonneg _)
    · intro u hu v hv h
      have := (mem_filter.mp hu).2
      have := (mem_filter.mp hv).2
      dsimp at *
      omega
    · intro u hu
      have := mem_range.mp (mem_filter.mp hu).1
      omega
    · intro u hu
      have hle : t ≤ u := le_of_not_ge (mem_filter.mp hu).2
      rw [cross_symm,cross_eq hc f ht hle]

theorem diagonal (hc : Contains T s d H) (hh : 0 < H) (hn : (T.card:ℝ) ≤ N)
    {f : Pt → ℂ} (hf : ∀ p, ‖f p‖ ≤ 1) :
    ‖∑ p ∈ both s d 0, corr f d 0 p‖ ≤ N := by
  have hs : both s d 0 ⊆ T := fun p hp => by
    simpa [back] using hc 0 (mem_range.mpr hh) p (mem_filter.mp hp).1
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _p ∈ both s d 0, (1:ℝ))
  · apply sum_le_sum
    intro p _
    rw [corr,norm_mul,RCLike.norm_conj]
    exact (mul_le_mul_of_nonneg_right (hf _) (norm_nonneg _)).trans (by simpa using hf p)
  · simpa using (Nat.cast_le.mpr (card_le_card hs)).trans hn

theorem energy (hc : Contains T s d H) (hh : 0 < H) (hn : (T.card:ℝ) ≤ N)
    {f : Pt → ℂ} (hf : ∀ p, ‖f p‖ ≤ 1) :
    (∑ p ∈ T, ‖∑ t ∈ range H, vector s d f t p‖ ^ 2) ≤
      (H:ℝ) * (2 * (N + ∑ h ∈ Ico 1 H, ‖∑ p ∈ both s d h, corr f d h p‖)) := by
  apply (cross_sum T H (vector s d f)).trans
  apply (sum_le_sum (fun t ht => row_bound hc f ht)).trans
  rw [sum_const,nsmul_eq_mul,card_range,← sum_range_add_sum_Ico _ (show 1 ≤ H from hh),
    sum_range_one]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add_right (diagonal hc hh hn hf) _) (by norm_num)) (by positivity)

theorem cauchy (T : Finset Pt) (hn : (T.card:ℝ) ≤ N)
    {w : Pt → ℂ} (hw : ∀ p, ‖w p‖ ≤ 1) (F : Pt → ℂ) :
    ‖∑ p ∈ T, w p * F p‖ ^ 2 ≤ N * ∑ p ∈ T, ‖F p‖ ^ 2 := by
  have h : ‖∑ p ∈ T, w p * F p‖ ≤ ∑ p ∈ T, ‖F p‖ := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro p _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw p)
  have cs := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun p => ‖F p‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (cs.trans (mul_le_mul_of_nonneg_right hn (sum_nonneg fun _ _ => sq_nonneg _)))

theorem estimate (hc : Contains T s d H) (hh : 0 < H) (hn : (T.card:ℝ) ≤ N)
    (hp : 0 < N) {w f : Pt → ℂ} (hw : ∀ p, ‖w p‖ ≤ 1) (hf : ∀ p, ‖f p‖ ≤ 1)
    (hi : ∀ p t, w (step d t p) = w p) :
    total s (fun p => w p * f p) N ^ 2 ≤
      2 / H * (1 + ∑ h ∈ Ico 1 H, total (both s d h) (corr f d h) N) := by
  have hs := (cauchy T hn hw (fun p => ∑ t ∈ range H, vector s d f t p)).trans
    (mul_le_mul_of_nonneg_left (energy hc hh hn hf) hp.le)
  have he := average hc w f hi
  unfold vector at hs
  rw [← he,norm_mul,Complex.norm_natCast] at hs
  unfold total
  rw [← sum_div]
  have hh' : (0:ℝ) < H := by exact_mod_cast hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((H:ℝ)*N)^2)
  calc
    _ = ((H:ℝ)*‖∑ p ∈ s, w p * f p‖)^2 := by
      rw [← mul_pow]
      field_simp
      ring
    _ ≤ _ := hs.trans_eq (by field_simp; ring)

end Difference

theorem differencing : Differencing := by
  intro s d w f H X Y N hh hx hy hn h hw hf hi
  have hp : 0 < N := lt_of_lt_of_le (by positivity) hn
  exact Difference.estimate (Difference.contains h) hh
    ((Difference.rectangle_bound hx hy).trans hn) hp hw hf hi

end QuadraticTwists.Lattice
