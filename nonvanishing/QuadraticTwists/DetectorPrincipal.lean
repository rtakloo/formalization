import QuadraticTwists.DetectorRadius

/-! # The shifted linear coefficient with a detector index and short factors -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LinearGaussian
open Sieve Finset Real Filter Topology Squarefree Detection HarmonicBox PrimeMoment DetectorIndex Projection
open scoped Classical

theorem alpha_decay (D : Twist) (n : ℕ) : |alpha D n| ≤ 1 / √(n:ℝ) := by
  rw [alpha,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right
    ((Complex.abs_re_le_norm _).trans (D.χ.norm_le_one _)) (sqrt_nonneg _)

theorem factor_decay (D : Twist) {X : ℝ} {a : Ix} (ha : a ∈ active X) :
    |factorAt X D a| ≤ 1 / √(idx a:ℝ) := by
  rcases a with p|⟨p,r⟩
  · obtain ⟨_,hl,_⟩ := single ha
    rw [factorAt,abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (alpha_decay D p)
    rw [b₁,abs_of_nonneg (le_min (by linarith) zero_le_one)]
    exact min_le_right _ _
  · rw [factorAt,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (region_b₂_bound (double ha).2.2)).trans
      (alpha_decay D (p*r))

theorem shifted_marks (A : Box) {E Y X : ℝ} (hh : PrimeSum.Harmonic A E)
    (hc : 0 ≤ A.c) (he : 0 ≤ E) (hy : 1 ≤ Y) (hY : Y ≤ A.X)
    {T : Finset ℕ} (ht : T ⊆ A.support) (hp : ∀ p ∈ T, (p:ℝ) ≤ Y)
    {d n : ℕ} (hn : Reach T Y d 0 n) (hne : n ≠ 1)
    {a : Ix} (ha : a ∈ active X) :
    |detector A.p A.X (marks A (n*idx a))| ≤ 2^(d+2) * (A.c * log Y + 2*E) := by
  obtain ⟨p,hpr,hpd⟩ := Nat.exists_prime_and_dvd hne
  let i : A.Place := ⟨p,ht (hn.smooth _ hpr hpd)⟩
  let S := markedSet A (n*idx a)
  have hi : i ∈ S := mem_filter.mpr ⟨mem_univ _,dvd_mul_of_dvd_left hpd _⟩
  have hs : (S.erase i).card ≤ d+2 := by
    apply (card_le_card (erase_subset i S)).trans
    unfold S
    rw [marks_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add
      (Nat.cast_le (α := ℝ) |>.mp ((marked_card A hn.smooth).trans (by simpa using hn.count)))
      (marks_active A ha))
  have eq : detector A.p A.X (marks A (n*idx a)) = marked A S (fun _ => 1) A.X := by
    rw [transform _ A.prime_gt]
    simp only [marked,S,markedSet,prod_filter,mul_one,response,marks,decide_eq_true_eq]
  have hb := one_short_mark A hh hc he hy hY i (hp _ (hn.smooth _ hpr hpd))
    (S.erase i) (by simp) (fun _ => 1) (fun _ => by simp) (fun _ _ _ => rfl)
    (zero_le_one.trans (hy.trans hY)) le_rfl
  rw [insert_erase hi,← eq] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs)
    (add_nonneg (mul_nonneg hc (log_nonneg hy)) (by positivity)))

variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

theorem shifted_coefficient (J : Instance) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    {s : ℕ} (hs : LocalIndex P s) {E Y : ℝ} (hh : PrimeSum.Harmonic (box J P dl.a) E)
    (hc : 0 ≤ (box J P dl.a).c) (he : 0 ≤ E) (hy : 1 ≤ Y) (hY : Y ≤ (box J P dl.a).X)
    {T : Finset ℕ} (ht : T ⊆ (box J P dl.a).support) (hq : ∀ p ∈ T, (p:ℝ) ≤ Y)
    {d n : ℕ} (hn : Reach T Y d 0 n) (hne : n ≠ 1)
    {a : Ix} (ha : a ∈ active (K J^dl.a)) (hsmall : ∀ p ∈ P, (p:ℝ) < (K J^dl.a)^(1/100:ℝ)) :
    let A := box J P dl.a
    |coefficient J P s (n*idx a)| ≤
      (2^(d+2) * (A.c * log Y + 2*E) / A.normalizer) / √((n*idx a:ℕ):ℝ) := by
  intro A
  have hz : 0 < A.normalizer := A.normalizer_pos (hy.trans hY)
  have hu : 0 ≤ 2^(d+2) * (A.c * log Y + 2*E) :=
    mul_nonneg (by positivity) (add_nonneg (mul_nonneg hc (log_nonneg hy)) (by positivity))
  by_cases h : s = 1
  · subst s
    have hf (p : ℕ) (h : p ∈ P) : ¬p ∣ n*idx a := by
      intro hd
      rcases (hp p h).dvd_mul.mp hd with h₁|h₂
      · exact (mem_sdiff.mp (ht (hn.smooth p (hp p h) h₁))).2 (mem_union_left _ h)
      · exact ((hp p h).coprime_iff_not_dvd.mp (DetectorIndex.coprime
          (one_lt_rpow (weight_gt _) (by linarith only [dl.pos,dl.lt])) (hp p h).pos (hsmall p h) ha)) h₂
    rw [coefficient_formula J P hp hf]
    change |alpha J.D _ * detector A.p A.X _ / A.normalizer| ≤ _
    rw [abs_div,abs_mul,abs_of_pos hz]
    refine (div_le_div_of_nonneg_right (mul_le_mul (alpha_decay _ _)
      (shifted_marks A hh hc he hy hY ht hq hn hne ha) (abs_nonneg _) (by positivity)) hz.le).trans_eq ?_
    ring
  · rw [coefficient_zero J P hs h,abs_zero]
    exact div_nonneg (div_nonneg hu hz.le) (sqrt_nonneg _)

end QuadraticTwists.Arithmetic.Joint.LinearGaussian
