import QuadraticTwists.RankQuadrature

/-! # Prime and common squarefree nodes for the diagonal in §21 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve Real Filter Topology Squarefree Finset
open scoped Classical

def primeAtoms (B : Box) : Atoms where
  ι := B.Place
  u p := log (B.p p) / T B.J
  w p := log (B.p p) / T B.J / (B.p p-1)

def commonAtoms (B : Box) : Atoms where
  ι := Divisor B.Place
  u d := log (index B.p d) / T B.J
  w d := weight B.p d * cut B.p B.X d / (B.c*T B.J)

theorem T_positive (I : Instance) : 0 < T I :=
  log_pos ((weight_gt I).trans_le (le_mul_of_one_le_right
    (zero_lt_one.trans (weight_gt I)).le (TraceError.conductor_ge I.D)))

theorem log_boxAt (I : Instance) (P : Finset ℕ) (a : ℝ) :
    log (boxAt I P a).X = a * T I := by
  exact Real.log_rpow (mul_pos (zero_lt_one.trans (weight_gt I))
    (zero_lt_one.trans_le (TraceError.conductor_ge I.D))) a

theorem ix_one (B : Box) (d : Divisor B.Place) : 1 ≤ index B.p d := by
  rw [← HarmonicBox.ix_cast]
  exact_mod_cast HarmonicBox.ix_pos B d

theorem prime_on (I : Instance) (P : Finset ℕ) (a : ℝ) :
    (primeAtoms (boxAt I P a)).On a := by
  let B := boxAt I P a
  intro p
  have hp := B.prime_gt p
  have hu := T_positive I
  have hl := Real.log_nonneg hp.le
  have hn := sub_pos.mpr hp
  have he := Real.log_le_log (zero_lt_one.trans hp)
    (show B.p p ≤ B.X from (PrimeSum.prime_bounds (mem_sdiff.mp p.property).1).2)
  rw [show log B.X = a * T I from log_boxAt I P a] at he
  exact ⟨div_nonneg (div_nonneg hl hu.le) hn.le,fun _ =>
    ⟨div_nonneg hl hu.le,(div_le_iff₀ hu).mpr he⟩⟩

theorem common_on (I : Instance) (P : Finset ℕ) (a : ℝ) :
    (commonAtoms (boxAt I P a)).On a := by
  let B := boxAt I P a
  intro d
  have hp := ix_one B d
  have hu := T_positive I
  have hw : 0 ≤ weight B.p d := by
    apply prod_nonneg
    intro p _
    unfold mass
    split
    · exact div_nonneg zero_le_one (sub_nonneg.mpr (B.prime_gt p).le)
    · exact zero_le_one
  have hc := (PrimeSum.c_bounds B).1
  have hd : 0 ≤ cut B.p B.X d := by unfold cut; split <;> norm_num
  refine ⟨div_nonneg (mul_nonneg hw hd) (mul_nonneg hc hu.le),fun h =>
    ⟨div_nonneg (Real.log_nonneg hp) hu.le,(div_le_iff₀ hu).mpr ?_⟩⟩
  have he : index B.p d ≤ B.X := by
    by_contra hl
    change weight B.p d * cut B.p B.X d / (B.c*T B.J) ≠ 0 at h
    simp [cut,hl] at h
  rw [← log_boxAt I P a]
  exact Real.log_le_log (zero_lt_one.trans_le hp) he

theorem prefix_range (I : Instance) (P : Finset ℕ) {t a : ℝ} (ht : t ∈ Set.Icc 0 a) :
    1 ≤ exp (t*T I) ∧ exp (t*T I) ≤ (boxAt I P a).X := by
  have hu := T_positive I
  have hx : 0 < (boxAt I P a).X := Real.rpow_pos_of_pos
    (mul_pos (zero_lt_one.trans (weight_gt I))
      (zero_lt_one.trans_le (TraceError.conductor_ge I.D))) _
  rw [Real.one_le_exp_iff,← Real.le_log_iff_exp_le hx,log_boxAt]
  exact ⟨mul_nonneg ht.1 hu.le,mul_le_mul_of_nonneg_right ht.2 hu.le⟩

theorem common_prefix (I : Instance) (P : Finset ℕ) {t a : ℝ} (ht : t ∈ Set.Icc 0 a) :
    let B := boxAt I P a
    (commonAtoms B).cdf t = H B.p (cut B.p (exp (t*T I))) / (B.c*T I) := by
  intro B
  have hx := (prefix_range I P ht).2
  rw [Atoms.cdf,H,sum_div]
  refine sum_congr rfl fun d _ => ?_
  change (if log (index B.p d) / T I ≤ t then
    weight B.p d * cut B.p B.X d / (B.c*T I) else 0) = _
  simp only [div_le_iff₀ (T_positive I),Real.log_le_iff_le_exp (zero_lt_one.trans_le (ix_one B d))]
  by_cases he : index B.p d ≤ exp (t*T I)
  · simp [he,cut,show index B.p d ≤ B.X from he.trans hx]
  · simp [he,cut]

theorem prime_prefix (I : Instance) (P : Finset ℕ) {t a : ℝ} (ht : t ∈ Set.Icc 0 a) :
    (primeAtoms (boxAt I P a)).cdf t =
      (∑ p ∈ primes (exp (t*T I)) \ forbidden I P, log p / ((p:ℝ)-1)) / T I := by
  let B := boxAt I P a
  have hx := (prefix_range I P ht).2
  have he : B.support.filter (fun p : ℕ => (p:ℝ) ≤ exp (t*T I)) =
      primes (exp (t*T I)) \ forbidden I P := by
    ext p
    rw [mem_filter,Box.support,mem_sdiff,mem_sdiff]
    exact ⟨fun h => ⟨Typical.ProductRule.prime_mem (mem_filter.mp h.1.1).2 h.2,h.1.2⟩,
      fun h => ⟨⟨Typical.ProductRule.prime_mem (mem_filter.mp h.1).2
        ((PrimeSum.prime_bounds h.1).2.trans hx),h.2⟩,(PrimeSum.prime_bounds h.1).2⟩⟩
  rw [← he,sum_div,sum_filter,Atoms.cdf,← sum_coe_sort B.support]
  refine sum_congr rfl fun p _ => ?_
  change (if log (B.p p) / T I ≤ t then log (B.p p) / T I / (B.p p-1) else 0) =
    if B.p p ≤ exp (t*T I) then log (B.p p)/(B.p p-1)/T I else 0
  simp only [div_le_iff₀ (T_positive I),Real.log_le_iff_le_exp (zero_lt_one.trans (B.prime_gt p))]
  split <;> ring

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
