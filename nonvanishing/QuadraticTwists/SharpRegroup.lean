import QuadraticTwists.Linear

/-! # From the sharp mollifier to the grouped trace error of §10 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open TraceError Finset Real Aggregate Squarefree

/-- Push the sharp coefficients to integers and include the real character.
The square root is kept separate for the Hecke denominator. -/
def sharpSeq (B : Box) (n : ℕ) : ℝ :=
  ∑ m : Squarefree.Divisor B.Place, if HarmonicBox.ix B m = n then
    sharp B.p B.X m * (B.J.D.value n).re else 0

theorem sharpSeq_support (B : Box) (n : ℕ) (hn : n ∉ indices B.X) : sharpSeq B n = 0 := by
  apply sum_eq_zero
  intro m _
  split
  · rename_i h
    have hz : sharp B.p B.X m = 0 := by
      by_contra hs
      apply hn
      rw [← h]
      exact mem_Icc.mpr ⟨HarmonicBox.ix_pos B m,Nat.le_floor (sharp_support B m hs)⟩
    rw [hz,zero_mul]
  · rfl

theorem sharpSeq_ix (B : Box) (m : Divisor B.Place) :
    sharpSeq B (HarmonicBox.ix B m) =
      sharp B.p B.X m * (B.J.D.value (HarmonicBox.ix B m)).re := by
  simp [sharpSeq,(HarmonicBox.ix_inj B).eq_iff]

theorem sharpSeq_bound (B : Box) {M : ℝ} (h : ∀ m, |sharp B.p B.X m| ≤ M) (n : ℕ) :
    |sharpSeq B n| ≤ M := by
  by_cases he : ∃ m, HarmonicBox.ix B m = n
  · obtain ⟨m,rfl⟩ := he
    rw [sharpSeq_ix,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      ((Complex.abs_re_le_norm _).trans (B.J.D.χ.norm_le_one _))).trans (h _)
  · push_neg at he
    simpa [sharpSeq,he] using
      (abs_nonneg _).trans (h (fun _ => false))

theorem sharpSeq_test (B : Box) (f : ℕ → ℝ) :
    (∑ m, sharp B.p B.X m * alpha B.J.D (HarmonicBox.ix B m) * f (HarmonicBox.ix B m)) =
      ∑ n ∈ indices B.X, sharpSeq B n / √(n:ℝ) * f n := by
  simp_rw [sharpSeq,Finset.sum_div,Finset.sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  by_cases h : sharp B.p B.X m = 0
  · simp [h]
  have hi : HarmonicBox.ix B m ∈ indices B.X :=
    mem_Icc.mpr ⟨HarmonicBox.ix_pos B m,Nat.le_floor (sharp_support B m h)⟩
  rw [sum_eq_single_of_mem _ hi]
  · rw [if_pos rfl,alpha,mul_div_assoc]
  · intro n _ hn
    simp [Ne.symm hn]

theorem sharpSeq_two (B : Box) (f : ℕ → ℕ → ℝ) :
    (∑ m, ∑ n, sharp B.p B.X m * sharp B.p B.X n *
      (alpha B.J.D (HarmonicBox.ix B m) * alpha B.J.D (HarmonicBox.ix B n) *
        f (HarmonicBox.ix B m) (HarmonicBox.ix B n))) =
    ∑ m ∈ indices B.X, ∑ n ∈ indices B.X,
      sharpSeq B m * sharpSeq B n * (1/√((m:ℝ)*n)) * f m n := by
  let a := fun m => sharp B.p B.X m * alpha B.J.D (HarmonicBox.ix B m)
  calc
    _ = ∑ m, a m * (∑ n, a n * f (HarmonicBox.ix B m) (HarmonicBox.ix B n)) := by
      simp_rw [Finset.mul_sum]
      exact sum_congr rfl fun m _ => sum_congr rfl fun n _ => by unfold a; ring
    _ = ∑ m ∈ indices B.X, sharpSeq B m / √(m:ℝ) *
        (∑ n, a n * f m (HarmonicBox.ix B n)) :=
      sharpSeq_test B (fun m => ∑ n, a n * f m (HarmonicBox.ix B n))
    _ = _ := by
      refine sum_congr rfl fun m _ => ?_
      unfold a
      rw [sharpSeq_test B (f m),Finset.mul_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [Real.sqrt_mul (Nat.cast_nonneg _)]
      ring

/-- Passing from an ordered pair and a common divisor to its Hecke
output is a bijection when the original triple is kept in the fibre. -/
theorem hecke_regroup {X F : ℝ} {s : ℕ} (hX : 0 < X) (hs : 0 < s) (hF : (s:ℝ) ≤ F)
    (x y E : ℕ → ℝ) :
    (∑ m ∈ indices X, ∑ n ∈ indices X, x m * y n * (1/√((m:ℝ)*n)) *
      (∑ b ∈ (Nat.gcd m n).divisors, E (s * (m / b * (n / b))))) =
      ∑ r ∈ indices (F*X^2), Cost.rawCoeff x y X s r * E r := by
  simp_rw [Finset.mul_sum,Cost.rawCoeff,Finset.sum_mul]
  rw [← sum_product' _ _,sum_sigma',sum_sigma']
  refine sum_bij' (fun a _ => ⟨s * (a.1.1 / a.2 * (a.1.2 / a.2)),(a.1,a.2)⟩)
    (fun z _ => ⟨z.2.1,z.2.2⟩) ?_ ?_ (fun _ _ => rfl) ?_ (fun _ _ => rfl)
  · intro a ha
    obtain ⟨hp,hb⟩ := mem_sigma.mp ha
    obtain ⟨hm,hn⟩ := mem_product.mp hp
    obtain ⟨r,hr,hra,_⟩ := Cost.hecke_membership hm hn hb hX hs hF
    have ho : s * (a.1.1 / a.2 * (a.1.2 / a.2)) = r := (Cost.backwards hra).1
    dsimp only
    rw [ho]
    exact mem_sigma.mpr ⟨hr,hra⟩
  · intro z hz
    obtain ⟨hp,hm,hn,_⟩ := mem_filter.mp (mem_sigma.mp hz).2
    have hmn := (mem_product.mp hp).1
    have hpos : 0 < z.2.1.1 := (mem_Icc.mp (mem_product.mp hmn).1).1
    exact mem_sigma.mpr ⟨hmn,Nat.mem_divisors.mpr
      ⟨Nat.dvd_gcd hm hn,(Nat.gcd_pos_of_pos_left _ hpos).ne'⟩⟩
  · intro z hz
    dsimp only
    rw [(Cost.backwards (mem_sigma.mp hz).2).1]

/-- The multiplier can be any finite test with positive indices and a
common bound F. No restriction on the signs of its coefficients enters. -/
theorem sharp_regroup_all (J : Instance) (P : Finset ℕ) {a : ℝ} (ha : 0 < a)
    (S : Finset ℕ) (γ : ℕ → ℝ) {F : ℝ} (h : ∀ s ∈ S, 0 < s ∧ (s:ℝ) ≤ F) :
    let B := box J P a
    (∑ s ∈ S, γ s * ∑ m, ∑ n, sharp B.p B.X m * sharp B.p B.X n *
      (alpha J.D (HarmonicBox.ix B m) * alpha J.D (HarmonicBox.ix B n) *
        (∑ b ∈ (Nat.gcd (HarmonicBox.ix B m) (HarmonicBox.ix B n)).divisors,
          squareError J (s * (HarmonicBox.ix B m / b * (HarmonicBox.ix B n / b)))))) =
    Cost.rawCorrection S γ (sharpSeq B) (sharpSeq B) J F a := by
  intro B
  rw [Cost.rawCorrection,Cost.radius]
  conv_rhs => simp only [Finset.sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  let E := fun m n : ℕ => ∑ b ∈ (Nat.gcd m n).divisors, squareError J (s * (m / b * (n / b)))
  have hsum := (sharpSeq_two B E).trans
    (hecke_regroup (zero_lt_one.trans_le (valid J P ha)) (h s hs).1 (h s hs).2
      (sharpSeq B) (sharpSeq B) (squareError J))
  refine (congrArg (γ s * ·) hsum).trans ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem sharp_regroup (J : Instance) (P : Finset ℕ) {a : ℝ} (ha : 0 < a) :
    let B := box J P a
    (∑ m, ∑ n, Squarefree.sharp B.p B.X m * Squarefree.sharp B.p B.X n *
      (alpha J.D (HarmonicBox.ix B m) * alpha J.D (HarmonicBox.ix B n) *
        (∑ b ∈ (Nat.gcd (HarmonicBox.ix B m) (HarmonicBox.ix B n)).divisors,
          TraceError.squareError J (HarmonicBox.ix B m / b * (HarmonicBox.ix B n / b))))) =
    Cost.rawCorrection {1} (fun _ => 1) (sharpSeq B) (sharpSeq B) J 1 a := by
  simpa only [sum_singleton,one_mul] using
    sharp_regroup_all J P ha {1} (fun _ => 1) (F := 1) (by simp)

end QuadraticTwists.Arithmetic.Sieve
