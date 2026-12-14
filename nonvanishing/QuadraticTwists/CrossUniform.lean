import QuadraticTwists.CrossPlane

/-! # A uniform signed estimate with arbitrary marked prime blocks -/
noncomputable section
namespace QuadraticTwists.MixedSeries
open Real Finset Arithmetic Squarefree Arithmetic.Joint.Offset Arithmetic.MixedCharacter
open scoped Classical

def sharpBlocks (S : Finset ℕ) (M : ℕ → Block) (X : ℝ) :=
  Squarefree.form (fun j : ↥S => M j.val)
    (Squarefree.cut (fun j => (j.val:ℝ)) X) (Squarefree.cut (fun j => (j.val:ℝ)) X)

theorem run_end (R : Pair) (P S : Finset ℕ) (M : ℕ → Block) {X : ℝ}
    (hX : 1 ≤ X) (hp : ∀ p ∈ P, Nat.Prime p) (hs : ∀ p ∈ S, Nat.Prime p)
    (hA : Sieve.primes X ⊆ P ∪ S) :
    runBlocks M S (rect (signed R) (MixedDiagonal.ψ R) (P ∪ S)) X X = sharpBlocks S M X := by
  have ho : 1 ∉ P ∪ S := fun h => (mem_union.mp h).elim
    (fun hi => (hp _ hi).ne_one rfl) (fun hi => (hs _ hi).ne_one rfl)
  have hψ : MixedDiagonal.ψ R 1 = 1 := by simp [MixedDiagonal.ψ,Twist.value]
  have hm : signed R 1 = 1 := by simp [signed_value,hψ]
  have hv (m : ↥S → Bool) : X / vol S m ≤ X :=
    div_le_self (zero_le_one.trans hX) (vol_ge_one hs m)
  have hcut (m : ↥S → Bool) : 1 ≤ X / vol S m ↔ vol S m ≤ X := by
    rw [le_div_iff₀ (zero_lt_one.trans_le (vol_ge_one hs m)),one_mul]
  unfold runBlocks sharpBlocks Squarefree.form
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  rw [rect_at_end hA ho hm hψ (hv m) (hv n),mul_comm]
  simp only [hcut]
  rfl

def allowance (C X Y : ℝ) (d : ℕ) :=
  (15000:ℝ)^d * (C*(1+log X)) * (1+2*d*log Y)

def Uniform (R : Pair) (P : Finset ℕ) (C : ℝ) :=
  ∀ (X Y : ℝ), 1 ≤ X → 1 ≤ Y → ∀ (S T : Finset ℕ), S = Sieve.primes X \ P →
    T ⊆ S → (∀ p ∈ T, (p:ℝ) ≤ Y) → ∀ d : ℕ, T.card ≤ d →
    ∀ M : ℕ → Block, (∀ p ∈ S, p ∉ T → M p = entry p (MixedDiagonal.ψ R p)) →
    |sharpBlocks S M X - (∏ p ∈ T, total (M p) * scale p (MixedDiagonal.ψ R p)) *
      baseTerm R P X| ≤ (∏ p ∈ T, total (absolute (M p))) * allowance C X Y d

theorem uniform_blocks (R : Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (d : MixedInput.Davenport) : ∃ C : ℝ, 0 < C ∧ Uniform R P C := by
  obtain ⟨D,hD,hd⟩ := delete_primes R d P hp
  obtain ⟨B,hB,hb⟩ := budget_bound
  refine ⟨D*B,by positivity,?_⟩
  intro X Y hX hY S T hS ht hYt k hk M hM
  let U := S \ T
  let Q := T ∪ P
  have hs (p) (h : p ∈ S) := (mem_filter.mp (mem_sdiff.mp (hS ▸ h : p ∈ Sieve.primes X \ P)).1).2
  have hu (p) (h : p ∈ U) := hs p (mem_sdiff.mp h).1
  have hT (p) (h : p ∈ T) := hs p (ht h)
  have hQ (p) (h : p ∈ Q) := (mem_union.mp h).elim (hT p) (hp p)
  have ho (p) (h : p ∈ S) : p ∉ P := (mem_sdiff.mp (hS ▸ h : p ∈ Sieve.primes X \ P)).2
  have htp : Disjoint T P := disjoint_left.mpr fun p h => ho p (ht h)
  have hdq : Disjoint U Q := disjoint_left.mpr fun p h h' =>
    (mem_union.mp h').elim (mem_sdiff.mp h).2 (ho p (mem_sdiff.mp h).1)
  have hsu : T ∪ U = S := union_sdiff_of_subset ht
  have ha : Sieve.primes X ⊆ P ∪ S := by
    rw [hS]
    intro p h
    by_cases h' : p ∈ P
    · exact mem_union_left _ h'
    exact mem_union_right _ (mem_sdiff.mpr ⟨h,h'⟩)
  have he : sharpBlocks S M X = runBlocks M T (state R Q U) X X := by
    rw [← run_end R P S M hX hp hs ha]
    have hv : P ∪ S = Q ∪ U := by rw [← hsu,← union_assoc,union_comm P]
    rw [hv,← hsu,run_union M T U (by exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h),
      run_plain R M U (fun p h => hM p (mem_sdiff.mp h).1 (mem_sdiff.mp h).2)]
    rfl
  have hl := log_nonneg hX
  have hy := log_nonneg hY
  have hdel := moving_delete R P hp (by positivity) (hd X hX) T hT htp
  have hin := install_primes R Q hQ (by positivity) hdel U hu hdq
  have hc : Controlled X ((15000:ℝ)^k * ((D*B)*(1+log X)))
      (state R Q U - fun _ _ => baseTerm R Q X) := by
    apply controlled_mono hin
    apply (mul_le_mul (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 15000) hk) (by positivity : 0 ≤ D*(1+log X)))
      (hb U hu) (prod_nonneg fun p h => zero_le_one.trans
        (charge_ge_one (by exact_mod_cast (hu p h).pos))) (by positivity)).trans_eq
    ring
  have hz := run_error T M hT hY hYt (by positivity) hc
  have hmain : (∏ p ∈ T, total (M p) * scale p (MixedDiagonal.ψ R p)) * baseTerm R P X =
      (∏ p ∈ T, total (M p)) * baseTerm R Q X := by
    rw [prod_mul_distrib,baseTerm,baseTerm,omitted,omitted,prod_union htp]
    ring
  rw [he,hmain]
  refine hz.trans (mul_le_mul_of_nonneg_left ?_
    (prod_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _))
  unfold allowance
  gcongr

end QuadraticTwists.MixedSeries
