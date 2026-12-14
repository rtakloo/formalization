import QuadraticTwists.MixedStep
import QuadraticTwists.MixedBudget
import QuadraticTwists.MixedInput

/-! # The mixed squarefree sum in Proposition 12.1

Delete the finitely many primes of P from the starting rectangle.
For the other primes up to X the local correction preserves constants
and charges the current error by a factor 1 + O((1 + log p)/p²).
The final rectangle with all small primes deleted is just the unit
term on the range of interest. -/
noncomputable section
namespace QuadraticTwists.MixedSeries
open Real Finset Arithmetic Arithmetic.MixedCharacter Arithmetic.TraceError

def omitted (R : Pair) (P : Finset ℕ) :=
  ∏ p ∈ P, scale p (MixedDiagonal.ψ R p)

def baseTerm (R : Pair) (P : Finset ℕ) (X : ℝ) :=
  omitted R P * ((log X)^2 / Lproduct R)

theorem delete_primes (R : Pair) (d : MixedInput.Davenport)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    ∃ B : ℝ, 0 < B ∧ ∀ X : ℝ, 1 ≤ X →
      Controlled X (B * (1+log X))
        (rect (signed R) (MixedDiagonal.ψ R) P - fun _ _ => baseTerm R P X) := by
  induction P using Finset.induction_on with
  | empty =>
    obtain ⟨γ,C,hc,hγ⟩ := MixedInput.input R d
    refine ⟨|loss γ C (Lproduct R)|+1,by positivity,?_⟩
    intro X hX a b ha hb
    have he : rect (signed R) (MixedDiagonal.ψ R) ∅ =
        rectangle (signed R) (MixedDiagonal.ψ R) := by
      funext x y
      simp [rect,rectangle,free]
    rw [he,Pi.sub_apply,Pi.sub_apply,baseTerm,omitted,prod_empty,one_mul]
    have hl := log_nonneg hX
    have hl₁ := log_nonneg ha
    have hl₂ := log_nonneg hb
    exact (all_shifts hc hγ hX ha hb).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
        (by positivity)) (by positivity))
  | @insert p S ho ih =>
    have hS (q) (hq : q ∈ S) := hp q (mem_insert_of_mem hq)
    have h := hp p (mem_insert_self _ _)
    have ht : (2:ℝ) ≤ p := by exact_mod_cast h.two_le
    have hl := log_nonneg (show (1:ℝ) ≤ p by linarith)
    obtain ⟨B,hB,hb⟩ := ih hS
    refine ⟨B * (|scale p (MixedDiagonal.ψ R p)| + 144000*(1+log p)),by positivity,?_⟩
    intro X hX
    have hx := log_nonneg hX
    have ht' := omit_step ht (point_bound R p) (by positivity : 0 ≤ B*(1+log X))
      (vanish_rect _ _ _) (vanish_rect _ _ _) (sieve_step R S hS h ho) (hb X hX)
    simp only [baseTerm,omitted,prod_insert ho,mul_assoc] at ht' ⊢
    exact controlled_mono ht' (by apply le_of_eq; ring)

theorem install_primes (R : Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    {A X : ℝ} (hA : 0 ≤ A)
    (h : Controlled X A (rect (signed R) (MixedDiagonal.ψ R) P - fun _ _ => baseTerm R P X))
    (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) (hd : Disjoint S P) :
    Controlled X (A * ∏ p ∈ S, charge p) (state R P S - fun _ _ => baseTerm R P X) := by
  induction S using Finset.induction_on with
  | empty => simpa only [state,evolve_empty,union_empty,prod_empty,mul_one] using h
  | @insert p S ho ih =>
    have hS (q) (hq : q ∈ S) := hs q (mem_insert_of_mem hq)
    have hP := hs _ (mem_insert_self _ _)
    have ht : (2:ℝ) ≤ p := by exact_mod_cast hP.two_le
    obtain ⟨hi,hd'⟩ := disjoint_insert_left.mp hd
    have hb : 0 ≤ A * ∏ p ∈ S, charge p :=
      mul_nonneg hA (prod_nonneg fun q hq =>
        zero_le_one.trans (charge_ge_one (by exact_mod_cast (hS q hq).pos)))
    have hh := replace_step ht (point_bound R p) hb
      (vanish_evolve _ _ hS (vanish_rect _ _ _))
      (vanish_evolve _ _ hs (vanish_rect _ _ _)) (state_step R P S hp hS hP ho hi)
      (ih hS hd')
    rw [prod_insert ho, mul_comm (charge _),← mul_assoc]
    exact hh

theorem square_asymptotic (R : Pair) (d : MixedInput.Davenport)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    ∃ B : ℝ, 0 < B ∧ ∀ X : ℝ, 1 ≤ X →
      |squareSum (MixedDiagonal.ψ R) (Sieve.primes X \ P) X - baseTerm R P X| ≤
        B * (1+log X) := by
  obtain ⟨D,hD,hd⟩ := delete_primes R d P hp
  obtain ⟨C,hC,hc⟩ := budget_bound
  refine ⟨D*C, by positivity, ?_⟩
  intro X hX
  have hl := log_nonneg hX
  let S := Sieve.primes X \ P
  have hs : ∀ p ∈ S, Nat.Prime p := fun p h => (mem_filter.mp (mem_sdiff.mp h).1).2
  have hh := install_primes R P hp (by positivity) (hd X hX) S hs
    (Finset.disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h') 1 1 le_rfl le_rfl
  have hf : state R P S X X = squareSum (MixedDiagonal.ψ R) S X := evolve_end R P X hX hp
  simp only [Pi.sub_apply,div_one,hf,log_one,add_zero,mul_one] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left (hc S hs) (by positivity)).trans_eq (by ring))

def W (R : Pair) (P : Finset ℕ) := ∏ p ∈ P, (1 - MixedDiagonal.ψ R p / (p:ℝ))
def localMass (P : Finset ℕ) := ∏ p ∈ P, (1-1/(p:ℝ))

theorem localMass_pos (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) : 0 < localMass P :=
  prod_pos fun p h => by
    have hu : 1 < (p:ℝ) := by exact_mod_cast (hp p h).one_lt
    exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ) < p)).mpr hu)

theorem main_term (R : Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hl : 0 < Lproduct R) (X : ℝ) :
    4 * Lproduct R * W R P * baseTerm R P X = 4 * localMass P ^ 2 * (log X)^2 := by
  have hW : 0 < W R P := prod_pos fun p h => by
    have hu : 1 < (p:ℝ) := by exact_mod_cast (hp p h).one_lt
    exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ) < p)).mpr
      (((le_abs_self _).trans (point_bound R p)).trans_lt hu))
  have he : omitted R P = localMass P ^ 2 / W R P := by
    rw [omitted, localMass, W, ← prod_pow, ← prod_div_distrib]
    rfl
  rw [baseTerm,he]
  field_simp
  ring

theorem square_main (R : Pair) (d : MixedInput.Davenport)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    ∃ B : ℝ, ∀ X : ℝ, 1 ≤ X →
      |4 * Lproduct R * W R P * squareSum (MixedDiagonal.ψ R) (Sieve.primes X \ P) X -
        4 * localMass P ^ 2 * (log X)^2| ≤ B * (1+log X) := by
  obtain ⟨C,_,hc⟩ := square_asymptotic R d P hp
  obtain ⟨_,_,hr,_⟩ := MixedInput.input R d
  refine ⟨|4 * Lproduct R * W R P| * C,fun X hX => ?_⟩
  rw [← main_term R P hp hr.pos X,← mul_sub,abs_mul,mul_assoc |4 * Lproduct R * W R P|]
  exact mul_le_mul_of_nonneg_left (hc X hX) (abs_nonneg _)

end QuadraticTwists.MixedSeries
