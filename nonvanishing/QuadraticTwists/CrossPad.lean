import QuadraticTwists.CrossTransport
import QuadraticTwists.MixedKernel

/-! Extend Boolean divisors by false on the missing prime coordinates.
The zero in the lower left corner of the inversion matrix ensures that
applying the transform creates no new supported primes. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve.CrossPad
open Squarefree HarmonicBox Finset

variable {S : Finset ℕ} (A : Box) (h : A.support ⊆ S)

def lift (h : A.support ⊆ S) (j : A.Place) : ↥S := ⟨j.val,h j.property⟩

def pad (_h : A.support ⊆ S) (m : Divisor A.Place) (j : ↥S) :=
  if hj : j.val ∈ A.support then m ⟨j.val,hj⟩ else false

theorem pad_lift (m : Divisor A.Place) (j : A.Place) :
    pad A h m (lift A h j) = m j := by simp [pad,lift,j.property]

theorem pad_inj : Function.Injective (pad A h) := by
  intro m n e
  funext j
  simpa only [pad_lift] using congrFun e (lift A h j)

theorem off {m : Divisor ↥S} (hm : m ∉ Set.range (pad A h)) :
    ∃ j : ↥S, j.val ∉ A.support ∧ m j = true := by
  by_contra! he
  apply hm
  refine ⟨fun j => m (lift A h j),?_⟩
  funext j
  by_cases hj : j.val ∈ A.support
  · simp [pad,hj,lift]
  · simp [pad,hj,he j hj]

theorem prod_pad {M : Type} [CommMonoid M] (m n : Divisor A.Place)
    (f : ℕ → Bool → Bool → M) (hf : ∀ p, f p false false = 1) :
    (∏ j : A.Place, f j.val (m j) (n j)) =
      ∏ j : ↥S, f j.val (pad A h m j) (pad A h n j) := by
  refine Fintype.prod_of_injective (lift A h) (fun _ _ e => Subtype.ext (congrArg (fun z : ↥S => z.val) e))
    _ _ ?_ ?_
  · intro j hj
    have hn : j.val ∉ A.support := fun e => hj ⟨⟨_,e⟩,rfl⟩
    simp [pad,hn,hf]
  · intro j
    rw [pad_lift,pad_lift]
    rfl

def num (m : Divisor ↥S) := ∏ j : ↥S, if m j then j.val else 1

theorem num_pad (m : Divisor A.Place) : num (pad A h m) = ix A m := by
  rw [← SharpDiagonal.num_univ]
  exact (prod_pad A h m m (fun p b _ => if b then p else 1) (by simp)).symm

def extend (h : A.support ⊆ S) (w : Divisor A.Place → ℝ) :=
  Function.extend (pad A h) w (fun _ => 0)

theorem extend_pad (w : Divisor A.Place → ℝ) (m : Divisor A.Place) :
    extend A h w (pad A h m) = w m := (pad_inj A h).extend_apply _ _ _

theorem extend_off (w : Divisor A.Place → ℝ) {m : Divisor ↥S} (hm : m ∉ Set.range (pad A h)) :
    extend A h w m = 0 := Function.extend_apply' _ _ _ hm

def prime (j : ↥S) : ℝ := j.val

theorem pad_coeff (w : Divisor A.Place → ℝ) (m : Divisor A.Place) :
    Squarefree.coeff prime (extend A h w) (pad A h m) = Squarefree.coeff A.p w m := by
  symm
  unfold Squarefree.coeff applyTo
  refine Fintype.sum_of_injective _ (pad_inj A h) _ _ ?_ ?_
  · intro d hd
    rw [extend_off A h w hd,mul_zero]
  · intro d
    rw [extend_pad]
    exact congrArg (· * w d) (prod_pad A h m d (fun p => Squarefree.inv p) (fun _ => rfl))

theorem coeff_off (w : Divisor A.Place → ℝ) {m : Divisor ↥S} (hm : m ∉ Set.range (pad A h)) :
    Squarefree.coeff prime (extend A h w) m = 0 := by
  obtain ⟨j,hj,he⟩ := off A h hm
  apply sum_eq_zero
  intro d _
  by_cases hd : d ∈ Set.range (pad A h)
  · obtain ⟨n,rfl⟩ := hd
    apply mul_eq_zero_of_left
    apply prod_eq_zero (mem_univ j)
    simp [pad,hj,he,Squarefree.inv]
  · rw [extend_off A h w hd,mul_zero]

end QuadraticTwists.Arithmetic.Sieve.CrossPad
