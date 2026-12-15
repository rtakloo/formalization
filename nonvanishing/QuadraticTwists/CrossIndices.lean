import QuadraticTwists.CrossCommon
import QuadraticTwists.CrossCharacter

/-! Squarefree reindexing for the diagonal in §20.3. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve.CrossPad
open Squarefree HarmonicBox Finset
open QuadraticTwists.Exceptions

theorem sq_ix (A : Box) (m : Divisor A.Place) : _root_.Squarefree (ix A m) := by
  apply (Nat.squarefree_iff_factorization_le_one (ix_pos A m).ne').mpr
  intro p
  by_cases hp : p ∈ A.support
  · have h := ix_val A m ⟨p,hp⟩
    change (ix A m).factorization p = _ at h
    rw [h]
    split <;> simp
  · rw [ix,outside (in_support A) _ hp]
    simp

theorem selected (A : Box) {p : ℕ} (hp : p.Prime) (m : Divisor A.Place)
    (hd : p ∣ ix A m) : p ∈ A.support := by
  by_contra hn
  have h := hp.factorization_pos_of_dvd (ix_pos A m).ne' hd
  rw [ix,outside (in_support A) _ hn] at h
  exact lt_irrefl _ h

theorem pad_iff (A : Box) {S : Finset ℕ} (h : A.support ⊆ S) (m : Divisor A.Place)
    (j : ↥S) (hp : j.val.Prime) : pad A h m j = true ↔ j.val ∣ ix A m := by
  by_cases hj : j.val ∈ A.support
  · have e := ix_val A m ⟨j.val,hj⟩
    rw [hp.dvd_iff_one_le_factorization (ix_pos A m).ne']
    simp [pad,hj,e]
    split <;> simp_all
  · simp [pad,hj,show ¬ j.val ∣ ix A m from fun hd => hj (selected A hp m hd)]

theorem ix_exists (A : Box) {n : ℕ} (hs : _root_.Squarefree n)
    (hx : (n:ℝ) ≤ A.X) (hf : ∀ p : ℕ, p.Prime → p ∣ n → p ∉ forbidden A.J A.P) :
    ∃ m, ix A m = n := by
  let m : Divisor A.Place := fun j => decide (j.val ∣ n)
  refine ⟨m,Nat.factorization_inj (ix_pos A m).ne' hs.ne_zero ?_⟩
  ext p
  rw [PairEuler.sq_fact (sq_ix A m),PairEuler.sq_fact hs]
  by_cases hp : p.Prime
  · by_cases h : p ∈ A.support
    · have he := pad_iff A (Finset.Subset.refl A.support) m ⟨p,h⟩ hp
      simp [pad,h,m] at he
      simp [hp,he,m]
    · have hn : ¬p ∣ n := by
        intro hd
        have hle := (show (p:ℝ) ≤ n by exact_mod_cast Nat.le_of_dvd hs.ne_zero.bot_lt hd).trans hx
        exact h (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
          (Nat.lt_succ_of_le (Nat.le_floor hle)),hp⟩,hf p hp hd⟩)
      simp [hp,hn,show ¬p ∣ ix A m from fun hd => h (selected A hp m hd)]
  · simp [hp]

end QuadraticTwists.Arithmetic.Sieve.CrossPad
