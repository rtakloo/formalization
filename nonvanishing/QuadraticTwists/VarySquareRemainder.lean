import QuadraticTwists.VarySquareMixed

/-! # Mixed sharp-mollifier remainder after moving Gaussian insertions, §20.3 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VarySquare
open Finset Real Filter Topology Sieve TraceError Aggregate PrimeMoment ShortGaussian
open Sieve.MixedTransport WalkTrace Sieve.SmallProduct HarmonicBox Squarefree

variable (U : ℕ → Pair) (P : Finset ℕ) (T : ℕ → Finset ℕ) (x y : ℕ → ℕ → ℝ) (i j : ℕ)

theorem mixed_form (a : ℝ) (k r : ℕ) (S : Finset ℕ) (γ : ℕ → ℝ)
    (H : SecondStart.Hecke) (hp : ∀ p ∈ T k, Nat.Prime p)
    (hs : ∀ s ∈ S, LocalIndex P s)
    (he : ∀ t, eigen (U k).F t r * Sieve.test (first (U k)) P t *
      Sieve.test (second (U k)) P t = ∑ s ∈ S, γ s * eigen (U k).F t s) :
    let A := box (first (U k)) P a
    let B := box (second (U k)) P a
    mean (U k).F (fun t => eigen (U k).F t r *
        (A.value t * B.value t * monomial (Joint.left U) T x y i j k t)) -
      form A B S γ (insertPair (T k) (x k) (y k) i j (mixedMain (U k))) /
        (4*A.normalizer*B.normalizer) =
      form A B S γ (insertPair (T k) (x k) (y k) i j (mixedError (U k))) /
        (4*A.normalizer*B.normalizer) := by
  intro A B
  let g := fun t => ((U k).X.central t).re * ((U k).Y.central t).re
  have herror : mixedError (U k) = fun n => base (U k).F g n - mixedMain (U k) n := by
    funext n
    simp only [mixedError,base,g,mul_assoc,mul_comm,mul_left_comm]
  let v := monomial (Joint.left U) T x y i j k
  have hv : form A B S γ (insertPair (T k) (x k) (y k) i j (base (U k).F g)) =
      form A B S γ (base (U k).F (fun t => g t * v t)) := by
    apply form_congr _ _ _ _ (fun s h => (hs s h).1)
    intro n hn
    rw [insert_mean hp _ _ H _ _ i j n hn]
    simp only [base,v,monomial,Joint.left,first,mul_assoc,mul_comm,mul_left_comm]
  rw [form_base A B S γ rfl hs H] at hv
  have hu : insertPair (T k) (x k) (y k) i j (mixedError (U k)) =
      fun n => insertPair (T k) (x k) (y k) i j (base (U k).F g) n -
        insertPair (T k) (x k) (y k) i j (mixedMain (U k)) n := by
    unfold insertPair
    rw [herror,act_sub,act_sub]
  rw [hu,form_sub,hv,sub_div]
  refine congrArg (fun z : ℝ => z - _) ?_
  rw [mean,mean,sum_div]
  refine sum_congr rfl fun t _ => ?_
  simp only [A,B,g,v,box,Joint.left,first,second,Sieve.Box.value,Sieve.Box.moll,central]
  simp only [rawPoly,mix,monomial_eq _ _ H,← he t,first,second]
  ring

theorem mixed_remainder (S : Finset ℕ) (γ : ℕ → ℕ → ℝ) {a : ℝ}
    (ha : 0 < a) (ha' : a < 1/3)
    (H : SquareTrace.External) (F : Active.Fourier)
    (hw : Tendsto (fun k => K (first (U k))) atTop atTop)
    (hi : Tendsto (fun k => log ((U k).D₁.q:ℝ) / log (K (first (U k)))) atTop (𝓝 0))
    (hj : Tendsto (fun k => log ((U k).D₂.q:ℝ) / log (K (first (U k)))) atTop (𝓝 0))
    (hT : ∀ k, T k ⊆ primes (Y (K (first (U k))))) (hb : RowBound x y)
    (r : ℕ) (hs : ∀ s ∈ S, LocalIndex P s)
    (hg : ∃ G : ℝ, 0 < G ∧ ∀ k, ∀ s ∈ S, |γ k s| ≤ G)
    (he : ∀ k t, eigen (U k).F t r * Sieve.test (first (U k)) P t *
      Sieve.test (second (U k)) P t = ∑ s ∈ S, γ k s * eigen (U k).F t s) :
    Tendsto (fun k => let A := box (first (U k)) P a
      let B := box (second (U k)) P a
      mean (U k).F (fun t => eigen (U k).F t r *
        (A.value t * B.value t * monomial (Joint.left U) T x y i j k t)) -
      form A B S (γ k) (insertPair (T k) (x k) (y k) i j (mixedMain (U k))) /
        (4*A.normalizer*B.normalizer)) atTop (𝓝 0) := by
  obtain ⟨L,hL,hl⟩ := cover S
  have ht := vanish_form (fun k => first (U k)) (fun k => second (U k)) P hw
    (fun _ => rfl) ha ha' S γ hL (fun s h => ⟨(hs s h).1,hl s h⟩) hg
    (fun k => insertPair (T k) (x k) (y k) i j (mixedError (U k)))
    (fun t ht hat => inserted_mixed U T x y i j ⟨H.first,H.hecke,H.poisson⟩ F hw hi hj hT hb ha ht hat hL)
  have hn (k : ℕ) := h_one (box (first (U k)) P a) (valid _ _ ha)
  have hm (k : ℕ) := h_one (box (second (U k)) P a) (valid _ _ ha)
  exact (normalize_error ht hn hm).congr fun k =>
    (mixed_form U P T x y i j a k r S (γ k) H.hecke
      (fun p h => (mem_filter.mp (hT k h)).2) hs (he k)).symm

end QuadraticTwists.Arithmetic.Joint.VarySquare
