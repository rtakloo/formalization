import QuadraticTwists.MovingTrace
import QuadraticTwists.LogScale

/-! # Exact reduction of the square insertion for varying conductors -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve Finset Real Filter Topology TraceError PrimeMoment ShortGaussian
open WalkTrace Aggregate Sieve.MixedTransport HarmonicBox Squarefree Offset

variable (J : ℕ → Instance) (P : Finset ℕ) (a : ℝ) (y : ℕ → ℕ → ℝ) (i j : ℕ)

def squareTerm (k : ℕ) (S : Finset ℕ) (γ f : ℕ → ℝ) :=
  let A := box (J k) P a
  form A A S γ (shifted J P i j a y k f) / (4*A.normalizer*A.normalizer)

theorem moving_identity (k r : ℕ) (S : Finset ℕ) (γ : ℕ → ℝ)
    (H : SecondStart.Hecke) (hs : ∀ s ∈ S, LocalIndex P s)
    (ht : ∀ t, eigen (J k).F t r * Sieve.test (J k) P t ^ 2 = ∑ s ∈ S, γ s * eigen (J k).F t s) :
    let A := box (J k) P a
    mean (J k).F (fun t => eigen (J k).F t r * (A.value t ^ 2 *
      monomial J (shortSet J P a) (movingRow J) y i j k t)) -
      squareTerm J P a y i j k S γ (squareMain (J k)) =
      squareTerm J P a y i j k S γ (squareError (J k)) := by
  intro A
  let g := fun t => central (J k) t ^ 2
  have he : squareError (J k) = fun n => base (J k).F g n - squareMain (J k) n := by
    funext n
    simp only [squareError,base,g,mul_comm]
  let v := monomial J (shortSet J P a) (movingRow J) y i j k
  have hp (p : ℕ) (h : p ∈ shortSet J P a k) := (Typical.Compare.small_mem h).1
  have hv : form A A S γ (shifted J P i j a y k (base (J k).F g)) =
      form A A S γ (base (J k).F (fun t => g t * v t)) := by
    apply form_congr _ _ _ _ (fun s h => (hs s h).1)
    intro n hn
    rw [shifted,insert_mean hp _ _ H _ _ i j n hn]
    simp only [base,v,monomial,mul_assoc,mul_comm,mul_left_comm]
  rw [form_base A A S γ rfl hs H] at hv
  have hu : shifted J P i j a y k (squareError (J k)) = fun n =>
      shifted J P i j a y k (base (J k).F g) n -
      shifted J P i j a y k (squareMain (J k)) n := by
    unfold shifted insertPair
    rw [he,act_sub,act_sub]
  unfold squareTerm
  dsimp only
  rw [hu,form_sub,hv,sub_div]
  refine congrArg (fun z : ℝ => z - _) ?_
  rw [mean,mean,sum_div]
  refine sum_congr rfl fun t _ => ?_
  simp only [A,box,Sieve.Box.value,Sieve.Box.moll,g,v,central]
  simp only [rawPoly,mix,monomial_eq _ _ H,← ht t]
  ring

theorem moving_remainder {δ M : ℝ} (hd : 0 ≤ δ) (hm : 0 < M)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    (ha : 0 < a) (ha' : a < (1-2*δ)/3) (hsig : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (H : SquareTrace.External) (F : Active.Fourier)
    (hy : ∀ k p, |y k p| = |movingRow J k p|) (r : ℕ) (S : Finset ℕ) (γ : ℕ → ℕ → ℝ)
    (hs : ∀ s ∈ S, LocalIndex P s) (hg : ∃ G : ℝ, 0 < G ∧ ∀ k, ∀ s ∈ S, |γ k s| ≤ G)
    (he : ∀ k t, eigen (J k).F t r * Sieve.test (J k) P t ^ 2 =
      ∑ s ∈ S, γ k s * eigen (J k).F t s) :
    Tendsto (fun k => mean (J k).F (fun t => eigen (J k).F t r * ((box (J k) P a).value t ^ 2 *
      monomial J (shortSet J P a) (movingRow J) y i j k t)) -
      squareTerm J P a y i j k S (γ k) (squareMain (J k))) atTop (𝓝 0) := by
  obtain ⟨L,hL,hl⟩ := cover S
  have hv := shifted_vanish J P hd hm hw hq ha ha' hsig H F hy i j S γ hL
    (fun s h => ⟨(hs s h).1,hl s h⟩) hg
  have hn (k : ℕ) := h_one (box (J k) P a) (valid _ _ ha)
  exact (normalize_error hv hn hn).congr fun k =>
    (moving_identity J P a y i j k r S (γ k) H.hecke hs (he k)).symm

end QuadraticTwists.Arithmetic.Joint.LogTilt
