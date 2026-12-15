import QuadraticTwists.SimpleZeroReduction

/-! §21.1. A local test expansion for the first derivative moments,
including the lowering term at each prime dividing a local index. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve TraceError Filter Topology Finset Real Squarefree Typical HarmonicBox
open Sieve.Correction

theorem expand_once {Q : Finset ℕ} (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (ht : P ⊆ Q)
    (H : SecondStart.Hecke) :
    ∃ F : Instance → (ℕ → ℝ) → ℕ → ℝ,
      (∀ n, LocalIndex Q n → Represented Q (fun J f => F J f n)) ∧
      (∀ J i n, 0 < n → F J (eigen J.F i) n = eigen J.F i n * test J P i) ∧
      (∀ J n, F J (fun s => 2*alpha J.D s) n = testedMain J.D P n) := by
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨fun _ f => f,fun _ hn => evaluation hn,?_,?_⟩
    · simp [test]
    · simp [testedMain]
  | @insert p P ho ih =>
    have hp := hP p (mem_insert_self _ _)
    have hu := ht (mem_insert_self p P)
    have hs : ∀ q ∈ P, Nat.Prime q := fun q hq => hP q (mem_insert_of_mem hq)
    obtain ⟨F,hF,h₁,h₂⟩ := ih hs ((subset_insert p P).trans ht)
    refine ⟨fun J f => act J.D p (F J f),act_represented hp hu (F := F) hF,?_,?_⟩
    · intro J i n hn
      have h : ∀ n, 0 < n → 1 * F J (eigen J.F i) n =
          (fun _ : ℕ => test J P i) n * eigen J.F i n :=
        fun n hn => by rw [one_mul,h₁ J i n hn,mul_comm]
      have hh := act_transport J.D hp (fun _ => rfl) h n hn
      rw [one_mul,act_eigen J.D H _ _ hp hn] at hh
      dsimp only
      rw [hh,test,test,prod_insert ho]
      ring
    · intro J n
      rw [testedMain_insert J.D ho hp hs]
      simp only [act,h₂]

theorem local_once (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) {r : ℕ}
    (hr : LocalIndex P r) (H : SecondStart.Hecke) :
    ∃ (S : Finset ℕ) (γ : Instance → ℕ → ℝ) (G : ℝ), 0 < G ∧
      (∀ s ∈ S, LocalIndex P s) ∧ (∀ J s, |γ J s| ≤ G) ∧
      (∀ J i, eigen J.F i r * test J P i = ∑ s ∈ S, γ J s * eigen J.F i s) ∧
      (∀ J, (∑ s ∈ S, γ J s * alpha J.D s) = if r = 1 then 1 else 0) := by
  obtain ⟨F,hF,h₁,h₂⟩ := expand_once P hp (Subset.refl P) H
  obtain ⟨S,γ,G,hG,hs,hγ,he⟩ := hF r hr
  refine ⟨S,γ,G,hG,hs,hγ,fun J i => (h₁ J i r hr.1).symm.trans (he J _),?_⟩
  intro J
  have h := h₂ J r
  dsimp only at he
  rw [he,testedMain] at h
  simp_rw [mul_left_comm (γ J _) 2,← mul_sum] at h
  by_cases ho : r = 1
  · have hc : ∀ q ∈ P, ¬q ∣ 1 := fun q hq h => (hp q hq).ne_one (Nat.dvd_one.mp h)
    rw [ho,if_pos hc,alpha_one] at h
    rw [if_pos ho]
    linarith
  · obtain ⟨p,hp',hd⟩ := Nat.exists_prime_and_dvd ho
    have hn : ¬∀ q ∈ P, ¬q ∣ r := fun hx => hx p (hr.2 _ hp' hd) hd
    rw [if_neg hn] at h
    rw [if_neg ho]
    linarith

def traceSingle (I : Instance) (U : Fin I.F.d → ℝ) (r : ℕ) :=
  mean I.F (fun i => eigen I.F i r * U i)

def oneTerm (B : Box) (w : Divisor B.Place → ℝ) (s : ℕ) (A : ℕ → ℝ) :=
  ∑ m, Squarefree.coeff B.p w m * (alpha B.J.D (ix B m) * A (s*ix B m))

theorem linear_expansion (I : Instance) (P : Finset ℕ) (a : ℝ) (H : SecondStart.Hecke)
    (U : Fin I.F.d → ℝ) (w : ℝ → ℝ) (r : ℕ) (S : Finset ℕ) (γ : ℕ → ℝ)
    (hS : ∀ s ∈ S, LocalIndex P s)
    (ht : ∀ i, eigen I.F i r * test I P i = ∑ s ∈ S, γ s * eigen I.F i s) :
    let B := boxAt I P a
    mean I.F (fun i => eigen I.F i r * (U i * M I P a w i)) =
      ∑ s ∈ S, γ s * (oneTerm B (profileOf B w) s (traceSingle I U) / denom I P) := by
  intro B
  have he (i) : eigen I.F i r * (U i * M I P a w i) =
      (∑ s ∈ S, γ s * eigen I.F i s) *
      mix (Squarefree.coeff B.p (profileOf B w)) B.monomial i * U i / denom I P := by
    rw [← ht]
    change eigen I.F i r * (U i * (test I P i *
      mix (Squarefree.coeff B.p (profileOf B w)) B.monomial i / denom I P)) = _
    ring
  simp only [oneTerm,traceSingle,mean,he,← mul_div_assoc,← sum_div]
  refine congrArg (fun x : ℝ => x / denom I P) ?_
  simp_rw [mix,sum_mul,mul_sum,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  rw [sum_comm]
  refine sum_congr rfl fun m _ => sum_congr rfl fun i _ => ?_
  have hz := insert_local_monomial B m H i (hS s hs).1 (hS s hs).2
  change eigen I.F i s * B.monomial m i =
    alpha B.J.D (ix B m) * eigen I.F i (s*ix B m) at hz
  linear_combination TraceError.weight I.F i * γ s * Squarefree.coeff B.p (profileOf B w) m * U i * hz

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
