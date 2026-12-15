import QuadraticTwists.ListTransfer
import QuadraticTwists.GrowingSelection
import QuadraticTwists.GrowingLaw

/-! The actual row events in §20.4. Nonnegativity is the standard
Kohnen–Zagier input also used in §16. -/
noncomputable section
namespace QuadraticTwists.Exceptions.ListCharacters.Batch
open Arithmetic Arithmetic.Sieve Arithmetic.Transfer Arithmetic.TraceError Arithmetic.Instance
open Filter Topology Real Finset
open scoped Classical

def results (b : Batch) (u : ℝ) (ν : Law b.F.d) : Lists.Row where
  n := b.F.d
  t := b.count
  pos := b.pos
  μ := ν
  success x := univ.filter fun i => b.base.scale u ≤ central (b.single i) x

variable (b : ℕ → Batch) (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (D : Ramanujan)
    (ho : OrderedAtOne) {C : ℝ} (hH : Ratio.Hadamard C)
    (tz : Density zeros)
    (hk : Tendsto (fun n => (b n).k) atTop atTop)
    (ht : Tendsto (fun n => ((b n).count : ℝ)) atTop atTop)
    (h : ℕ → ℝ) (hh : Tendsto h atTop atTop)
    (hnn : ∀ n i x, 0 ≤ central ((b n).single i) x)
    {δ M : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1/2) (hm : 0 < M)
    (hq : ∀ᶠ n in atTop, ∀ i, (((b n).twist i).q:ℝ) ≤ M*(b n).k^δ)

include E H F D ho hH hk ht hh hnn hd hd' hm hq

omit hd' in
theorem estimates (T : Inputs (fun k => (b k).F)) {N : ℕ} (hN : 0 < N) :
    Estimates (fun n => (b n).results (h n) (μ b T N n)) (fun n => (b n).row)
      (fun n => (b n).k) δ := by
  intro a ha ha'
  let r := fun n => (b n).results (h n) (μ b T N n)
  let v : ∀ n, (r n).Values := fun n x i => V b N a n i x
  let bad := fun n => (b n).row.bad (radius a (b n).k (b n).count)
  have hc := one_column b E H F T D hN hd hm ha ha' hk hq h hh
  have hp := clipped_pair b E H F T D hN hd hm ha ha' hk hq ho hH ht
  obtain ⟨ε,he,h₁,h₂,h₃⟩ := Lists.uniform_columns r v bad (d := 1+(1+δ)/a)
    (fun i => (hc i).1) (fun i => (hc i).2.1) (fun i j => by
      apply (hp i j).congr
      intro n
      apply congrArg (μ b T N n).avg
      funext x
      by_cases he : Good b a n (i n) (j n)
      · rw [residual,if_pos he,Lists.masked,if_pos (show j n ∉ bad n (i n) from he)]
      · rw [residual,if_neg he,Lists.masked,if_neg (show ¬ j n ∉ bad n (i n) from he)])
  refine ⟨v,ε,he,h₁,h₂,?_,Lists.averaged_failure r v ?_⟩
  · filter_upwards [h₃] with n h₃'
    intro i j hij hz
    apply h₃' i j
    simp only [bad,Products.bad,mem_insert,mem_filter,mem_univ,true_and,not_or]
    exact ⟨hij.symm,hz⟩
  · intro i
    apply (hc i).2.2.congr
    intro n
    apply congrArg (μ b T N n).avg
    funext x
    have e : ‖((b n).continuation (i n)).central x‖ = central ((b n).single (i n)) x := by
      have eq := FirstMoment.center_real H.first ((b n).single (i n))
        ((b n).admissible (i n)) x
      change ‖((b n).single (i n)).X.central x‖ = _
      rw [← eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hnn n (i n) x)]
    change miss b h N a n (i n) x = if i n ∈ (r n).success x then 0 else |V b N a n (i n) x|
    simp only [miss,e,r,results,mem_filter,mem_univ,true_and]

def Claim (b : ℕ → Batch) (h : ℕ → ℝ) (δ : ℝ) (ν : ∀ n, Law (b n).F.d) : Prop :=
  (∀ α : ℝ, 0 < α → α < 1 →
    limsup (fun n => ((b n).results (h n) (ν n)).prob α) atTop ≤
      min 1 (4*(1+δ)/(1-2*δ)*(α/(1-α)))) ∧
  (∀ s : ℕ → ℕ, Tendsto (fun n => (s n:ℝ)/(b n).count) atTop (𝓝 0) →
    Tendsto (fun n => ((b n).results (h n) (ν n)).enough (s n)) atTop (𝓝 1))

include tz

theorem clipped (T : Inputs (fun k => (b k).F)) {N : ℕ} (hN : 0 < N) :
    Claim b h δ (μ b T N) :=
  theorem20_1 (r := fun n => (b n).results (h n) (μ b T N n))
    (p := fun n => (b n).row) tz hk ht hd' (M := M) hq
    (estimates b E H F D ho hH hk ht h hh hnn hd hm hq T hN)

theorem both (T : Inputs (fun k => (b k).F)) :
    Claim b h δ (μ b T 1) ∧ Claim b h δ (fun n => uniform (b n).F) := by
  have hc := fun N hN => clipped b E H F D ho hH tz hk ht h hh hnn hd hd' hm hq T (N := N) hN
  refine ⟨hc 1 one_pos,?_,?_⟩
  · intro α ha ha'
    exact transfer_upper T (fun n => ((b n).results (h n) (uniform (b n).F)).few α)
      (fun N hN => (hc N hN).1 α ha ha')
  · intro s hs
    exact transfer_one T (fun n => univ.filter fun x =>
      s n ≤ (((b n).results (h n) (uniform (b n).F)).success x).card)
      (fun N hN => (hc N hN).2 s hs)

end QuadraticTwists.Exceptions.ListCharacters.Batch
