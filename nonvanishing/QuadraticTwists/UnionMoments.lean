import QuadraticTwists.MovingSize
import QuadraticTwists.WindowSurplus
import QuadraticTwists.MixedLimit

/-! # Fixed-list moments and absolute leakage at the sharper threshold (§19) -/
noncomputable section
namespace QuadraticTwists.Arithmetic.FixedList
open Sieve Transfer TraceError Instance Finset Filter Topology Real Joint.Intervals Moments
open scoped Classical

theorem cross (R : ℕ → Pair) (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (d : MixedInput.AdditiveDavenport)
    (T : Inputs (fun k => (R k).F)) (D : Ramanujan)
    (hw : Tendsto (fun k => K (Joint.left R k)) atTop atTop)
    (h₁ : ∀ k, (R k).D₁ = (R 0).D₁) (h₂ : ∀ k, (R k).D₂ = (R 0).D₂)
    {j : ℕ} (hj : 0 < j) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hsub : places j ⊆ P)
    (hf : ∀ k, forbidden (Joint.first (R k)) P = P)
    (hg : ∀ k, forbidden (Joint.second (R k)) P = P)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1/3) :
    Tendsto (fun k => (tilted (R k).F j (T.pos k)).avg fun t =>
      (box (Joint.first (R k)) P a).value t * (box (Joint.second (R k)) P a).value t)
      atTop (𝓝 1) := by
  let G := fun x => max (cubeObs P j x) 0
  have hc : Continuous G := (cubeObs_cont P j).max continuous_const
  have ht := continuous_mixed R P hp D T.pos E H F ha ha' hw
    (fixed_subpower (Joint.left R) hw h₁) (fixed_subpower (Joint.right R) hw h₂)
    (mixed_means R E H F d hw h₁ h₂ P hp hf hg ha ha') G hc
  letI := satoTate_probability
  have hu := harmonic_vertical (Joint.left R) P hp D H.hecke H.first.petersson hw T.pos
    satoTate satoTate_ortho G hc
  simp only [mul_one] at hu
  have he (X : Population) (t : Fin X.d) :
      weight X t * G (coords P hp D X t) = raw X j t := by
    rw [raw,show G _ = _ from congrArg (fun z => max z 0) (cubeObs_eval P hp D H.hecke j hsub X t)]
  have hv : Tendsto (fun k => total (R k).F j) atTop
      (𝓝 (∫ z, G z ∂(MeasureTheory.Measure.pi fun _ : ↥P => satoTate))) := by
    simpa only [he,total] using hu
  have hm := ge_of_tendsto hv (total_adequate T hj |>.mono fun k hk => hk.le)
  have hz := ht.div hv (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hm))
  rw [div_self (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hm))] at hz
  refine hz.congr' ?_
  filter_upwards [total_adequate T hj] with k hk
  simp only [Pi.div_apply]
  rw [div_eq_iff (by linarith : total (R k).F j ≠ 0),mul_comm _ (total _ _),Law.avg,mul_sum]
  unfold mean
  exact sum_congr rfl fun t _ => by rw [← mul_assoc,he,← mul_assoc (total _ _),Transfer.scaled]

theorem single_row (J : ℕ → Instance) (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (T : Inputs (fun k => (J k).F)) (D : Ramanujan)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hd : ∀ k, (J k).D = (J 0).D) (hs : ∀ k, sign (J k).F (J k).D = 1)
    {j : ℕ} (hj : 0 < j) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hsub : places j ⊆ P) {a : ℝ} (ha : 0 < a) (ha' : a < 1/3)
    (h : ℕ → ℝ) (hh : Tendsto h atTop atTop) :
    let μ := fun k => tilted (J k).F j (T.pos k)
    let V := stat J μ P a
    Tendsto ((family J μ).mean V) atTop (𝓝 1) ∧
    Tendsto ((family J μ).second V) atTop (𝓝 (1+1/a)) ∧
    Tendsto ((family J μ).leakage (centralEvent J μ h) (fun k i => |V k i|)) atTop (𝓝 0) := by
  intro μ V
  have hm : (0:ℝ) < (J 0).D.q := by exact_mod_cast (J 0).D.positive
  have hq := Joint.LogTilt.fixed_conductor J hd
  have hsig : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1 := Eventually.of_forall hs
  have hb : a < (1-2*(0:ℝ))/3 := by linarith
  have hr := assemble J μ P E hp le_rfl hm ha hw hq
    (clipped_moments_on J E H F T D hj P hp hsub le_rfl hm ha hb hw hsig hq)
  have h₂ := fixed_square J μ P ha hr (fixed_subpower J hw hd)
  refine ⟨mean_limit J μ P ha hr,h₂,?_⟩
  obtain ⟨B,hB,hdom⟩ := clip_domination J H.hecke D T hj
  have ht := smoothing_of_domination J _ μ P hB hdom
    (Joint.LogTilt.size_smoothing J P E H hp le_rfl hm ha hb hw hq T.pos D h hh F hsig)
  exact absolute_leakage_limit J μ P ht h₂ (Eventually.of_forall fun _ => le_rfl)

end QuadraticTwists.Arithmetic.FixedList
