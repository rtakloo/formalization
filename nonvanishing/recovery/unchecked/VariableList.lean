import QuadraticTwists.UnionCount
/-! Fixed-size moving lists, relative to the mixed harmonic moments. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.VariableList
open Sieve Transfer TraceError Instance Finset Filter Topology Real Joint.Intervals Moments
open FixedList
open scoped Classical

theorem cross (R : ℕ → Pair) (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier)
    (T : Inputs (fun k => (R k).F)) (D : Ramanujan)
    (hw : Tendsto (fun k => K (Joint.left R k)) atTop atTop)
    (h₁ : Tendsto (fun k => log ((R k).D₁.q:ℝ) / log (K (Joint.left R k))) atTop (𝓝 0))
    (h₂ : Tendsto (fun k => log ((R k).D₂.q:ℝ) / log (K (Joint.right R k))) atTop (𝓝 0))
    {j : ℕ} (hj : 0 < j) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hsub : places j ⊆ P)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1/3) (hmix : MixedMeans R P a) :
    Tendsto (fun k => (tilted (R k).F j (T.pos k)).avg fun t =>
      (box (Joint.first (R k)) P a).value t * (box (Joint.second (R k)) P a).value t)
      atTop (𝓝 1) := by
  let G := fun x => max (cubeObs P j x) 0
  have hc : Continuous G := (cubeObs_cont P j).max continuous_const
  have ht := continuous_mixed R P hp D T.pos E H F ha ha' hw
    h₁ h₂ hmix G hc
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
    (hd : Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0)) (hs : ∀ k, sign (J k).F (J k).D = 1)
    {j : ℕ} (hj : 0 < j) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hsub : places j ⊆ P) {a : ℝ} (ha : 0 < a) (ha' : a < 1/3)
    (h : ℕ → ℝ) (hh : Tendsto h atTop atTop) :
    let μ := fun k => tilted (J k).F j (T.pos k)
    let V := stat J μ P a
    Tendsto ((family J μ).mean V) atTop (𝓝 1) ∧
    Tendsto ((family J μ).second V) atTop (𝓝 (1+1/a)) ∧
    Tendsto ((family J μ).leakage (centralEvent J μ h) (fun k i => |V k i|)) atTop (𝓝 0) := by
  intro μ V
  obtain ⟨δ,hδ,hb,hq⟩ := subpower_range J ha' hw hd
  have hsig : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1 := Eventually.of_forall hs
  have hr := assemble J μ P E hp hδ zero_lt_one ha hw hq
    (clipped_moments_on J E H F T D hj P hp hsub hδ zero_lt_one ha hb hw hsig hq)
  have h₂ := fixed_square J μ P ha hr hd
  refine ⟨mean_limit J μ P ha hr,h₂,?_⟩
  obtain ⟨B,hB,hdom⟩ := clip_domination J H.hecke D T hj
  have ht := smoothing_of_domination J _ μ P hB hdom
    (Joint.LogTilt.size_smoothing J P E H hp hδ zero_lt_one ha hb hw hq T.pos D h hh F hsig)
  exact absolute_leakage_limit J μ P ht h₂ (Eventually.of_forall fun _ => le_rfl)

structure Data (X : ℕ → Population) (n : ℕ) where
  D : Fin n → ℕ → Twist
  distinct : ∀ k, Function.Injective (fun i => (D i k).value)
  admissible : ∀ i k, sign (X k) (D i k) = 1
  values : ∀ i k, Continued (X k) (D i k)
  small : ∀ i, Tendsto (fun k => log ((D i k).q:ℝ) / log (FixedList.length X k)) atTop (𝓝 0)

variable {X : ℕ → Population} {n : ℕ} (U : Data X n)

def Data.atIndex (U : Data X Fin n) (i : Fin n) (k : ℕ) : Instance :=
  ⟨X k,U.D i k,U.values i k⟩

def Data.pair (U : Data X Fin n) (i l : Fin n) (h : i ≠ l) (k : ℕ) : Pair :=
  ⟨X k,U.D i k,U.D l k,fun e => h (U.distinct k e),U.admissible i k,U.admissible l k,
    U.values i k,U.values l k⟩

def Data.success (U : Data X Fin n) (h : ℕ → ℝ) (i : Fin n) (k : ℕ) (t : Fin (X k).d) :=
  (U.atIndex i k).scale (h k) ≤ ‖(U.values i k).central t‖

def Mixed : Prop := ∀ i l (he : i ≠ l) j, 0 < j → ∀ a : ℝ, 0 < a → a < 1/3 →
  MixedMeans (U.pair i l he) (places j) a

def Hit (h : ℕ → ℝ) (k : ℕ) : Set (Fin (X k).d) :=
  {t | ∃ i, U.success h i k t}

theorem clipped_list (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (d : Mixed U) (T : Inputs X) (D : Ramanujan)
    (hw : Tendsto (FixedList.length X) atTop atTop) (h : ℕ → ℝ) (hh : Tendsto h atTop atTop)
    {j : ℕ} (hj : 0 < j) :
    Lower ((weights X (clipped T j)).mass (Hit U h)) ((n:ℝ)/(n+3)) := by
  let P := places j
  let μ := clipped T j
  have hp := places_prime j
  have hsub : places j ⊆ P := Subset.refl _
  apply Family.fixed_list_of_pairs _ _ n
  intro a ha ha'
  let V : Fin n → (weights X μ).Stat := fun i k => (box (U.atIndex i k) P a).value
  have ht (i : Fin n) := single_row (U.atIndex i) E H F T D hw (U.small i)
    (U.admissible i) hj P hp hsub ha ha' h hh
  refine ⟨V,fun i => (ht i).1,?_,?_⟩
  · intro i
    exact event_leakage μ (fun k => {t | U.success h i k t}) (Hit U h) (V i)
      (fun k _ ht => ⟨i,ht⟩) (ht i).2.2
  · intro i l
    by_cases he : i = l
    · subst l
      rw [if_pos rfl]
      simp only [← sq]
      exact (ht i).2.1
    rw [if_neg he,add_zero]
    exact cross (U.pair i l he) E H F T D hw (U.small i) (U.small l)
      hj P hp hsub ha ha' (d i l he j hj a ha ha')

variable (E : PrimeEstimates) (H : SquareTrace.External) (F : Active.Fourier)
    (d : Mixed U) (T : Inputs X) (D : Ramanujan)
    (hw : Tendsto (FixedList.length X) atTop atTop) (h : ℕ → ℝ) (hh : Tendsto h atTop atTop)
include E H F d T D hw hh

theorem list_lower :
    Lower (probability (X := X) (clipped T 1) (Hit U h)) ((n:ℝ)/(n+3)) ∧
    Lower (probability (X := X) (fun k => uniform (X k)) (Hit U h)) ((n:ℝ)/(n+3)) :=
  ⟨clipped_list U E H F d T D hw h hh one_pos,
    transfer_lower T _ _ fun _ hj => clipped_list U E H F d T D hw h hh hj⟩

theorem finite_union :
    (n:ℝ)/(n+3) ≤ liminf (probability (X := X) (clipped T 1) (Hit U h)) atTop ∧
    (n:ℝ)/(n+3) ≤ liminf (probability (X := X) (fun k => uniform (X k)) (Hit U h)) atTop := by
  obtain ⟨ha,hb⟩ := list_lower U E H F d T D hw h hh
  exact ⟨lower_liminf (X := X) _ _ ha,lower_liminf (X := X) _ _ hb⟩
end QuadraticTwists.Arithmetic.VariableList
