import QuadraticTwists.ConditionalProjection

/-! # The iterated cutoff limit after Lemma 16.2, including zero rectangle mass -/
noncomputable section
namespace QuadraticTwists.Gaussian
open Filter Finset Topology

variable {n : ℕ → ℕ}

theorem restrict_mass (D : Event n) (ρ : Vector n) (p : Laws n)
    (hn : ∀ k i, 0 ≤ ρ k i) (k : ℕ) (S : Finset (Fin (n k)))
    (hp : 0 < ∑ i ∈ D k, ρ k i) :
    (restrictLaw p ρ hn D k).mass S = (∑ i ∈ D k ∩ S, ρ k i) / ∑ i ∈ D k, ρ k i := by
  simp only [Law.mass,restrictLaw,dif_pos hp]
  rw [← sum_filter,filter_mem_eq_inter,inter_comm,← sum_div]

def cutoffMass (D : Event n) (ρ v w : Vector n) (a : ℝ) (k : ℕ) :=
  ∑ i ∈ D k ∩ (univ.filter fun i => a ≤ min |v k i| |w k i|), ρ k i

theorem cutoff_limit (D : Event n) (ρ v w : Vector n) (hn : ∀ k i, 0 ≤ ρ k i)
    {z : ℝ} (ht : Tendsto (fun k => ∑ i ∈ D k, ρ k i) atTop (𝓝 z))
    (h : 0 < z → ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop,
      (∑ i ∈ D k, ρ k i) / 10^16 < cutoffMass D ρ v w a k) :
    ∃ L : ℝ, Tendsto (fun a => liminf (cutoffMass D ρ v w a) atTop) (𝓝[>] 0) (𝓝 L) ∧
      z / 10^16 ≤ L := by
  let f := fun a => liminf (cutoffMass D ρ v w a) atTop
  have h₀ (a : ℝ) : ∀ᶠ k in atTop, 0 ≤ cutoffMass D ρ v w a k :=
    Eventually.of_forall fun k => sum_nonneg fun i _ => hn k i
  have h₁ (a : ℝ) : ∀ᶠ k in atTop, cutoffMass D ρ v w a k ≤ z+1 := by
    filter_upwards [ht.eventually_lt_const (lt_add_one z)] with k hk
    exact (sum_le_sum_of_subset_of_nonneg inter_subset_left (fun i _ _ => hn k i)).trans hk.le
  have hm : Antitone f := by
    intro a b hab
    apply liminf_le_liminf _
      (isBoundedUnder_of_eventually_ge (h₀ b))
      (isBoundedUnder_of_eventually_le (h₁ a)).isCoboundedUnder_ge
    refine Eventually.of_forall fun k => sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hn k i)
    intro i hi
    obtain ⟨hd,hb⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨hd,mem_filter.mpr ⟨mem_univ _,hab.trans (mem_filter.mp hb).2⟩⟩
  have hu : BddAbove (f '' Set.Ioi 0) := by
    refine ⟨z+1,?_⟩
    rintro _ ⟨a,_,rfl⟩
    apply liminf_le_of_le (isBoundedUnder_of_eventually_ge (h₀ a))
    intro b hb
    obtain ⟨_,hb',ha'⟩ := (hb.and (h₁ a)).exists
    exact hb'.trans ha'
  refine ⟨_,hm.tendsto_nhdsGT 0,?_⟩
  by_cases hz : 0 < z
  · obtain ⟨a,ha,he⟩ := h hz
    refine le_trans ?_ (le_csSup hu (Set.mem_image_of_mem f (Set.mem_Ioi.mpr ha)))
    apply (le_liminf_iff (isBoundedUnder_of_eventually_le (h₁ a)).isCoboundedUnder_ge
      (isBoundedUnder_of_eventually_ge (h₀ a))).mpr
    intro p hp
    filter_upwards [(ht.div_const (10^16)).eventually_const_lt hp,he] with k hk hk'
    exact hk.trans hk'
  · have hn' := le_liminf_of_le
      (isBoundedUnder_of_eventually_le (h₁ 1)).isCoboundedUnder_ge (h₀ 1)
    exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hz) (by norm_num : (0:ℝ) ≤ 10^16)).trans
      (hn'.trans (le_csSup hu (Set.mem_image_of_mem f (Set.mem_Ioi.mpr zero_lt_one))))

end QuadraticTwists.Gaussian

noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Intervals
open Finset Filter Topology Sieve TraceError ShortGaussian Gaussian Projection
open Transfer hiding c

variable (U : ℕ → Pair) (P : Finset ℕ)
    (E : PrimeEstimates) (H : SquareTrace.External) (F : Active.Fourier)
    (d : MixedInput.AdditiveDavenport)
    (hp : ∀ p ∈ P, Nat.Prime p)
    (hw : Tendsto (fun k => K (first (U k))) atTop atTop)
    (h₁ : ∀ k, (U k).D₁ = (U 0).D₁) (h₂ : ∀ k, (U k).D₂ = (U 0).D₂)
    (hf : ∀ k, forbidden (first (U k)) P = P) (hg : ∀ k, forbidden (second (U k)) P = P)
    (hω : ∀ k t, 0 < weight (U k).F t) (D : Ramanujan)
    (G : Cube P → ℝ) (hc : Continuous G) (hG : ∀ v, 0 ≤ G v) (M : MethodOfMoments)

include E H F d hp hw h₁ h₂ hf hg hω D hc hG M

theorem joint_cutoff (I J : Set ℝ) (hi : I.OrdConnected) (hj : J.OrdConnected) :
    let x := ShortGaussian.Z (Joint.left U) P (U 0).D₁
    let y := ShortGaussian.Z (Joint.left U) P (U 0).D₂
    let ρ := density P hp D G (Joint.left U)
    ∃ L : ℝ, Tendsto (fun a => liminf (cutoffMass (Gaussian.window x y I J) ρ
        (LeftV U P) (RightV U P) a) atTop) (𝓝[>] 0) (𝓝 L) ∧
      localMass P G * (normalMass I * normalMass J) / 10^16 ≤ L := by
  intro x y ρ
  have h := lemma_16_1 U P E H F d hp (a := θ) (by norm_num [θ]) (by norm_num [θ])
    hw h₁ h₂ hf hg hω D G hc hG M
  have hn : ∀ k i, 0 ≤ ρ k i := fun k i => mul_nonneg (hω k i).le (hG _)
  apply cutoff_limit (Gaussian.window x y I J) ρ (LeftV U P) (RightV U P) hn
    (h.plain.intervals I J hi hj)
  intro hz
  have e := lemma_16_2_fixed U P E H F d hp hw h₁ h₂ hf hg hω D G hc hG M I J hi hj hz
  obtain ⟨a,ha,he⟩ := e.2.2.2.1.positive_threshold
  refine ⟨a,ha,?_⟩
  filter_upwards [he,e.1] with k hk hp'
  change 0 < ∑ i ∈ Gaussian.window x y I J k, ρ k i at hp'
  change 1 / 10^16 < (restrictLaw (n := fun k => (U k).F.d)
    (fun k => uniform (U k).F) ρ hn (Gaussian.window x y I J) k).mass
      (univ.filter fun i => a ≤ min |LeftV U P k i| |RightV U P k i|) at hk
  rw [restrict_mass _ _ _ _ _ _ hp',lt_div_iff₀ hp'] at hk
  unfold cutoffMass
  exact lt_of_eq_of_lt (by ring) hk

end QuadraticTwists.Arithmetic.Joint.Intervals
