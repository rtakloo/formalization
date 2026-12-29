import HilbertHarmonicPowerThreshold
import HilbertHarmonicOrdinaryQuarter

/-! §22, lines 5070–5071. Logarithmic thresholds on the eligible weights. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset Filter Topology QuadraticTwists.Moments
open scoped Classical
variable {ι : Type}

def harmonicEligibleDensity (P : ℕ → Prop) (q : ℝ) (s t : ℕ → Finset ι) : Prop :=
  (∀ g : ℕ → ℕ, StrictMono g → (∀ j, P (g j)) →
    q ≤ liminf (fun j => ((t (g j)).card : ℝ) / (s (g j)).card) atTop) ∧
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, P n → q - δ < ((t n).card : ℝ) / (s n).card

theorem harmonic_eligible_density (P : ℕ → Prop) (q : ℝ) (s t : ℕ → Finset ι)
    (lower : ∀ g : ℕ → ℕ, StrictMono g → (∀ j, P (g j)) →
      q ≤ liminf (fun j => ((t (g j)).card : ℝ) / (s (g j)).card) atTop) :
    harmonicEligibleDensity P q s t := by
  refine ⟨lower,?_⟩
  intro δ hδ
  by_contra bad
  obtain ⟨g,hg,fail⟩ := extraction_of_frequently_atTop (not_eventually.mp bad)
  have ok (j) : P (g j) := by
    by_contra hn
    exact fail j (fun hj => (hn hj).elim)
  have bound : IsBoundedUnder (· ≥ ·) atTop
      (fun j => ((t (g j)).card : ℝ) / (s (g j)).card) :=
    ⟨0,eventually_map.mpr (Eventually.of_forall (fun j => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))⟩
  obtain ⟨j,hj⟩ := (eventually_lt_of_lt_liminf
    ((sub_lt_self q hδ).trans_le (lower g hg ok)) bound).exists
  exact fail j (fun _ => hj)

def harmonicLogDensity (P : ℕ → Prop) (q : ℝ) (s : ℕ → Finset ι)
    (Z : ℕ → ι → ℂ) (K : ℕ → ℝ) (e : ℝ) : Prop :=
  harmonicEligibleDensity P q s
    (fun n => (s n).filter fun i => Real.log (K n) ^ (-1/2-e) < ‖Z n i‖) ∧
  harmonicEligibleDensity P q s (fun n => (s n).filter fun i => Z n i ≠ 0)

theorem harmonic_power_density (P : ℕ → Prop) (q : ℝ) (s : ℕ → Finset ι)
    (Z : ℕ → ι → ℂ) (K : ℕ → ℝ) (hk : Tendsto K atTop atTop)
    (input : ∀ h : ℕ → ℝ, Tendsto h atTop atTop →
      ∀ g : ℕ → ℕ, StrictMono g → (∀ j, P (g j)) →
      q ≤ liminf (fun j => ((harmonicFullEvent K h s Z (g j)).card : ℝ) /
        (s (g j)).card) atTop) (e : ℝ) (he : 0 < e) :
    harmonicLogDensity P q s Z K e := by
  let h := fun n => e * Real.sqrt (Real.log (Real.log (K n)))
  have hh : Tendsto h atTop atTop := central_threshold_power_tendsto hk he
  let t := fun n => (s n).filter fun i => Real.log (K n) ^ (-1/2-e) < ‖Z n i‖
  have large := (Real.tendsto_log_atTop.comp hk).eventually (eventually_ge_atTop (1:ℝ))
  have power : harmonicEligibleDensity P q s t := by
    apply harmonic_eligible_density
    intro g hg hp
    refine liminf_ratio_mono (fun j => harmonicFullEvent K h s Z (g j))
      (fun j => t (g j)) (fun j => s (g j)) ?_ (fun _ => filter_subset _ _)
      (input h hh g hg hp)
    filter_upwards [hg.tendsto_atTop.eventually large] with j hj
    unfold harmonicFullEvent h
    rw [central_threshold_power (K := K (g j)) (e := e) hj]
  refine ⟨power,harmonic_eligible_density _ _ _ _ ?_⟩
  intro g hg hp
  refine liminf_ratio_mono (fun j => t (g j))
    (fun j => (s (g j)).filter fun i => Z (g j) i ≠ 0) (fun j => s (g j))
    ?_ (fun _ => filter_subset _ _) (power.1 g hg hp)
  filter_upwards [hg.tendsto_atTop.eventually large] with j hj
  intro i hi
  obtain ⟨mem,gt⟩ := mem_filter.mp hi
  have pos : 0 < Real.log (K (g j)) := lt_of_lt_of_le zero_lt_one hj
  exact mem_filter.mpr ⟨mem,norm_pos_iff.mp ((Real.rpow_pos_of_pos pos _).trans gt)⟩

theorem harmonic_classical_power_density (N : ℕ) (D : ℤ) (forms : ℕ → Finset ι)
    (J : ℕ → ι → ℂ → ℂ) (ε : ℕ → ι → ℕ → ℤˣ) :
    let cut := fun n : ℕ => 2*((n:ℝ)+2)
    let Z := fun n j => J n j ((n:ℂ)+2)
    let dst := fun (δ : ↥N.primeFactors → ℤˣ) k =>
      (forms k).filter (fun i => ∀ p : ↥N.primeFactors, ε k i p.val = δ p)
    let P := fun n : ℕ => 0 < (-1:ℤ)^(n+2)*D
    (∀ h : ℕ → ℝ, Tendsto h atTop atTop →
      ∀ g : ℕ → ℕ, StrictMono g → (∀ j, P (g j)) →
      (1/4 ≤ liminf (fun j => ((harmonicFullEvent cut h forms Z (g j)).card : ℝ) /
        (forms (g j)).card) atTop) ∧
      ∀ δ, 1/4 ≤ liminf (fun j => ((harmonicFullEvent cut h (dst δ) Z (g j)).card : ℝ) /
        (dst δ (g j)).card) atTop) →
    ∀ e : ℝ, 0 < e → harmonicLogDensity P (1/4) forms Z cut e ∧
      ∀ δ, harmonicLogDensity P (1/4) (dst δ) Z cut e := by
  intro cut Z dst P input e he
  have hk : Tendsto cut atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    dsimp [cut]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  exact ⟨harmonic_power_density P _ forms Z cut hk
      (fun h hh g hg hp => (input h hh g hg hp).1) e he,
    fun δ => harmonic_power_density P _ (dst δ) Z cut hk
      (fun h hh g hg hp => (input h hh g hg hp).2 δ) e he⟩

end QuadraticTwists.Hilbert.Hecke
