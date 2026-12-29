import HilbertHarmonicApproximation
import HilbertMollifierFullEvent
import HilbertAdjointAnalyticQuarter

/-! §§28–29, lines 6687–6710 and 6975–6987. The incomplete central
value can depend on the cutoff. Both the full value and its threshold
are fixed before the cutoff is chosen. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter Topology QuadraticTwists.Moments
open scoped Classical
variable {F ι : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

def harmonicCutoffData (E : Finset P) (K h : ℕ → ℝ) (Ω : ℕ → Finset ι)
    (d : ℕ → ι → ℝ) (b : P → ℝ) (Z : ℕ → ι → ℂ) : Prop :=
  ∃ (s : ℕ → Finset ι) (J U : ℕ → ι → P → ℝ) (A : ℕ → ℕ → ι → P → ℝ)
    (δ : ℕ → ℝ) (m z : ℕ → P → ℝ) (ε : ℝ) (σ : P → ℝ) (L : ℕ → ι → ℝ),
    (∀ k, ∀ i ∈ s k, 0 ≤ d k i) ∧ (∀ k, Ω k ⊆ s k) ∧
    (∀ k, ∀ i ∈ s k, (∏ v ∈ E, J k i v) = if i ∈ Ω k then 1 else 0) ∧
    (∀ n, 0 ≤ δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
    (∀ n k, ∀ i ∈ s k, ∀ v ∈ E,
      (0 ≤ A n k i v ∧ A n k i v ≤ 1) ∧ |J k i v| ≤ 1 ∧
      (U k i v = 0 ∨ U k i v = 1) ∧
      (U k i v = 0 → A n k i v = 0 ∧ J k i v = 0) ∧ |A n k i v - J k i v| ≤ δ n) ∧
    (∀ v ∈ E, Tendsto (fun n => m n v) atTop (𝓝 (b v))) ∧
    ε * (∏ v ∈ E, σ v) = 1 ∧
    (∀ v ∈ E, Tendsto (fun n => z n v) atTop (𝓝 (σ v * b v))) ∧
    (∀ᶠ k in atTop, ∀ i ∈ Ω k, d k i ≠ 0 → omittedEulerLaw E (L k i) (Z k i)) ∧
    let w := fun n k i => d k i * ∏ v ∈ E, A n k i v
    let major := fun k i => d k i * ∏ v ∈ E, U k i v
    let plus := fun n => (∏ v ∈ E, m n v) + ε * (∏ v ∈ E, z n v)
    (∃ B₀ D : ℝ, ∀ᶠ k in atTop, ∃ a : ι → Ideal (𝓞 F) → ℝ,
      (∀ i ∈ s k, a i 1 = 1) ∧ WW (mixedPrimeSet E) (K k) B₀ D (s k) (major k) a) ∧
    (∀ n, ∃ D : ℝ, ∀ᶠ k in atTop, ∃ a : ι → Ideal (𝓞 F) → ℝ,
      (∀ i ∈ s k, a i 1 = 1) ∧ WW (mixedPrimeSet E) (K k) (∏ v ∈ E, m n v) D (s k) (w n k) a) ∧
    (∀ θ : ℝ, 0 < θ → θ < 1/3 → ∀ n, ∃ x : ℕ → ι → ℝ,
      Tendsto (fun k => ∑ i ∈ s k, w n k i * x k i) atTop (𝓝 (plus n)) ∧
      Tendsto (fun k => ∑ i ∈ s k, w n k i * x k i ^ 2) atTop (𝓝 (2*plus n*(1+θ)/θ)) ∧
      Tendsto (fun k => ∑ i ∈ s k, w n k i *
        (if centralThreshold (K k) (h k/2) < |L k i| then 0 else |x k i|)) atTop (𝓝 0))

def harmonicFullEvent (K h : ℕ → ℝ) (Ω : ℕ → Finset ι) (Z : ℕ → ι → ℂ) (k : ℕ) :=
  (Ω k).filter fun i => centralThreshold (K k) (h k) < ‖Z k i‖

theorem harmonic_full_cutoff (E : Finset P) (K h : ℕ → ℝ) (Ω : ℕ → Finset ι)
    (d : ℕ → ι → ℝ) (b : P → ℝ) (Z : ℕ → ι → ℂ)
    (hk : Tendsto K atTop atTop) (hh : Tendsto h atTop atTop)
    (data : harmonicCutoffData E K h Ω d b Z) :
    Tendsto (fun k => ∑ i ∈ Ω k, d k i) atTop (𝓝 (∏ v ∈ E, b v)) ∧
    Lower (fun k => ∑ i ∈ harmonicFullEvent K h Ω Z k, d k i) ((∏ v ∈ E, b v)/4) := by
  obtain ⟨s,J,U,A,δ,m,z,ε,σ,L,hd,sub,sel,he,ht,tests,hm,sign,hz,law,major,ww,fixed⟩ := data
  let hit := fun k i => centralThreshold (K k) (h k/2) < |L k i|
  obtain ⟨mass,event⟩ := harmonic_approximation
    (fun p hp => (adjoint_base_primes E p hp).2.ne_top) hk E d hd Ω sub J U A sel
    δ he ht tests b m hm hit major ww
  have lower := event ε σ z sign hz fixed
  refine ⟨mass,?_⟩
  have tr := full_event_transfer E hk hh Ω d L Z (fun k i hi => hd k i (sub k hi)) law
    (r:=(∏ v ∈ E, b v)/4)
  simp only [harmonicFullEvent,hit,mul_ite,mul_one,mul_zero,← sum_filter] at tr lower ⊢
  exact tr lower

theorem harmonic_twist_cards (Ω ρ : Finset ι) (tw : ι → ι)
    (ht : Function.Involutive tw) (hm : ∀ i, i ∈ ρ ↔ tw i ∈ Ω)
    (Z W : ι → ℂ) (hv : ∀ i ∈ ρ, Z (tw i) = W i) (t : ℝ) :
    ρ.card = Ω.card ∧ (ρ.filter fun i => t < ‖W i‖).card =
      (Ω.filter fun i => t < ‖Z i‖).card := by
  refine ⟨card_bijective tw ht.bijective hm,card_bijective tw ht.bijective ?_⟩
  intro i
  rw [mem_filter,mem_filter,← hm]
  exact and_congr_right fun hi => by rw [hv i hi]

/-- The local spherical mass at an added place is one. The event is
defined from the full central values Z on Ω and W on the original
family ρ. The involution and its compatibility with these values are
relative inputs about quadratic twisting. -/
theorem harmonic_ordinary_quarter (E : Finset P) (c H J C B q A₀ M B₀ G : ℝ) (d₀ : ℕ)
    (hA : 0 ≤ A₀) (hm : 0 ≤ M) (hB : 0 ≤ B₀) (hG : 0 < G)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hq : 0 < q)
    (primes : ∀ᶠ K : ℝ in atTop, q * K^(1/8:ℝ) ≤ (adjointSievePrimes E K).card * Real.log K)
    (count : ∀ Y : ℝ, 1 ≤ Y → ((awayIdeals (F:=F) ∅ Y).card:ℝ) ≤ B * Y)
    (K h : ℕ → ℝ) (hK : Tendsto K atTop atTop) (hh : Tendsto h atTop atTop)
    (k : ℕ → InfinitePlace F → ℕ) (Ω ρ : ℕ → Finset ι)
    (b : ℕ → ι → Finset P → ℝ) (D : ℕ → ℝ)
    (μ : P → ℝ) (pos : ∀ v ∈ E, 0 < μ v) (spherical : ∀ v ∉ E, μ v = 1)
    (Z W : ℕ → ι → ℂ) (tw : ℕ → ι → ι)
    (htw : ∀ n, Function.Involutive (tw n))
    (packet : ∀ n i, i ∈ ρ n ↔ tw n i ∈ Ω n)
    (central : ∀ n, ∀ i ∈ ρ n, Z n (tw n i) = W n i)
    (rows : ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      adjointAnalyticRow E c C H J A₀ M B₀ G R (K n) d₀ (k n) (Ω n) (b n) (D n))
    (tests : ∀ᶠ R in atTop, harmonicCutoffData (adjointCutoff E R) K h Ω
      (fun n i => adjointMass (b n i) (D n) (adjointCutoff E R)) μ Z) :
    let m := fun R n i => adjointMass (b n i) (D n) (adjointCutoff E R)
    let r := fun n => c / (∏ v, ((k n v:ℝ)-1))
    let bΩ := ∏ v ∈ E, μ v
    let T := harmonicFullEvent K h Ω Z
    let U := harmonicFullEvent K h ρ W
    0 < bΩ ∧
    (∀ᶠ R in atTop, Tendsto (fun n => ∑ i ∈ Ω n, m R n i) atTop (𝓝 bΩ) ∧
      Lower (fun n => ∑ i ∈ T n, m R n i) (bΩ/4)) ∧
    Tendsto (fun n => r n * (Ω n).card) atTop (𝓝 bΩ) ∧
    Lower (fun n => r n * (T n).card) (bΩ/4) ∧
    1/4 ≤ liminf (fun n => ((T n).card : ℝ) / (Ω n).card) atTop ∧
    Tendsto (fun n => r n * (ρ n).card) atTop (𝓝 bΩ) ∧
    Lower (fun n => r n * (U n).card) (bΩ/4) ∧
    1/4 ≤ liminf (fun n => ((U n).card : ℝ) / (ρ n).card) atTop := by
  intro m r bΩ T U
  have hb : 0 < bΩ := prod_pos pos
  have harm : ∀ᶠ R in atTop, Tendsto (fun n => ∑ i ∈ Ω n, m R n i) atTop (𝓝 bΩ) ∧
      Lower (fun n => ∑ i ∈ T n, m R n i) (bΩ/4) := by
    filter_upwards [tests] with R data
    have mass : bΩ = ∏ v ∈ adjointCutoff E R, μ v :=
      prod_subset (show E ⊆ adjointCutoff E R from subset_union_left)
        (fun v _ hv => spherical v hv)
    rw [mass]
    exact harmonic_full_cutoff _ K h Ω (m R) μ Z hK hh data
  have sub : ∀ n, T n ⊆ Ω n := fun n => filter_subset _ _
  obtain ⟨total,event,quarter⟩ := adjoint_analytic_quarter E c H J C B q A₀ M B₀ G d₀
    hA hm hB hG hc hC hq primes count K hK k Ω T sub b D hb rows
    (harm.mono fun _ e => e.1) (harm.mono fun _ e => e.2)
  refine ⟨hb,harm,total,event,quarter,?_⟩
  have cards (n : ℕ) : (ρ n).card = (Ω n).card ∧ (U n).card = (T n).card :=
    harmonic_twist_cards (Ω n) (ρ n) (tw n) (htw n) (packet n) (Z n) (W n) (central n)
      (centralThreshold (K n) (h n))
  simp_rw [fun n => (cards n).1,fun n => (cards n).2]
  exact ⟨total,event,quarter⟩

end QuadraticTwists.Hilbert.Hecke
