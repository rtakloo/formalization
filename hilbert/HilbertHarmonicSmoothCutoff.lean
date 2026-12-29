import HilbertHarmonicSharpCutoff
import HilbertHarmonicSmallValue

/-! §28, lines 6579–6604 and 6655–6710. The same fixed test supplies
the WW mass and the two sharp moments. The smoothing bounds are stated
before normalization of the observable. No input depends on h. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter Topology QuadraticTwists.Moments
open scoped Classical
variable {F ι : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "I" => Ideal (𝓞 F)
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000


def harmonicSmoothingBounds (S : Set I) (K : ℕ → ℝ) (θ : ℝ)
    (s : ℕ → Finset ι) (w L : ℕ → ι → ℝ) (f : ℕ → ι → I → ℝ) : Prop :=
  let R := fun k => Real.log (Real.log (K k))
  let J := fun k => ⌈(R k)^2⌉₊
  let H := fun k => idealHarmonic S (K k^θ)
  let M := fun k i => idealMollifier
    (Squarefree.cut (normP (S:=S) (X:=K k^θ)) (K k^θ)) (f k i)
  let p := fun k i => sharpPrimeSum S (K k) θ (f k i)
  ∃ D : ℝ, 0 ≤ D ∧ ∀ r : ℝ, 0 < r → r < 1/2 →
    ∃ (g : ℝ → ℝ) (e : ℕ → ℝ) (C₁ C₂ : ℝ),
    let m := fun k i => sharpSmoothValue S (K k) θ g (f k i)
    Tendsto e atTop (𝓝 0) ∧
    (∀ᶠ k in atTop, (H k)⁻¹^2 * (∑ i ∈ s k, w k i * (M k i - m k i)^2 * (L k i)^2)
      ≤ D*r + e k) ∧
    (∀ᶠ k in atTop, ∑ i ∈ s k, w k i * (p k i)^2 ≤ C₁ * R k) ∧
    (∀ᶠ k in atTop, ∑ i ∈ s k, w k i *
      (m k i * QuadraticTwists.Typical.amp (J k) (p k i))^2 ≤
        C₂ * (Real.log (K k))^3 * (R k)^8)

theorem harmonic_smooth_difference (T : Finset I) (K θ : ℝ) (s : Finset ι)
    (w L m : ι → ℝ) (f : ι → I → ℝ) :
    let H := idealHarmonic (T : Set I) (K^θ)
    let M := fun i => idealMollifier
      (Squarefree.cut (normP (S:=(T : Set I)) (X:=K^θ)) (K^θ)) (f i)
    ∑ i ∈ s, w i * (sharpObservable T K θ f L i - m i * L i / H)^2 =
      H⁻¹^2 * ∑ i ∈ s, w i * (M i - m i)^2 * (L i)^2 := by
  intro H M
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [sharpObservable,sharpValue,M,H,div_eq_mul_inv]
  ring

def harmonicSmoothData (E : Finset P) (κ : ℝ) (K : ℕ → ℝ) (Ω : ℕ → Finset ι)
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
    ∃ f : ℕ → ι → I → ℝ,
    (∀ᶠ k in atTop, ∀ i ∈ s k, f k i 1 = 1) ∧
    (∃ B₀ D : ℝ, ∀ᶠ k in atTop, WW (mixedPrimeSet E) (K k) B₀ D (s k) (major k) (f k)) ∧
    (∀ n, ∃ D : ℝ, ∀ᶠ k in atTop,
      WW (mixedPrimeSet E) (K k) (∏ v ∈ E, m n v) D (s k) (w n k) (f k)) ∧
    (∀ n, ∃ W : ℝ, 0 ≤ W ∧ ∀ᶠ k in atTop,
      firstWtHyp (mixedPrimeSet E) (K k) W (plus n) (s k) (w n k) (fun _ => 1) (L k) (f k)) ∧
    (∀ θ : ℝ, 0 < θ → θ < 1/3 → ∀ n, ∃ (D J e : ℝ) (C : ℕ → ℝ) (err : ℕ → I → ℝ),
      0 ≤ D ∧ 0 < e ∧ θ + e < 1/3 ∧ ∀ᶠ k in atTop, |C k| ≤ J ∧
      (∀ i ∈ s k, ∀ u : Places (mixedPrimeSet E) (K k^θ) → ℕ,
        f k i (idealIndex u) = Primes.basis u (fun q => f k i q.val)) ∧
      sharpTTHyp (mixedPrimeSet E) (K k^θ) (K k) (excludedResidue (removedPrimeIdeals E) κ)
        (plus n) (C k) (s k) (w n k) (L k) (f k) (err k) ∧
      quarterBlocks (mixedPrimeSet E) (K k) D (e/2) (err k)) ∧
    (∀ θ : ℝ, 0 < θ → θ < 1/3 → ∀ n,
      harmonicSmoothingBounds (mixedPrimeSet E) K θ s (w n) L f)

theorem harmonic_smooth_cutoff (E : Finset P)
    {κ A₀ δ₀ M : ℝ} (hκ : 0 < κ) (hd : 0 < δ₀) (hd' : δ₀ ≤ 1) (ha : 0 ≤ A₀)
    (count : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ A₀ * Y ^ (1 - δ₀))
    (hp : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - Real.log Y| ≤ M)
    (K h : ℕ → ℝ) (hK : Tendsto K atTop atTop) (hh : Tendsto h atTop atTop) (Ω : ℕ → Finset ι)
    (d : ℕ → ι → ℝ) (b : P → ℝ) (Z : ℕ → ι → ℂ)
    (data : harmonicSmoothData E κ K Ω d b Z) :
    harmonicSharpData E κ K h Ω d b Z := by
  obtain ⟨s,J,U,A,δ,m,z,ε,σ,L,hd0,sub,sel,he,ht,tests,hm,sign,hz,law,
    f,unit,major,ww,first,second,smooth⟩ := data
  refine ⟨s,J,U,A,δ,m,z,ε,σ,L,hd0,sub,sel,he,ht,tests,hm,sign,hz,law,
    f,unit,major,ww,first,second,?_⟩
  intro θ hθ hθ' n
  let T := removedPrimeIdeals E
  have setEq : (T : Set I) = mixedPrimeSet E := removed_prime_set E
  have primes : ∀ p ∈ T, p ≠ ⊥ ∧ p.IsPrime := by
    change ∀ p ∈ (T : Set I), p ≠ ⊥ ∧ p.IsPrime
    rw [setEq]
    exact adjoint_base_primes E
  let w := fun k i => d k i * ∏ v ∈ E, A n k i v
  have hw (k) (i) (hi : i ∈ s k) : 0 ≤ w k i :=
    mul_nonneg (hd0 k i hi) (prod_nonneg fun v hv => (tests n k i hi v hv).1.1)
  have mass : Tendsto (fun k => ∑ i ∈ s k, w k i) atTop (𝓝 (∏ v ∈ E, m n v)) := by
    refine harmonic_ww_mass (fun p hp => (adjoint_base_primes E p hp).2.ne_top) hK ?_
    obtain ⟨D,t⟩ := ww n
    refine ⟨D,?_⟩
    filter_upwards [unit,t] with k hu hww
    exact ⟨f k,hu,hww⟩
  obtain ⟨W,hW,wt⟩ := first n
  obtain ⟨D,N,e,C,err,hD,he',hl,tt⟩ := second θ hθ hθ' n
  have sm := smooth θ hθ hθ' n
  rw [← setEq] at wt tt sm
  obtain ⟨h1,h2⟩ := sharp_observable_limits T primes hκ.le (sharp_residue_pos E hκ)
    hd hd' ha count hp he' hθ hl hD K C hK s w L f err hW wt tt
  obtain ⟨D₀,hD₀,est⟩ := sm
  refine sharp_incomplete_small T primes (sharp_residue_pos E hκ) hθ hd hd' ha hD₀
    count hp hK hh s w L f hw mass h1 h2 ?_
  intro r hr hr'
  obtain ⟨g,u,C₁,C₂,hu,diff,prime,amplified⟩ := est r hr hr'
  refine ⟨g,u,C₁,C₂,hu,?_,prime,amplified⟩
  filter_upwards [diff] with k hk
  rw [harmonic_smooth_difference]
  exact hk

theorem harmonic_smooth_ordinary_quarter (E : Finset P) (c H J C q A₀ M B₀ G : ℝ) (d₀ : ℕ)
    (hA : 0 ≤ A₀) (hm : 0 ≤ M) (hB : 0 ≤ B₀) (hG : 0 < G)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hq : 0 < q)
    (primes : ∀ᶠ K : ℝ in atTop, q * K^(1/8:ℝ) ≤ (adjointSievePrimes E K).card * Real.log K)
    {κ A δ N : ℝ} (hκ : 0 < κ) (hd : 0 < δ) (hd' : δ ≤ 1) (ha : 0 ≤ A)
    (count : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ A * Y ^ (1 - δ))
    (hp : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - Real.log Y| ≤ N)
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
    (tests : ∀ᶠ R in atTop, harmonicSmoothData (adjointCutoff E R) κ K Ω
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
  refine harmonic_sharp_ordinary_quarter E c H J C q A₀ M B₀ G d₀ hA hm hB hG hc hC hq
    primes hκ hd hd' ha count hp K h hK hh k Ω ρ b D μ pos spherical Z W tw htw packet central rows ?_
  filter_upwards [tests] with R data
  exact harmonic_smooth_cutoff (adjointCutoff E R) hκ hd hd' ha count hp K h hK hh Ω
    (fun n i => adjointMass (b n i) (D n) (adjointCutoff E R)) μ Z data

end QuadraticTwists.Hilbert.Hecke
