import HilbertHarmonicTypicalCutoff
import HilbertMollifierAmplifiedTypical
import HilbertMollifierPrimeTypical
import HilbertWWCalibratedEstimate

/-! §28, lines 6595–6710, and §29, lines 6978–6986.
The same incomplete Euler coefficients and WW constants give both
typicality bounds at each fixed local test. No conditions are needed
on the Satake parameters at excluded places. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter Topology QuadraticTwists.Moments
open scoped Classical
variable {F ι : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "I" => Ideal (𝓞 F)
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000




def harmonicTraceCoeff (E : Finset P) (a : P → ℂˣ) (m : I) : ℝ :=
  (wwEulerCoeff E (fun v => (a v : ℂ)) m).re

theorem harmonic_trace_index (E : Finset P) (a : P → ℂˣ)
    (ha : ∀ v ∉ E, ‖(a v : ℂ)‖ = 1) {X : ℝ} (u : Places (mixedPrimeSet E) X → ℕ) :
    harmonicTraceCoeff E a (idealIndex u) =
      Primes.basis u (fun q => harmonicTraceCoeff E a q.val) := by
  let b : P → ℂˣ := fun v => if v ∈ E then 1 else a v
  have hb (v : P) : ‖(b v : ℂ)‖ = 1 := by
    by_cases hv : v ∈ E
    · simp [b,hv]
    · simpa only [b,if_neg hv] using ha v hv
  have eq : wwEulerCoeff E (fun v => (a v : ℂ)) = wwEulerCoeff E (fun v => (b v : ℂ)) := by
    funext m
    unfold wwEulerCoeff
    split
    · rfl
    refine finprod_congr fun v => ?_
    by_cases hv : v ∈ E <;> simp [wwEulerFactor,b,hv]
  unfold harmonicTraceCoeff
  rw [eq]
  exact congrArg Complex.re (ww_euler_index E (fun v => (mixed_prime_mem E v).symm) b hb u)

def harmonicTraceData (E : Finset P) (κ : ℝ) (K : ℕ → ℝ) (Ω : ℕ → Finset ι)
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
    ∃ a : ℕ → ι → P → ℂˣ,
    (∀ᶠ k in atTop, ∀ i ∈ s k, ∀ v ∉ E, ‖(a k i v : ℂ)‖ = 1) ∧
    let f := fun k i => harmonicTraceCoeff E (a k i)
    (∃ B₀ D : ℝ, ∀ᶠ k in atTop, WW (mixedPrimeSet E) (K k) B₀ D (s k) (major k) (f k)) ∧
    (∀ n, ∃ D : ℝ, ∀ᶠ k in atTop,
      WW (mixedPrimeSet E) (K k) (∏ v ∈ E, m n v) D (s k) (w n k) (f k)) ∧
    (∀ n, ∃ W : ℝ, 0 ≤ W ∧ ∀ᶠ k in atTop,
      firstWtHyp (mixedPrimeSet E) (K k) W (plus n) (s k) (w n k) (fun _ => 1) (L k) (f k)) ∧
    (∀ θ : ℝ, 0 < θ → θ < 1/3 → ∀ n, ∃ (D J e : ℝ) (C : ℕ → ℝ) (err : ℕ → I → ℝ),
      0 ≤ D ∧ 0 < e ∧ θ + e < 1/3 ∧ ∀ᶠ k in atTop, |C k| ≤ J ∧
      sharpTTHyp (mixedPrimeSet E) (K k^θ) (K k) (excludedResidue (removedPrimeIdeals E) κ)
        (plus n) (C k) (s k) (w n k) (L k) (f k) (err k) ∧
      quarterBlocks (mixedPrimeSet E) (K k) D (e/2) (err k))

theorem harmonic_trace_typical (E : Finset P) {κ M : ℝ}
    (hp : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - Real.log Y| ≤ M)
    {K : ℕ → ℝ} (hK : Tendsto K atTop atTop) {Ω : ℕ → Finset ι}
    {d : ℕ → ι → ℝ} {b : P → ℝ} {Z : ℕ → ι → ℂ}
    (data : harmonicTraceData E κ K Ω d b Z) :
    harmonicTypicalData E κ K Ω d b Z := by
  obtain ⟨s,J,U,A,δ,m,z,ε,σ,L,hd0,sub,sel,he,ht,tests,hm,sign,hz,law,
    a,ha,major,ww,first,second⟩ := data
  let f := fun k i => harmonicTraceCoeff E (a k i)
  let w := fun n k i => d k i * ∏ v ∈ E, A n k i v
  have hw (n k) (i) (hi : i ∈ s k) : 0 ≤ w n k i :=
    mul_nonneg (hd0 k i hi) (prod_nonneg fun v hv => (tests n k i hi v hv).1.1)
  have index (θ : ℝ) : ∀ᶠ k in atTop, ∀ i ∈ s k, ∀ u : Places (mixedPrimeSet E) (K k^θ) → ℕ,
      f k i (idealIndex u) = Primes.basis u (fun q => f k i q.val) := by
    filter_upwards [ha] with k hk
    exact fun i hi => harmonic_trace_index E (a k i) (hk i hi)
  refine ⟨s,J,U,A,δ,m,z,ε,σ,L,hd0,sub,sel,he,ht,tests,hm,sign,hz,law,
    f,?_,major,ww,first,?_,?_⟩
  · exact .of_forall fun k i _ => by simp only [f,harmonicTraceCoeff,wwEulerCoeff_one,Complex.one_re]
  · intro θ hθ hθ' n
    obtain ⟨D,N,e,C,err,hD,he',hl,tt⟩ := second θ hθ hθ' n
    refine ⟨D,N,e,C,err,hD,he',hl,?_⟩
    filter_upwards [tt,index θ] with k hk hi
    exact ⟨hk.1,hi,hk.2⟩
  intro θ hθ hθ' n
  have hS : (mixedPrimeSet E).Finite := by
    rw [← removed_prime_set E]
    exact Finset.finite_toSet _
  obtain ⟨D,tr⟩ := ww n
  have hs := adjoint_base_primes E
  exact ⟨⟨_,prime_typical_second hS hs hp hθ hθ' hK s (w n) f tr (index θ)⟩,
    amplified_typical_second hS hs hp hθ hθ' hK s (w n) f (hw n) tr (index θ)⟩

theorem harmonic_trace_ordinary_quarter (E : Finset P) (c H J C q A₀ M B₀ G : ℝ) (d₀ : ℕ)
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
    (tests : ∀ᶠ R in atTop, harmonicTraceData (adjointCutoff E R) κ K Ω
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
  refine harmonic_typical_ordinary_quarter E c H J C q A₀ M B₀ G d₀ hA hm hB hG hc hC hq
    primes hκ hd hd' ha count hp K h hK hh k Ω ρ b D μ pos spherical Z W tw htw packet central rows ?_
  filter_upwards [tests] with R data
  exact harmonic_trace_typical (adjointCutoff E R) hp hK data

end QuadraticTwists.Hilbert.Hecke
