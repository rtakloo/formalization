import QuadraticTwists.MovingCounting

/-! # The three conclusions of Theorem 18.1 for varying admissible twists -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve Transfer TraceError Finset Filter Topology Gaussian MeasureTheory

/-- The local mass m uses the law corresponding to the weights μ.
The two logarithmic events exclude zeros separately. -/
def GaussianBounds (J : ℕ → Instance) (δ l u : ℝ) (h : ℕ → ℝ)
    (g : ∀ k, Fin (J k).F.d → ℝ) (μ : Laws (fun k => (J k).F.d)) (m : ℝ) : Prop :=
  fraction δ * (Φ u - Φ l) * m ≤
    liminf (fun k => ∑ i ∈ logWindow J (Set.Ioo l u) k, (μ k).w i * g k i) atTop ∧
  limsup (fun k => ∑ i ∈ upperTail J l k, (μ k).w i * g k i) atTop ≤ m * (1 - Φ l) ∧
  fraction δ * m ≤
    liminf (fun k => ∑ i ∈ thresholdSet (J k) (sizeCut J h k), (μ k).w i * g k i) atTop

/-- No convergence of log q / log K is required. The test and its finite
prime set are fixed throughout the admissible sequence. -/
theorem theorem_18_1 (J : ℕ → Instance) (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) {δ M : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1/2) (hm : 0 < M)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (D : Ramanujan) (hn : CentralNonnegative J) (L : MethodOfMoments)
    (hω : ∀ k i, 0 < weight (J k).F i)
    {V : ∀ k, Fin (J k).F.d → ℝ} {A : ℤ → ℝ}
    (heich : EichlerSelberg (fun k => (J k).F) A)
    (hsym : SymmetricSquare (fun k => (J k).F) V)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (G : Cube P → ℝ) (hc : Continuous G) (hG : ∀ z, 0 ≤ G z)
    {l u : ℝ} (hlu : l < u) (h : ℕ → ℝ) (hh : Tendsto h atTop atTop) :
    let g := fun k i => G (coords P hp D (J k).F i)
    let ν := Measure.pi fun _ : ↥P => satoTate
    GaussianBounds J δ l u h g (law J hω) (∫ z, G z ∂ν) ∧
    GaussianBounds J δ l u h g (fun k => uniform (J k).F) (∫ z, G z * cubeDensity P z ∂ν) := by
  intro g ν
  have hi := interval_laws J E H F hd hd' hm hw hq hs D hn L (Set.Ioo l u)
    Set.ordConnected_Ioo isOpen_Ioo hω heich hsym P hp
  have ht := upper_tail_from_formulas J E H.first H.hecke hd hd' hm hw hq hs D hn L l
    hω heich hsym P hp G hc hG
  have hz := sharper_size J P hp E H F D hω heich hsym hd hd' hm hw hs hq h hh
  refine ⟨⟨?_,ht.1,?_⟩,⟨?_,ht.2,?_⟩⟩
  · simpa only [normal_open hlu.le,mul_one] using size_liminf (μ := law J hω) hi.1 G hc hG
  · simpa only [fraction,mul_one] using size_liminf (μ := law J hω) hz.1 G hc hG
  · simpa only [normal_open hlu.le] using
      size_liminf (μ := fun k => uniform (J k).F) hi.2 G hc hG
  · exact size_liminf (μ := fun k => uniform (J k).F) hz.2 G hc hG

end QuadraticTwists.Arithmetic.Joint.LogTilt
