import HilbertHarmonicTraceQuarter
import HilbertHarmonicWeightedCutoff

/-! §30, lines 7004–7007 and 7014–7019 (with §28, lines 6573–6710).
All trace estimates used for a fixed test are linear before the moment
inequality. For one nonnegative weight on the ambient family, the WW
row, the first weighted moment and the sharp second moment with its
quarter blocks give the fixed-test limits of the sharp observable and
the small-value estimate, with no reference to a limiting indicator.
With the weighted approximation this gives both parts of (harm) with a
bounded nonnegative weight directly from the trace rows. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter Topology QuadraticTwists.Moments
open scoped Classical
variable {F ι : Type} [Field F] [NumberField F]
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

theorem harmonic_fixed_test_limits (E : Finset (FinitePlace F))
    {κ A₀ δ₀ M : ℝ} (hκ : 0 < κ) (hd : 0 < δ₀) (hd' : δ₀ ≤ 1) (ha : 0 ≤ A₀)
    (count : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ A₀ * Y ^ (1 - δ₀))
    (hp : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - Real.log Y| ≤ M)
    (K h : ℕ → ℝ) (hK : Tendsto K atTop atTop) (hh : Tendsto h atTop atTop)
    (s : ℕ → Finset ι) (w L : ℕ → ι → ℝ) (hw : ∀ k, ∀ i ∈ s k, 0 ≤ w k i)
    (a : ℕ → ι → FinitePlace F → ℂˣ)
    (unit : ∀ᶠ k in atTop, ∀ i ∈ s k, ∀ v ∉ E, ‖(a k i v : ℂ)‖ = 1)
    (m₀ plus : ℝ)
    (ww : ∃ D : ℝ, ∀ᶠ k in atTop, WW (mixedPrimeSet E) (K k) m₀ D (s k) (w k)
      (fun i => harmonicTraceCoeff E (a k i)))
    (first : ∃ W : ℝ, 0 ≤ W ∧ ∀ᶠ k in atTop,
      firstWtHyp (mixedPrimeSet E) (K k) W plus (s k) (w k) (fun _ => 1) (L k)
        (fun i => harmonicTraceCoeff E (a k i)))
    (second : ∀ θ : ℝ, 0 < θ → θ < 1/3 →
      ∃ (D J e : ℝ) (C : ℕ → ℝ) (err : ℕ → Ideal (𝓞 F) → ℝ),
      0 ≤ D ∧ 0 < e ∧ θ + e < 1/3 ∧ ∀ᶠ k in atTop, |C k| ≤ J ∧
      sharpTTHyp (mixedPrimeSet E) (K k^θ) (K k) (excludedResidue (removedPrimeIdeals E) κ)
        plus (C k) (s k) (w k) (L k) (fun i => harmonicTraceCoeff E (a k i)) (err k) ∧
      quarterBlocks (mixedPrimeSet E) (K k) D (e/2) (err k)) :
    ∀ θ : ℝ, 0 < θ → θ < 1/3 → ∃ x : ℕ → ι → ℝ,
      Tendsto (fun k => ∑ i ∈ s k, w k i * x k i) atTop (𝓝 plus) ∧
      Tendsto (fun k => ∑ i ∈ s k, w k i * x k i ^ 2) atTop (𝓝 (2*plus*(1+θ)/θ)) ∧
      Tendsto (fun k => ∑ i ∈ s k, w k i *
        (if centralThreshold (K k) (h k/2) < |L k i| then 0 else |x k i|)) atTop (𝓝 0) := by
  intro θ hθ hθ'
  let f : ℕ → ι → Ideal (𝓞 F) → ℝ := fun k i => harmonicTraceCoeff E (a k i)
  let T := removedPrimeIdeals E
  have setEq : (T : Set (Ideal (𝓞 F))) = mixedPrimeSet E := removed_prime_set E
  have primes : ∀ p ∈ T, p ≠ ⊥ ∧ p.IsPrime := by
    change ∀ p ∈ (T : Set (Ideal (𝓞 F))), p ≠ ⊥ ∧ p.IsPrime
    rw [setEq]
    exact adjoint_base_primes E
  have index : ∀ᶠ k in atTop, ∀ i ∈ s k, ∀ u : Places (mixedPrimeSet E) (K k^θ) → ℕ,
      f k i (idealIndex u) = Primes.basis u (fun q => f k i q.val) := by
    filter_upwards [unit] with k hk
    exact fun i hi => harmonic_trace_index E (a k i) (hk i hi)
  have one : ∀ᶠ k in atTop, ∀ i ∈ s k, f k i 1 = 1 :=
    .of_forall fun k i _ => by simp only [f,harmonicTraceCoeff,wwEulerCoeff_one,Complex.one_re]
  have hS : (mixedPrimeSet E).Finite := by
    rw [← removed_prime_set E]
    exact Finset.finite_toSet _
  obtain ⟨D₁,tr⟩ := ww
  have hs := adjoint_base_primes E
  have typ : harmonicTypicalBounds (mixedPrimeSet E) K θ s w f :=
    ⟨⟨_,prime_typical_second hS hs hp hθ hθ' hK s w f tr index⟩,
      amplified_typical_second hS hs hp hθ hθ' hK s w f hw tr index⟩
  have mass : Tendsto (fun k => ∑ i ∈ s k, w k i) atTop (𝓝 m₀) := by
    refine harmonic_ww_mass (fun p hp => (adjoint_base_primes E p hp).2.ne_top) hK ⟨D₁,?_⟩
    filter_upwards [one,tr] with k hu hww
    exact ⟨f k,hu,hww⟩
  obtain ⟨D,N,e,C,err,hD,he',hl,tt0⟩ := second θ hθ hθ'
  have tt : ∀ᶠ k in atTop, |C k| ≤ N ∧
      (∀ i ∈ s k, ∀ u : Places (mixedPrimeSet E) (K k^θ) → ℕ,
        f k i (idealIndex u) = Primes.basis u (fun q => f k i q.val)) ∧
      sharpTTHyp (mixedPrimeSet E) (K k^θ) (K k) (excludedResidue (removedPrimeIdeals E) κ)
        plus (C k) (s k) (w k) (L k) (f k) (err k) ∧
      quarterBlocks (mixedPrimeSet E) (K k) D (e/2) (err k) := by
    filter_upwards [tt0,index] with k hk hi
    exact ⟨hk.1,hi,hk.2⟩
  obtain ⟨W,hW,wt⟩ := first
  rw [← setEq] at tt typ wt
  obtain ⟨cost,u,hcost,hu,uniform⟩ := smooth_trace_uniform T primes
    (sharp_residue_pos E hκ) hd hd' ha count hp he' hθ hl hD K C hK s w L f err tt
  obtain ⟨⟨C₁,prime⟩,amp⟩ := typ
  obtain ⟨h1,h2⟩ := sharp_observable_limits T primes hκ.le (sharp_residue_pos E hκ)
    hd hd' ha count hp he' hθ hl hD K C hK s w L f err hW wt tt
  refine ⟨fun k => sharpObservable T (K k) θ (f k) (L k),h1,h2,?_⟩
  refine sharp_incomplete_small T primes (sharp_residue_pos E hκ) hθ hd hd' ha hcost
    count hp hK hh s w L f hw mass h1 h2 ?_
  intro r hr hr'
  obtain ⟨g,C₂,hone,hb,hzero,amplified⟩ := amp r hr hr'
  refine ⟨g,u,C₁,C₂,hu,?_,prime,amplified⟩
  filter_upwards [uniform] with k hk
  exact hk r hr.le (by linarith) g hone hb hzero

/-- Both parts of (harm) with a bounded nonnegative weight G on the
packet, from the trace rows of the fixed tests. -/
theorem harmonic_weighted_trace_cutoff (E : Finset (FinitePlace F))
    {κ A₀ δ₀ M : ℝ} (hκ : 0 < κ) (hd₀ : 0 < δ₀) (hd' : δ₀ ≤ 1) (ha : 0 ≤ A₀)
    (count : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ A₀ * Y ^ (1 - δ₀))
    (hp : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - Real.log Y| ≤ M)
    (K h : ℕ → ℝ) (hK : Tendsto K atTop atTop) (hh : Tendsto h atTop atTop)
    (Ω : ℕ → Finset ι) (d : ℕ → ι → ℝ) (b : FinitePlace F → ℝ) (Z : ℕ → ι → ℂ)
    (G : ℕ → ι → ℝ) (hG : ∀ k, ∀ i ∈ Ω k, 0 ≤ G k i)
    (s : ℕ → Finset ι) (J U : ℕ → ι → FinitePlace F → ℝ)
    (A : ℕ → ℕ → ι → FinitePlace F → ℝ) (δ : ℕ → ℝ) (m z : ℕ → FinitePlace F → ℝ)
    (ε : ℝ) (σ : FinitePlace F → ℝ) (L : ℕ → ι → ℝ)
    (hd : ∀ k, ∀ i ∈ s k, 0 ≤ d k i) (sub : ∀ k, Ω k ⊆ s k)
    (sel : ∀ k, ∀ i ∈ s k, (∏ v ∈ E, J k i v) = if i ∈ Ω k then G k i else 0)
    (he : ∀ n, 0 ≤ δ n) (ht : Tendsto δ atTop (𝓝 0))
    (tests : ∀ n k, ∀ i ∈ s k, ∀ v ∈ E,
      (0 ≤ A n k i v ∧ A n k i v ≤ 1) ∧ |J k i v| ≤ 1 ∧
      (U k i v = 0 ∨ U k i v = 1) ∧
      (U k i v = 0 → A n k i v = 0 ∧ J k i v = 0) ∧ |A n k i v - J k i v| ≤ δ n)
    (hm : ∀ v ∈ E, Tendsto (fun n => m n v) atTop (𝓝 (b v)))
    (sign : ε * (∏ v ∈ E, σ v) = 1)
    (hz : ∀ v ∈ E, Tendsto (fun n => z n v) atTop (𝓝 (σ v * b v)))
    (law : ∀ᶠ k in atTop, ∀ i ∈ Ω k, d k i ≠ 0 → omittedEulerLaw E (L k i) (Z k i))
    (a : ℕ → ι → FinitePlace F → ℂˣ)
    (unit : ∀ᶠ k in atTop, ∀ i ∈ s k, ∀ v ∉ E, ‖(a k i v : ℂ)‖ = 1)
    (major : ∃ B₀ D : ℝ, ∀ᶠ k in atTop, WW (mixedPrimeSet E) (K k) B₀ D (s k)
      (fun i => d k i * ∏ v ∈ E, U k i v) (fun i => harmonicTraceCoeff E (a k i)))
    (ww : ∀ n, ∃ D : ℝ, ∀ᶠ k in atTop, WW (mixedPrimeSet E) (K k) (∏ v ∈ E, m n v) D (s k)
      (fun i => d k i * ∏ v ∈ E, A n k i v) (fun i => harmonicTraceCoeff E (a k i)))
    (first : ∀ n, ∃ W : ℝ, 0 ≤ W ∧ ∀ᶠ k in atTop,
      firstWtHyp (mixedPrimeSet E) (K k) W ((∏ v ∈ E, m n v) + ε * (∏ v ∈ E, z n v)) (s k)
        (fun i => d k i * ∏ v ∈ E, A n k i v) (fun _ => 1) (L k)
        (fun i => harmonicTraceCoeff E (a k i)))
    (second : ∀ n, ∀ θ : ℝ, 0 < θ → θ < 1/3 →
      ∃ (D J e : ℝ) (C : ℕ → ℝ) (err : ℕ → Ideal (𝓞 F) → ℝ),
      0 ≤ D ∧ 0 < e ∧ θ + e < 1/3 ∧ ∀ᶠ k in atTop, |C k| ≤ J ∧
      sharpTTHyp (mixedPrimeSet E) (K k^θ) (K k) (excludedResidue (removedPrimeIdeals E) κ)
        ((∏ v ∈ E, m n v) + ε * (∏ v ∈ E, z n v)) (C k) (s k)
        (fun i => d k i * ∏ v ∈ E, A n k i v) (L k)
        (fun i => harmonicTraceCoeff E (a k i)) (err k) ∧
      quarterBlocks (mixedPrimeSet E) (K k) D (e/2) (err k)) :
    Tendsto (fun k => ∑ i ∈ Ω k, d k i * G k i) atTop (𝓝 (∏ v ∈ E, b v)) ∧
    Lower (fun k => ∑ i ∈ harmonicFullEvent K h Ω Z k, d k i * G k i)
      ((∏ v ∈ E, b v)/4) := by
  have one : ∀ᶠ k in atTop, ∀ i ∈ s k, harmonicTraceCoeff E (a k i) 1 = 1 :=
    .of_forall fun k i _ => by simp only [harmonicTraceCoeff,wwEulerCoeff_one,Complex.one_re]
  refine harmonic_weighted_full_cutoff E K h Ω d b Z hK hh G hG s J U A δ m z ε σ L hd sub sel
    he ht tests hm sign hz law ?_ ?_ ?_
  · obtain ⟨B₀,D,trace⟩ := major
    refine ⟨B₀,D,?_⟩
    filter_upwards [one,trace] with k hu hw
    exact ⟨fun i => harmonicTraceCoeff E (a k i),hu,hw⟩
  · intro n
    obtain ⟨D,trace⟩ := ww n
    refine ⟨D,?_⟩
    filter_upwards [one,trace] with k hu hw
    exact ⟨fun i => harmonicTraceCoeff E (a k i),hu,hw⟩
  intro θ hθ hθ' n
  exact harmonic_fixed_test_limits E hκ hd₀ hd' ha count hp K h hK hh s
    (fun k i => d k i * ∏ v ∈ E, A n k i v) L
    (fun k i hi => mul_nonneg (hd k i hi) (prod_nonneg fun v hv => (tests n k i hi v hv).1.1))
    a unit _ _ (ww n) (first n) (second n) θ hθ hθ'

end QuadraticTwists.Hilbert.Hecke
