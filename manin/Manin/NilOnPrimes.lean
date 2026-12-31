import Manin.NilRawMass
import Manin.NilFamily

/-! Corollary 6.4. Take the actual finite places of norm p for p in
a specified set of rational primes. The §3 presentation controls raw mass. -/
namespace Manin
open MeasureTheory Filter Asymptotics Set IsDedekindDomain
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {I T : Type} [Fintype I] [DecidableEq I] [Fintype T]
    (F : I → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]

def nilOverPrimes (K T : Type) [Field K] [NumberField K] (Q : Set ℕ) : Set (NilPlace K T) :=
  {v | ∃ w : HeightOneSpectrum (𝓞 K), v = Sum.inl w ∧ Ideal.absNorm w.asIdeal ∈ Q}

omit [Fintype T] in
theorem nil_place_of_norm {Q : Set ℕ}
    (h : ∀ᶠ p : Q in cofinite, ∃ w : HeightOneSpectrum (𝓞 K), Ideal.absNorm w.asIdeal = p.val) :
    ∀ᶠ p : Q in cofinite, ∃ v : nilOverPrimes K T Q, nilNorm v.val = (p.val : ℝ) := by
  filter_upwards [h] with p hp
  obtain ⟨w,hw⟩ := hp
  refine ⟨⟨.inl w,w,rfl,hw.symm ▸ p.property⟩,?_⟩
  exact congrArg Nat.cast hw

variable {X Z W : Type*} {D : Type} {Y : NilPlace K T → Type*} {O : NilPlace K T → Type}
    [∀ v, Group (O v)] [∀ v, TopologicalSpace (O v)]
    [∀ v, MeasurableSpace (O v)]
    [TopologicalSpace X] [MeasurableSpace X]
    [MeasurableSpace D] {π : Measure X}
    {x : D → X} {y : D → (∀ v, Y v)} {dg ν : Measure D}
    {R : Z → X → X} {L : NilPlace K T → Set (X → X)} {χ : Z → ℂ}
    [Add W] {u : D → W} {κ : W → ℝ} {w : ∀ v, O v → I → ℝ}
    {η : ∀ v, O v → Y v} {μ : ∀ v, Measure (O v)} [∀ v, IsFiniteMeasure (μ v)]
    {ρ : I → ℝ} {u' : D → I → ℝ} {e : (I → ℝ) → W}

def NilAtPrimes (dg : Measure D) (π : Measure X)
    (x : D → X) (y : D → (∀ v, Y v)) (u : D → W) (κ : W → ℝ) (R : Z → X → X)
    (χ : Z → ℂ) (L : NilPlace K T → Set (X → X)) (μ : ∀ v, Measure (O v)) (η : ∀ v, O v → Y v)
    (w : ∀ v, O v → W) (Q : Set ℕ) : Prop :=
  ∃ (d m : ℕ) (N J : NilPlace K T → ℝ) (U : ∀ v, Set (O v)),
    1 ≤ d ∧ 0 < m ∧
    (fun v : nilOverPrimes K T Q => N v - nilNorm v.val ^ (d - 1)) =O[cofinite]
      (fun v : nilOverPrimes K T Q => nilNorm v.val ^ (d - 1) * Real.sqrt (nilNorm v.val)⁻¹) ∧
    (fun v : nilOverPrimes K T Q => J v) =O[cofinite]
      (fun v : nilOverPrimes K T Q => nilNorm v.val ^ (d - 1) / nilNorm v.val) ∧
    ∀ᶠ v : nilOverPrimes K T Q in cofinite, NilLocalChart dg π x y u κ R χ L v (η v) (μ v)
      (w v) (U v) d m (nilNorm v.val) (N v) (J v)

theorem nil_family_of_primes {Q : Set ℕ}
    (hw : ∀ v, Measurable (w v)) (hpres : NilPresentation F ρ μ η w ν u' y ∅)
    (hQ : (¬ Summable (fun p : Q => (p.val : ℝ)⁻¹)))
    (hp : ∀ᶠ p : Q in cofinite, ∃ a : HeightOneSpectrum (𝓞 K), Ideal.absNorm a.asIdeal = p.val)
    (h : NilAtPrimes dg π x y u κ R χ L μ η (fun v g => e (w v g)) Q) :
    NilResidueFamily dg π x y u κ R χ L μ η (fun v g => e (w v g)) := by
  obtain ⟨d,m,N,J,U,hd,hm,hn,hj,hl⟩ := h
  exact ⟨nilOverPrimes K T Q,Q,d,m,nilNorm,N,J,U,hQ,hd,hm,nil_place_of_norm hp,
    nil_norm_tendsto _,nil_raw_mass_of_presentation F hw hpres _,hn,hj,hl⟩

end Manin
