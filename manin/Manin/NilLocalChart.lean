import Manin.NilShellChart
import Manin.NilResidue
import Manin.TubeRepresentation

/-! §6. Derive the one-place operator and mass formula on the same
tube. The representation is constructed from the local right action. -/
namespace Manin
open MeasureTheory ProbabilityTheory Set

variable {D W ι X Z : Type*} {Y : ι → Type*} {G : Type}
    [MeasurableSpace D] [MeasurableSpace G] [Add W]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [Group G] [TopologicalSpace G] [SecondCountableTopology G] [BorelSpace G]
    {π : Measure X} [IsProbabilityMeasure π] {dg : Measure D} {ω : Measure G}
    {u : D → W} {w : G → W} {κ : W → ℝ} {U : Set G}
    {x : D → X} {y : D → (∀ v, Y v)} {v : ι} {η : G → Y v}
    {R : Z → X → X} {χ : Z → ℂ} {L : ι → Set (X → X)}
    {p N J : ℝ} {d m : ℕ}

/-- The local group acts on the quotient. The raw density and the global
height decomposition use the same local height w. -/
def NilLocalChart (dg : Measure D) (π : Measure X) (x : D → X) (y : D → (∀ v, Y v))
    (u : D → W) (κ : W → ℝ) (R : Z → X → X) (χ : Z → ℂ) (L : ι → Set (X → X))
    (v : ι) (η : G → Y v) (ω : Measure G) (w : G → W) (U : Set G)
    (d m : ℕ) (p N J : ℝ) : Prop :=
  ∃ (A : Type) (_ : MeasurableSpace A) (σ : Measure A) (μ : Measure G) (b : A × G → D)
    (r : A → W) (T : G → C(X,X)),
    SFinite σ ∧ SFinite μ ∧ μ.IsHaarMeasure ∧ Measurable b ∧ (σ.prod μ).map b = dg ∧
    ω = μ.withDensity (fun g => ENNReal.ofReal (Real.exp (-κ (w g)))) ∧
    IsCompact U ∧ IsOpen U ∧ (∀ g ∈ U, ∀ t ∈ U, w g = w t) ∧
    (∀ a g, u (b (a,g)) = r a + w g) ∧
    (∀ a g t i, i ≠ v → y (b (a,g)) i = y (b (a,t)) i) ∧
    (∀ a g, y (b (a,g)) v = η g) ∧
    Continuous (fun p : G × X => T p.1 p.2) ∧
    (∀ t, MeasurePreserving (T t) π π) ∧ (∀ z, T 1 z = z) ∧
    (∀ g t z, T t (T g z) = T (g*t) z) ∧
    (∀ a g t, T t (x (b (a,g))) = x (b (a,g*t))) ∧
    (∀ t z a, ∃ z', χ z' = χ z ∧ T t (R z a) = R z' (T t a)) ∧
    (∀ i, i ≠ v → ∀ F ∈ L i, ∀ t a, T t (F a) = F (T t a)) ∧
    NilResidue T R χ (L v) ω U d m p N J

theorem nil_tube_of_chart {A C : ℝ}
    (hp : 2 ≤ p) (hlarge : 4 * (2*C + 2*m) ≤ p) (hm : 0 < m)
    (hN : 0 < p ^ (d - 1)) (ha : (2*A)^2 ≤ p)
    (hn : |N - p ^ (d - 1)| ≤ A * p ^ (d - 1) * Real.sqrt p⁻¹)
    (hC : 0 ≤ C) (hb : J ≤ C * p ^ (d - 1) / p)
    (h : NilLocalChart dg π x y u κ R χ L v η ω w U d m p N J) :
    MeasurableSet U ∧ ω.real U = N * (p - 1) / p ^ (d + 1) ∧
      ∀ bad, NilTubeAt dg π x y u R χ L bad (1 / 2) v η U := by
  obtain ⟨A',_,σ,μ,b,r,T,hs,hμ,hh,hb',hmap,hω,hc,ho,hw,hu,hy,hη,hT,hπ,h1,hprod,hact,
    hphase,hcomm,hr⟩ := h
  have hcond := cond_tube_inverse_height hω ho.measurableSet
    (fun g hg t ht => congrArg κ (hw g hg t ht))
  obtain ⟨hmass,hsh⟩ := nil_shell_of_residue hcond hp hlarge hm hN ha hn hC hb hr
  obtain ⟨B,hB⟩ := exists_tube_representation π hπ h1 hprod
  refine ⟨ho.measurableSet,hmass,fun bad =>
    nil_tube_of_shell_action B hb' hmap hc ho ?_ hy hη hT hB ?_ hphase
      (fun i _ => hcomm i) hsh⟩
  · intro a g hg t ht
    rw [hu,hu,hw g hg t ht]
  · intro a g t
    rw [hact,mul_inv_cancel_left]

end Manin
