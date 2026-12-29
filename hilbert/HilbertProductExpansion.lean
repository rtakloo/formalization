import HilbertCompactMajorant
import HilbertUniformKernel

/-! §24, Hexagon v1 lines 5475–5530. The ambient group is written
finite × archimedean. The finite test is a continuous compactly supported
function on the group at finite places. Identification with the
chosen finite Euler product and the representation data is separate. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Topology
open scoped InnerProductSpace ComplexConjugate
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable

variable {G V : Type} [Fintype V]

def productTest (f : G → ℂ) (n : V → ℕ) (even : ∀ j, Even (n j+1))
    (z : G × (V → RealPGL)) := f z.1 * ∏ j, realTestPGL (n j) (even j) (z.2 j)

theorem product_test_cont [TopologicalSpace G] {f : G → ℂ} (hf : Continuous f)
    (n : V → ℕ) (even : ∀ j, Even (n j+1)) : Continuous (productTest f n even) :=
  (hf.comp continuous_fst).mul ((real_product_cont n even).comp continuous_snd)

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] {f : G → ℂ}
    {μ : Measure G} {ν : V → Measure RealPGL}

set_option maxHeartbeats 300000 in
theorem product_majorant [IsFiniteMeasureOnCompacts μ] [∀ j, (ν j).IsMulLeftInvariant]
    (hf : Continuous f) (hs : HasCompactSupport f)
    (n : V → ℕ) (hn : ∀ j, 3 ≤ n j) (even : ∀ j, Even (n j+1))
    (kl : ∀ j, Integrable (realTestPGL (n j) (even j)) (ν j)) :
    PairMajorant (μ.prod (Measure.pi ν)) (productTest f n even) := by
  letI : ∀ j, SigmaFinite (ν j) := fun j => radial_sigma (hn j) (even j) (kl j)
  have hh := real_product_majorant ν n hn even kl
  have hm := compact_majorant (μ := μ) hf hs
  have hp := PairMajorant.prod (H := V → RealPGL) (ν := Measure.pi ν) (g := fun z => ∏ j, realTestPGL (n j) (even j) (z j)) hm hh
  exact hp

variable [SecondCountableTopology G] [LocallyCompactSpace G] [μ.IsHaarMeasure]
    [∀ j, (ν j).IsHaarMeasure] {Γ : Subgroup (G × (V → RealPGL))} [DiscreteTopology Γ] [Countable Γ]
    {D : Set (G × (V → RealPGL))} {Y : Type} {q : (G × (V → RealPGL)) → Y} [TopologicalSpace Y]
    [MeasurableSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [FirstCountableTopology Y] [OpensMeasurableSpace Y]
    {ω : Measure Y} [IsFiniteMeasureOnCompacts ω] [ω.IsOpenPosMeasure]

set_option maxHeartbeats 600000 in
theorem product_expansion
    {β X : Type} [Fintype β] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (hd : IsFundamentalDomain Γ D (μ.prod (Measure.pi ν)))
    (hq : MeasurePreserving q ((μ.prod (Measure.pi ν)).restrict D) ω)
    (sur : Function.Surjective q) (cq : Continuous q) (oq : IsOpenMap q)
    (fiber : ∀ x y, q x = q y ↔ ∃ γ : Γ, x = γ • y)
    (hf : Continuous f) (hs : HasCompactSupport f)
    (n : V → ℕ) (hn : ∀ j, 3 ≤ n j) (even : ∀ j, Even (n j+1))
    (kl : ∀ j, Integrable (realTestPGL (n j) (even j)) (ν j))
    (R : Lp ℂ 2 ω →ₗ[ℂ] Lp ℂ 2 ω)
    (right : ∀ (s : Set Y) (ht : IsCompact s), ∀ᵐ x ∂(μ.prod (Measure.pi ν)).restrict D,
      R (indicatorConstLp 2 ht.measurableSet (ht.measure_lt_top (μ := ω)).ne (1 : ℂ)) (q x) =
        ∫ g, productTest f n even g * s.indicator (fun _ => (1 : ℂ)) (q (x * g))
          ∂μ.prod (Measure.pi ν))
    (emb : X →ₗᵢ[ℂ] Lp ℂ 2 ω) (basis : OrthonormalBasis β ℂ X) (op : X →ₗ[ℂ] X)
    (action : ∀ v, R (emb v) = emb (op v))
    (kill : ∀ w, (∀ v, ⟪emb v, w⟫_ℂ = 0) → R w = 0)
    (evalAt : Y → X →ₗ[ℂ] ℂ)
    (rep : ∀ v, ∀ᵐ y ∂ω, emb v y = evalAt y v)
    (evalCont : ∀ v, Continuous (fun y => evalAt y v))
    (x y : (G × (V → RealPGL))) :
    HasSum (fun γ : Γ => productTest f n even (x⁻¹ * (γ • y)))
      (∑ j, evalAt (q x) (op (basis j)) * conj (evalAt (q y) (basis j))) := by
  letI : ∀ j, SigmaFinite (ν j) := fun j => radial_sigma (hn j) (even j) (kl j)
  letI : (Measure.pi ν).IsMulLeftInvariant := Measure.pi.isMulLeftInvariant ν
  letI : MeasurableMul (V → RealPGL) := inferInstance
  letI : (μ.prod (Measure.pi ν)).IsMulLeftInvariant := Measure.prod.instIsMulLeftInvariant
  have hm := product_majorant (μ := μ) (ν := ν) hf hs n hn even kl
  have ht := product_test_cont hf n even
  exact majorized_expansion (μ := μ.prod (Measure.pi ν)) (Γ := Γ) (f := productTest f n even) hd hq sur cq oq fiber hm
    ht R right emb basis op action kill evalAt rep evalCont x y

end QuadraticTwists.Hilbert.Hecke
