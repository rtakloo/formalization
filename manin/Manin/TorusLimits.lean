import Manin.TorusFactors

/-! Lemma 8.3. The untwisted calculation uses the product of the
field residues. An unselected character needs only the local model
in the vanishing case and no boundary integral comparison. -/

namespace Manin
open MeasureTheory Set Filter Topology
open scoped NNReal

variable {K : Type} [Field K] [NumberField K] {I : Type} [Fintype I] [DecidableEq I]
    (T : Type) [Fintype T] (F : I → Type)
    [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    {Y : Type*} [MeasurableSpace Y] {Z : Type*} [TopologicalSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] [CompactSpace Z]
    {ν : Measure Y} {u : Y → I → ℝ} {χ : Y → ℂ} {ξ : Y → Z}
    {Ω : Type} {X : Ω → Type*} [∀ v, TopologicalSpace (X v)]
    [∀ v, CompactSpace (X v)] [∀ v, T2Space (X v)]
    (p : ∀ v, C(Z, X v)) (hp : ∀ x y, x ≠ y → ∃ v, p v x ≠ p v y)
    (hu : Measurable u) (hξ : Measurable ξ)

include hp hu hξ in
theorem torus_ordinary_limit [∀ v, MeasurableSpace (X v)]
    {μ : ∀ v, Measure (X v)} [∀ v, IsFiniteMeasure (μ v)] (hμ : ∀ v, μ v ≠ 0)
    {r : (∀ v, X v) → Z} {M pX ρT : ℝ≥0}
    (hr : Measurable r) (hM : HasProd (fun v => (μ v).real univ) (M : ℝ))
    (h : ∀ f ∈ coordinateProducts p, ∃ s : Finset Ω, ∃ ψ : ∀ v, X v → ℂ,
      (∀ v ∈ s, Measurable (ψ v)) ∧ (∀ v ∉ s, ∀ y, ψ v y = 1) ∧
      (∀ x, f (r x) = ∏ v ∈ s, ψ v (x v)) ∧
      ProductModel (K := K) T F (0 : ℤ →+ (I → ℤ)) 0 ν u
        (fun y => f (ξ y)) ((ρT : ℂ) * ((pX : ℂ) * ∏' v, ∫ y, ψ v y ∂μ v))) :
    VolumeBoxBound ν u ∧ ∀ (f : C(Z,ℂ)) (ψ : (I → ℝ) → ℂ), Continuous ψ →
      HasCompactSupport ψ → Tendsto (fun t => ∫ y, f (ξ y) * ψ (u y - t) ∂ν)
        atTop (𝓝 ((ρT : ℂ) * (∫ z, f z ∂peyreMeasure pX M r hμ) * ∫ w, ψ w)) := by
  have H := volume_of_peyre_models (K := K) (pX := ρT * pX) (χ := fun _ => 1)
    (e := fun _ => 1) (ν := ν) hμ p T F hp hr hM hu measurable_const
    (fun _ => (norm_one (α := ℂ)).le) hξ measurable_const (fun _ => (norm_one (α := ℂ)).le)
  have ht := H (by
    intro f hf
    obtain ⟨s,g,hg,h1,he,hm⟩ := h f hf
    refine ⟨s,g,hg,h1,fun x => by simpa only [mul_one] using he x,?_⟩
    simpa only [mul_one, NNReal.coe_mul, Complex.ofReal_mul, mul_assoc] using hm)
  refine ⟨ht.1,fun f ψ hψ hk => ?_⟩
  simpa only [mul_one, torus_peyre_scale hμ] using ht.2 f (mem_univ _) ψ hψ hk

include hp hu hξ in
theorem torus_unselected_limit {A : Type*} [AddCommGroup A] {G : I → Type*}
    [∀ j, AddCommGroup (G j)] (d : A →+ (∀ j, G j)) (α : A)
    (hd : d α ≠ 0) (hta : SimplePoleTauberian)
    (hχ : Measurable χ) (hn : ∀ y, ‖χ y‖ ≤ 1)
    (h : ∀ f ∈ coordinateProducts p, ∃ b : ℂ, ProductModel (K := K) T F d α ν u
      (fun y => f (ξ y) * χ y) b) :
    VolumeBoxBound ν u ∧ ∀ (f : C(Z,ℂ)) (ψ : (I → ℝ) → ℂ), Continuous ψ →
      HasCompactSupport ψ → Tendsto (fun t => ∫ y, f (ξ y) * χ y * ψ (u y - t) ∂ν)
        atTop (𝓝 0) := by
  have hout : α ∉ d.ker.carrier := hd
  have htest (g : C(Z, ℂ)) (hg : g ∈ coordinateProducts p) :
      VolumeBoxBound ν u ∧ ∀ ψ : (I → ℝ) → ℂ, Continuous ψ → HasCompactSupport ψ →
        Tendsto (fun t => ∫ y, g (ξ y) * χ y * ψ (u y - t) ∂ν) atTop (𝓝 0) := by
    obtain ⟨b,hm⟩ := h g hg
    have hmeas : Measurable (fun y => g (ξ y) * χ y) :=
      (g.continuous.measurable.comp hξ).mul hχ
    obtain ⟨hb,hl⟩ := volume_of_productModel (K := K) (B := d.ker) (d := d)
      (α := α) T F (fun _ => Iff.rfl) (fun _ => hta) hu hmeas hm
    refine ⟨hb, fun ψ hψ hk => ?_⟩
    simpa only [Set.indicator_of_not_mem hout, zero_mul] using hl ψ hψ hk
  have hb := (htest _ (coordinateProducts_one p)).1
  refine ⟨hb, fun f ψ hψ hk => ?_⟩
  obtain ⟨M,L,hM,hL⟩ := exists_volume_functional hb hu hχ hn hξ hψ hk
  have hzero (g : C(Z, ℂ)) (hg : g ∈ coordinateProducts p) :
      Tendsto (fun t => L t g) atTop (𝓝 ((0 : C(Z, ℂ) →L[ℂ] ℂ) g)) := by
    simpa only [hL, ContinuousLinearMap.zero_apply] using (htest g hg).2 ψ hψ hk
  simpa only [hL, ContinuousLinearMap.zero_apply] using
    tendsto_of_dense_test_span (P := 0) hM (dense_span_coordinateProducts p hp) hzero f

end Manin
