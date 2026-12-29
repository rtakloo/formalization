import HilbertGroupWindow

/-! §24, Hexagon v1, equation (kernel). Descend the geometric sum to
the quotient by the left action. Reindexing uses Lean's totalized tsum
and does not prove convergence. The final HasSum result explicitly
requires summability, independently of continuity of the sum. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace ENNReal
variable {G Y : Type} [Group G] {Γ : Subgroup G} {q : G → Y} {f : G → ℂ}

/-- The two lift changes reindex by γ ↦ a⁻¹ γ b. -/
theorem period_lifts (f : G → ℂ) (a b : Γ) (x y : G) :
    (∑' γ : Γ, f ((a • x)⁻¹ * (γ • (b • y)))) = ∑' γ : Γ, f (x⁻¹ * (γ • y)) := by
  let e := (Equiv.mulLeft a⁻¹).trans (Equiv.mulRight b)
  refine Eq.trans ?_ (e.tsum_eq (fun γ : Γ => f (x⁻¹ * (γ • y))))
  refine tsum_congr fun γ => ?_
  simp [e, Subgroup.smul_def, mul_assoc]

/-- Set-theoretic lifts only. No measurability of a choice of representatives. -/
def quotientKernel (Γ : Subgroup G) (f : G → ℂ) (sur : Function.Surjective q) (z : Y × Y) :=
  ∑' γ : Γ, f ((Function.surjInv sur z.1)⁻¹ * (γ • Function.surjInv sur z.2))

theorem quotientKernel_lift (f : G → ℂ) (sur : Function.Surjective q)
    (fiber : ∀ x y, q x = q y → ∃ γ : Γ, x = γ • y) (x y : G) :
    quotientKernel Γ f sur (q x,q y) = ∑' γ : Γ, f (x⁻¹ * (γ • y)) := by
  obtain ⟨a,ha⟩ := fiber _ x (Function.surjInv_eq sur (q x))
  obtain ⟨b,hb⟩ := fiber _ y (Function.surjInv_eq sur (q y))
  simp only [quotientKernel, ha, hb, period_lifts]

variable [TopologicalSpace G] [TopologicalSpace Y]

theorem quotientKernel_cont (sur : Function.Surjective q) (cq : Continuous q) (oq : IsOpenMap q)
    (fiber : ∀ x y, q x = q y → ∃ γ : Γ, x = γ • y)
    (cont : Continuous (fun z : G × G => ∑' γ : Γ, f (z.1⁻¹ * (γ • z.2)))) :
    Continuous (quotientKernel Γ f sur) := by
  apply ((oq.prodMap oq).isQuotientMap (cq.prodMap cq) (sur.prodMap sur)).continuous_iff.mpr
  change Continuous (fun x : G × G => quotientKernel Γ f sur (q x.1, q x.2))
  simpa only [quotientKernel_lift f sur fiber] using cont

variable [MeasurableSpace G] [MeasurableMul G] [Countable Γ]
    {μ : Measure G} [μ.IsMulLeftInvariant] {D : Set G}
    [MeasurableSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [FirstCountableTopology Y] [OpensMeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]

/-- The group formula at every pair of lifts, including translated
axes. Summability prevents an interpretation by default zero. -/
theorem group_expansion
    {β X : Type} [Fintype β] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (hd : IsFundamentalDomain Γ D μ)
    (hq : MeasurePreserving q (μ.restrict D) ν)
    (sur : Function.Surjective q) (cq : Continuous q) (oq : IsOpenMap q)
    (fiber : ∀ x y, q x = q y ↔ ∃ γ : Γ, x = γ • y)
    (hf : Integrable f μ)
    (cont : Continuous (fun z : G × G => ∑' γ : Γ, f (z.1⁻¹ * (γ • z.2))))
    (R : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 ν)
    (right : ∀ (s : Set Y) (hs : IsCompact s), ∀ᵐ x ∂μ.restrict D,
      R (indicatorConstLp 2 hs.measurableSet (hs.measure_lt_top (μ := ν)).ne (1 : ℂ)) (q x) =
        ∫ g, f g * s.indicator (fun _ => (1 : ℂ)) (q (x * g)) ∂μ)
    (emb : X →ₗᵢ[ℂ] Lp ℂ 2 ν) (basis : OrthonormalBasis β ℂ X) (op : X →ₗ[ℂ] X)
    (action : ∀ v, R (emb v) = emb (op v))
    (kill : ∀ w, (∀ v, ⟪emb v, w⟫_ℂ = 0) → R w = 0)
    (evalAt : Y → X →ₗ[ℂ] ℂ)
    (rep : ∀ v, ∀ᵐ y ∂ν, emb v y = evalAt y v)
    (evalCont : ∀ v, Continuous (fun y => evalAt y v))
    (x y : G) (hsum : Summable (fun γ : Γ => f (x⁻¹ * (γ • y)))) :
    HasSum (fun γ : Γ => f (x⁻¹ * (γ • y)))
      (∑ j, evalAt (q x) (op (basis j)) * conj (evalAt (q y) (basis j))) := by
  have inv : ∀ (γ : Γ) t, q (γ • t) = q t := fun γ t => (fiber _ _).mpr ⟨γ,rfl⟩
  have per := quotientKernel_lift f sur (fun a b => (fiber a b).mp)
  have hc := quotientKernel_cont sur cq oq (fun a b => (fiber a b).mp) cont
  rw [← quotient_expansion hd hq inv hf per hc R right emb basis op action kill evalAt rep
    evalCont (q x,q y), per]
  exact hsum.hasSum

end QuadraticTwists.Hilbert.Hecke
