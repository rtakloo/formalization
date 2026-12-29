import HilbertTTTriangleMass

/-! §26, v1 lines 5843–5865. The first-variable window after the
second torus has been unfolded for the original test. The sum for
each translate is independent of the idèle representative. The
window estimate controls the norm of the pair before taking limits. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "U" => (AdeleRing (𝓞 F) F)ˣ
local notation "Y" => mellinClass F
variable (E : Finset (FinitePlace F))
  (L : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
variable (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) (ρ : Measure ℝˣ)
    [∀ w, (ν w).IsHaarMeasure] [ρ.IsHaarMeasure]
    (μ : Measure (AdeleRing (𝓞 F) F)ˣ) [μ.IsHaarMeasure]
    (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (hm : μ (mixedIdeleStd F) = (∏ _v : InfinitePlace F, ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)))
    (hρ : ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (v : InfinitePlace F)
    (compact : IsCompact {y : mellinClass F | mellinClassNorm (F:=F) y = 1})
    (u : Set (AdeleRing (𝓞 F) F)ˣ) (hu : IsAddFundamentalDomain (Additive Fˣ) u μ)
    (X : ℝ) (m : (Ideal (𝓞 F))⁰) (hx : (Ideal.absNorm m.val:ℝ) ≤ X)
    (cop : ∀ w ∈ E, ¬ w.maximalIdeal.asIdeal ∣ m.val)
    (h : InfinitePlace F → ℕ) (hh : ∀ j, 2 ≤ h j)
    (even : ∀ j, Even (2*h j-1+1))
    (kl : ∀ j, Integrable (realTestPGL (2*h j-1) (even j)) (η j))
local notation "n₀" => (fun j : V => 2*h j-1)
local notation "r₀" => heckeExponents (S:=mixedPrimeSet E) (K:=X) m.val
local notation "Ψ" => eulerTest n₀ r₀ E (originalTests E mixedTraceChar L)
local notation "R₀" => ttRegularRemainder E (mixedPrimeSet E) ρ (originalTests E mixedTraceChar L) ν
    (absDiscWW F) (zetaWW E) h m.val
local notation "d₀" => (Complex.ofReal (spectralDen E n₀ * spectralGamma h ^ 2))

local notation "b₀" => ttTriangularSum n₀ r₀ E (originalTests E mixedTraceChar L) μ

include mass hm hρ hx hh in
omit [Countable F] in
theorem tt_triangular_class {x y : U} (he : (x : Y) = (y : Y)) (i : Bool) :
    b₀ x i = b₀ y i := by
  have ha := nonZeroDivisors.coe_ne_zero m
  have hs := tt_tri_radial_sum E L ν mass ρ hρ μ hm h hh ha hx
  rw [(hs x i).2,(hs y i).2]
  obtain ⟨a,ha'⟩ := QuotientGroup.eq.mp he
  let r := algebraMap F (AdeleRing (𝓞 F) F)
  let d := Units.map r.toMonoidHom a
  have hy : y = d*x := by rw [show d = x⁻¹*y from ha',mul_comm,mul_inv_cancel_left]
  have h₁ (b : F) : ttTriPoint y (.inl (a.val*b)) = ttTriPoint x (.inl b) := by
    rw [hy,ttTriPoint,ttTriPoint,_root_.mul_inv_rev,Units.val_mul,map_mul]
    change d.val * r b * ((x⁻¹).val * (d⁻¹).val) = _
    rw [show d.val * r b * ((x⁻¹).val * (d⁻¹).val) =
      (d.val * (d⁻¹).val) * (r b * (x⁻¹).val) by ring,show d.val * (d⁻¹).val = 1 from d.val_inv,one_mul]
  have h₂ (b : Fˣ) : ttTriPoint y (.inr (a⁻¹*b)) = ttTriPoint x (.inr b) := by
    rw [hy,ttTriPoint,ttTriPoint,Units.val_mul,Units.val_mul,map_mul]
    change (Units.map r.toMonoidHom a⁻¹).val * r b.val * (d.val * x.val) = _
    rw [map_inv]
    change (d⁻¹).val * r b.val * (d.val * x.val) = _
    rw [show (d⁻¹).val * r b.val * (d.val * x.val) =
      (d.val * (d⁻¹).val) * (r b.val * x.val) by ring,show d.val * (d⁻¹).val = 1 from d.val_inv,one_mul]
  congr 1
  · let e : F ≃ F := Equiv.mulLeft₀ a.val a.ne_zero
    refine Eq.trans ?_ (e.tsum_eq _)
    exact tsum_congr fun b => by
      simp only [show e b = a.val*b from rfl,h₁,Sum.isRight]
  · refine Eq.trans ?_ ((Equiv.mulLeft a⁻¹).tsum_eq _)
    exact tsum_congr fun b => by
      simp only [show Equiv.mulLeft a⁻¹ b = a⁻¹*b from rfl,h₂,Sum.isRight]

include mass hm hρ hu hx hh in
theorem tt_triangular_window (T : ℝ) :
    let γ := (μ.restrict u).restrict (ttFirstBand (F:=F) T)
    let ω := ((μ.prod μ).restrict (u ×ˢ u)).restrict (ttWindowLift (F:=F) T)
    let g := fun p => ttPeriodSingular Ψ false p + ttPeriodSingular Ψ true p
    let b := fun x => b₀ x false + b₀ x true
    Integrable g ω →
    Integrable b γ ∧ (∫ p, g p ∂ω) = (∫ x, b x ∂γ) ∧
    (∫ x, ‖b x‖ ∂γ) ≤ ∫ p, ‖g p‖ ∂ω := by
  intro γ ω g b hg
  have ev (j : V) : Even (2*h j-1+1) := ⟨h j, by have := hh j; omega⟩
  letI := mixed_idele_sigma_finite μ
  have hw : ω = γ.prod (μ.restrict u) := by
    unfold ω γ
    rw [← Measure.prod_restrict, Measure.restrict_prod_eq_prod_univ
      (μ:=μ.restrict u) (ν:=μ.restrict u) (ttFirstBand (F:=F) T)]
    have he : ttWindowLift (F:=F) T = (ttFirstBand (F:=F) T ×ˢ (Set.univ : Set U)) := by
      ext p
      exact (and_iff_left (Set.mem_univ _)).symm
    rw [he]
  rw [hw] at hg ⊢
  have he (x : U) : (∫ y in u, g (x,y) ∂μ) = b x := by
    have hf := fun i : Bool => by
      obtain ⟨hi,hs⟩ := tt_tri_local E L ν mass ρ hρ μ hm h hh
        (nonZeroDivisors.coe_ne_zero m) hx x i
      exact tt_triangle_fiber n₀ ev r₀ E (originalTests E mixedTraceChar L) μ u hu x i hi
        (tt_triangle_lattice (tt_triangle_estimate hs))
    exact (integral_add (hf false).1 (hf true).1).trans
      (congrArg₂ (· + ·) (hf false).2 (hf true).2)
  have hi : Integrable b γ := hg.integral_prod_left.congr (Eventually.of_forall he)
  refine ⟨hi,(integral_prod g hg).trans (integral_congr_ae (Eventually.of_forall he)),?_⟩
  rw [integral_prod _ hg.norm]
  refine integral_mono hi.norm hg.norm.integral_prod_left (fun x => ?_)
  simp only [← he x]
  exact norm_integral_le_integral_norm _

include mass hm hρ v compact hu hx cop hh kl in
theorem tt_space_triangle {ι β H : Type} [Fintype β]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {xParam : ι → Places (mixedPrimeSet E) X → ℝ}
    {A : TraceLevels E mixedTraceChar L component l}
    (vol : ∀ w : E, (L w.val w.property).D.μ ((A.family w).levels 0) = 1)
    {emb : H →ₗᵢ[ℂ] Lp ℂ 2 (traceVolume (finitePGLHaar F) η)}
    {M : PacketModel E mixedTraceChar L component l r₀ xParam η n₀
      (Lp ℂ 2 (traceVolume (finitePGLHaar F) η))}
    (Q : PacketSpace M A emb)
    (basis : OrthonormalBasis β ℂ H) (op : H →ₗ[ℂ] H)
    (right : TraceConvolution (finitePGLHaar F) η
      (finitePGLTest r₀ E (originalTests E mixedTraceChar L)) n₀ even (M.operator even kl))
    (action : ∀ y, M.operator even kl (emb y) = emb (op y))
    (kill : ∀ w, (∀ y, ⟪emb y,w⟫_ℂ = 0) → M.operator even kl w = 0)
    (evalAt : TraceQuotient F → H →ₗ[ℂ] ℂ)
    (rep : ∀ y, ∀ᵐ z ∂traceVolume (finitePGLHaar F) η, emb y z = evalAt z y)
    (evalCont : ∀ y, Continuous (fun z => evalAt z y))
    (a C : ι → ℂ) (hC : ∀ i ∈ l, conj (C i) = C i) :
    let bad := fun w => (mixed_prime_mem E w).symm
    let line := (Q.toTraceTensor even kl op vol bad action).line
    let φ := fun i z => evalAt z (line i)
    let c := fun i => ((∏ w ∈ E, if hw : w ∈ E then (L w hw).B.A (component w hw i) else 1 : ℝ) : ℂ)
    let lam := fun i => (Primes.basis r₀ (xParam i) : ℂ)
    let dm := (μ.restrict u).map (fun y : U => (y : Y))
    let ω := fun T => ((μ.prod μ).restrict (u ×ˢ u)).restrict (ttWindowLift (F:=F) T)
    let g := fun p => ttPeriodSingular Ψ false p + ttPeriodSingular Ψ true p
    let γ := fun T => (μ.restrict u).restrict (ttFirstBand (F:=F) T)
    let b := fun x => b₀ x false + b₀ x true
    (∀ i ∈ l, ∃ D : ℝ, 0 ≤ D ∧ ∀ y : Y,
      let t := mellinClassNorm (F:=F) y
      ‖φ i (mellinPoint (F:=F) y)‖ * max t t⁻¹ ≤ D) →
    (∀ i ∈ l, (∫ y, φ i (mellinPoint (F:=F) y) ∂dm) = a i * (spectralGamma h : ℂ) * C i) →

    (∀ T, Integrable b (γ T) ∧ (∫ p, g p ∂ω T) = (∫ x, b x ∂γ T) ∧
      (∫ x, ‖b x‖ ∂γ T) ≤ ∫ p, ‖g p‖ ∂ω T) ∧
    Tendsto (fun T => (∫ x, b x ∂γ T) / d₀)
      atTop (𝓝 (spectralSum E n₀ l a c (fun i => lam i * C i ^ 2) - R₀)) := by
  intro bad line φ c lam dm ω g γ b decay hT
  obtain ⟨hi,hl⟩ := tt_space_remainder E mixedTraceChar L η ν ρ μ mass hm hρ v compact u hu
    X m hx cop h hh even kl vol Q basis op right action kill evalAt rep evalCont a C hC decay hT
  have hw := fun T => tt_triangular_window E L ν ρ μ mass hm hρ u hu X m hx h hh T (hi T)
  exact ⟨hw,hl.congr' (Eventually.of_forall fun T => congrArg (· / d₀) (hw T).2.1)⟩

end QuadraticTwists.Hilbert.Hecke
