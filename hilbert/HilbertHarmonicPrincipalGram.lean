import HilbertHarmonicPrincipalOrbit

/-! §24, lines 5439–5440. Recover an orbit map by comparing scalar matrix coefficients. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical InnerProductSpace
attribute [local instance] localMeas localBorel localProper hHaar projMeas projBorel
  localPGLMeas localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff
  localPGLHaar_isHaar sphericalHaar_finite
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
local notation "G" => LocalPGL (fieldAt w)
variable (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (D : MixedFamily w L)

variable (α : ℂˣ)
local notation "V" => ttPrincipalSpace w α
local notation "R" => ttPrincipalAction w α
local notation "u" => ttPrincipalVector w α

theorem harmonic_gram_descent {I U X : Type} [AddCommGroup U] [Module ℂ U]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (a : I → U) (b : I → X) (l : I → U →ₗ[ℂ] ℂ)
    (span : Submodule.span ℂ (Set.range a) = ⊤)
    (gram : ∀ i j, ⟪b i,b j⟫_ℂ = l i (a j)) :
    ∃ T : U →ₗ[ℂ] X, ∀ i, T (a i) = b i := by
  let M := Submodule.span ℂ (Set.range b)
  have mem (i : I) : b i ∈ M := Submodule.subset_span ⟨i,rfl⟩
  have unique (x y : X) (hx : x ∈ M) (hy : y ∈ M)
      (eq : ∀ i, ⟪b i,x⟫_ℂ = ⟪b i,y⟫_ℂ) : x = y := by
    have orth : ∀ z ∈ M, ⟪z,x-y⟫_ℂ = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i,rfl⟩ := hz
        rw [inner_sub_right,eq,sub_self]
      | zero => simp
      | add _ _ _ _ h k => rw [inner_add_left,h,k,add_zero]
      | smul _ _ _ h => rw [inner_smul_left,h,mul_zero]
    exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜:=ℂ)).mp (orth _ (M.sub_mem hx hy)))
  have ex (f : U) : ∃ x ∈ M, ∀ i, ⟪b i,x⟫_ℂ = l i f := by
    have hf : f ∈ Submodule.span ℂ (Set.range a) := by rw [span]; exact Submodule.mem_top
    induction hf using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j,rfl⟩ := hz
      exact ⟨b j,mem j, fun i => gram i j⟩
    | zero => exact ⟨0,M.zero_mem,by simp⟩
    | add _ _ _ _ h k =>
      obtain ⟨x,hx,ex⟩ := h
      obtain ⟨y,hy,ey⟩ := k
      exact ⟨x+y,M.add_mem hx hy,fun i => by rw [inner_add_right,ex,ey,map_add]⟩
    | smul c _ _ h =>
      obtain ⟨x,hx,ex⟩ := h
      exact ⟨c • x,M.smul_mem c hx,fun i => by rw [inner_smul_right,ex,map_smul,smul_eq_mul]⟩
  choose t ht et using ex
  let T : U →ₗ[ℂ] X := {
    toFun := t
    map_add' := fun f g => unique _ _ (ht _) (M.add_mem (ht _) (ht _))
      (fun i => by rw [inner_add_right,et,et,et,map_add])
    map_smul' := fun c f => unique _ _ (ht _) (M.smul_mem c (ht _))
      (fun i => by simp only [RingHom.id_apply,inner_smul_right,et,map_smul,smul_eq_mul]) }
  exact ⟨T,fun i => unique _ _ (ht _) (mem i) (fun j => (et _ j).trans (gram j i).symm)⟩

theorem harmonic_principal_gram (j : L.D.Ω) (x : L.D.X j) (hx : x ≠ 0)
    (ℓ : V →ₗ[ℂ] ℂ)
    (coef : ∀ g : G, ⟪x,L.D.ρ j (originalEquiv w L g) x⟫_ℂ = ℓ (R g u))
    (cyc : Submodule.span ℂ (Set.range fun g : G => R g u) = ⊤) :
    ∃ T : V →ₗ[ℂ] L.D.X j, T ≠ 0 ∧
      ∀ g : G, T (R g u) = L.D.ρ j (originalEquiv w L g) (T u) := by
  let b := fun g : G => L.D.ρ j (originalEquiv w L g) x
  have gram (g h : G) : ⟪b g,b h⟫_ℂ = (ℓ.comp (R g⁻¹)) (R h u) := by
    rw [LinearMap.comp_apply,tt_principal_rep,← coef]
    unfold b
    have e := (LinearMap.norm_map_iff_inner_map_map (𝕜:=ℂ) (L.D.ρ j (originalEquiv w L g))).mp
      (L.D.norm j (originalEquiv w L g)) x (L.D.ρ j (originalEquiv w L (g⁻¹*h)) x)
    rw [← L.D.rep,← map_mul,mul_inv_cancel_left] at e
    exact e
  obtain ⟨T,ht⟩ := harmonic_gram_descent (fun g : G => R g u) b
    (fun g => ℓ.comp (R g⁻¹)) cyc gram
  have hu : T u = x := by
    have one : R 1 u = u := by
      apply Subtype.ext
      funext g
      exact congrArg (ttPrincipalVector w α).val (mul_one g)
    have e := ht 1
    rw [one] at e
    apply (L.D.ρ j (originalEquiv w L 1)).injective
    rw [e]
    unfold b
    rw [← L.D.rep,← map_mul,mul_one]
  refine ⟨T,?_,fun g => ?_⟩
  · intro h
    rw [h,LinearMap.zero_apply] at hu
    exact hx hu.symm
  · rw [hu]
    exact ht g

theorem harmonic_gram_coverage
    (irr : ∀ β : ℂˣ, ‖(β:ℂ)‖ = 1 → 0 ≤ (β:ℂ).im →
      ∀ M : Submodule ℂ (ttPrincipalSpace w β), M ≠ ⊥ →
        (∀ g : G, ∀ f ∈ M, ttPrincipalAction w β g f ∈ M) → M = ⊤)
    (occ : ∀ β : ℂˣ, ‖(β:ℂ)‖ = 1 → 0 ≤ (β:ℂ).im →
      ∃ (j : L.D.Ω) (x : L.D.X j) (ℓ : ttPrincipalSpace w β →ₗ[ℂ] ℂ),
        x ≠ 0 ∧ ∀ g : G, ⟪x,L.D.ρ j (originalEquiv w L g) x⟫_ℂ =
          ℓ (ttPrincipalAction w β g (ttPrincipalVector w β))) :
    harmonicCircleCoverage w L D := by
  apply harmonic_orbit_coverage w L D irr
  intro β hb hi
  obtain ⟨j,x,ℓ,hx,coef⟩ := occ β hb hi
  exact ⟨j,harmonic_principal_gram w L β j x hx ℓ coef
    (harmonic_principal_cyclic w β (irr β hb hi))⟩

end QuadraticTwists.Hilbert.Hecke
