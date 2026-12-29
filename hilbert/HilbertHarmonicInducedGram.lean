import HilbertHarmonicTemperedInduction

/-! §24, lines 5503–5519. Realize the Gram functionals for the packet
detector inside the given tempered dual, with their values fixed by
the compact-model pairing. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical InnerProductSpace Multiplicative
open NumberField.RingOfIntegers.HeightOneSpectrum
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] localMeas localBorel localProper projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
  HarmonicPrincipalHilbert.normed HarmonicPrincipalHilbert.ips HarmonicPrincipalHilbert.complete

variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (α : ℂˣ)

local notation "K" => fieldAt w
local notation "G" => LocalPGL K
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
variable (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
local notation "e" => originalEquiv w L


theorem harmonic_induced_algebraic
    (unitary : ‖(α:ℂ)‖ = 1)
    (irr : (α:ℂ)^2 ≠ (q:ℂ) → (α:ℂ)^2 ≠ (q:ℂ)⁻¹ → ∀ W : Submodule ℂ (G → ℂ), W ≠ ⊥ →
      (∀ f ∈ W, harmonicSmoothInduced w α f) →
      (∀ g : G, ∀ f ∈ W, (fun x => f (x*g)) ∈ W) →
      ∀ f, harmonicSmoothInduced w α f → f ∈ W)
    (P : Submodule ℂ (ttPrincipalSpace w α)) (hp : P ≠ ⊥)
    (st : ∀ g : G, ∀ f ∈ P, ttPrincipalAction w α g f ∈ P) : P = ⊤ := by
  have nz : P.map (ttPrincipalSpace w α).subtype ≠ ⊥ := by
    intro h
    apply hp
    apply eq_bot_iff.mpr
    intro f hf
    have mem : f.val ∈ P.map (ttPrincipalSpace w α).subtype := ⟨f,hf,rfl⟩
    rw [h] at mem
    exact Subtype.ext (show f.val = 0 from mem)
  have hq : 1 < q := by exact_mod_cast one_lt_absNorm w.maximalIdeal
  have hnorm : ‖(α:ℂ)^2‖ = 1 := by rw [norm_pow,unitary,one_pow]
  have plus : (α:ℂ)^2 ≠ (q:ℂ) := by
    intro h
    rw [h,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at hnorm
    exact hq.ne' hnorm
  have minus : (α:ℂ)^2 ≠ (q:ℂ)⁻¹ := by
    intro h
    rw [h,norm_inv,Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_eq_one] at hnorm
    exact hq.ne' hnorm
  have all := irr plus minus (P.map (ttPrincipalSpace w α).subtype) nz
    (by rintro _ ⟨f,_,rfl⟩; exact (harmonic_induction_iff w α _).mp f.property)
    (by rintro g _ ⟨f,hf,rfl⟩; exact ⟨ttPrincipalAction w α g f,st g f hf,rfl⟩)
  apply top_unique
  intro f _
  obtain ⟨a,ha,he⟩ := all f.val ((harmonic_induction_iff w α _).mp f.property)
  exact (show a = f from Subtype.ext he) ▸ ha


theorem harmonic_induced_pairing
    (irr : ∀ β : ℂˣ, (β:ℂ)^2 ≠ (q:ℂ) → (β:ℂ)^2 ≠ (q:ℂ)⁻¹ →
      ∀ W : Submodule ℂ (G → ℂ), W ≠ ⊥ →
      (∀ f ∈ W, harmonicSmoothInduced w β f) →
      (∀ g : G, ∀ f ∈ W, (fun x => f (x*g)) ∈ W) →
      ∀ f, harmonicSmoothInduced w β f → f ∈ W)
    (ind : harmonicUnitaryInductionCriterion w L)
    (exh : harmonicExhaustiveTemperedDual w L)
    (β : ℂˣ) (hb : ‖(β:ℂ)‖ = 1) :
    ∃ (j : L.D.Ω) (x : L.D.X j) (ℓ : ttPrincipalSpace w β →ₗ[ℂ] ℂ),
      x ≠ 0 ∧ (∀ f, ℓ f = harmonicSectionPair w β (ttPrincipalVector w β) f) ∧
      ∀ g : G, ⟪x,L.D.ρ j (originalEquiv w L g) x⟫_ℂ =
        ℓ (ttPrincipalAction w β g (ttPrincipalVector w β)) := by
  obtain ⟨B⟩ := harmonic_principal_hilbert w β hb
  have nz : B.inc (ttPrincipalVector w β) ≠ 0 := by
    intro hz
    have zero := B.inj (hz.trans (map_zero B.inc).symm)
    have eq : ttPrincipal w β 1 = 0 := congrFun (congrArg Subtype.val zero) 1
    have hq : 0 < q := by exact_mod_cast zero_lt_one.trans (one_lt_absNorm w.maximalIdeal)
    exact zpow_ne_zero _ (div_ne_zero β.ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne')) eq
  letI : Nontrivial B.H := ⟨_,_,nz⟩
  let S := fun z => B.act ((e).symm z)
  have rep (g h x) : S (g*h) x = S g (S h x) := by
    unfold S
    rw [map_mul,B.rep]
  have ir (W : Submodule ℂ B.H) (cl : IsClosed (W : Set B.H))
      (st : ∀ g, ∀ z ∈ W, S g z ∈ W) (ne : W ≠ ⊥) : W = ⊤ := by
    apply harmonic_induction_irreducible w β B hb (irr β) W cl _ ne
    intro g z hz
    simpa only [S,(e).symm_apply_apply] using st (e g) z hz
  obtain ⟨j,a,ha⟩ := exh B.H S rep (fun x => (B.cont x).comp (e).symm.continuous)
    ir (harmonic_induction_tempered w β B L hb ind)
  let v := B.inc (ttPrincipalVector w β)
  refine ⟨j,a v,(innerSL ℂ v).toLinearMap.comp B.inc,?_,fun f => B.pair _ f,?_⟩
  · exact fun h => nz (a.injective (h.trans (map_zero a).symm))
  intro g
  have eq : a (B.act g v) = L.D.ρ j (originalEquiv w L g) (a v) := by
    simpa only [S,(e).symm_apply_apply] using ha (e g) v
  rw [← eq,a.inner_map_map]
  unfold v
  rw [B.inter]
  rfl

theorem harmonic_induced_gram (E : Finset (FinitePlace F))
    (N : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w)
      (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (D : ∀ w, MixedFamily w (N w))
    (irr : ∀ w ∉ E, ∀ β : ℂˣ,
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ) →
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ)⁻¹ →
      ∀ W : Submodule ℂ (LocalPGL (fieldAt w) → ℂ), W ≠ ⊥ →
      (∀ f ∈ W, harmonicSmoothInduced w β f) →
      (∀ g : LocalPGL (fieldAt w), ∀ f ∈ W, (fun x => f (x*g)) ∈ W) →
      ∀ f, harmonicSmoothInduced w β f → f ∈ W)
    (ind : ∀ w ∉ E, harmonicUnitaryInductionCriterion w (N w))
    (exh : ∀ w ∉ E, harmonicExhaustiveTemperedDual w (N w)) :
    ∀ w ∉ E,
      ∃ (T : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
        (_ : MixedFamily w T),
      (∀ β : ℂˣ, ‖(β:ℂ)‖ = 1 → 0 ≤ (β:ℂ).im →
        ∀ M : Submodule ℂ (ttPrincipalSpace w β), M ≠ ⊥ →
          (∀ g : LocalPGL (fieldAt w), ∀ f ∈ M, ttPrincipalAction w β g f ∈ M) → M = ⊤) ∧
      (∀ β : ℂˣ, ‖(β:ℂ)‖ = 1 → 0 ≤ (β:ℂ).im →
        ∃ (b : T.D.Ω) (z : T.D.X b) (ℓ : ttPrincipalSpace w β →ₗ[ℂ] ℂ),
          z ≠ 0 ∧ ∀ g : LocalPGL (fieldAt w), ⟪z,T.D.ρ b (originalEquiv w T g) z⟫_ℂ =
            ℓ (ttPrincipalAction w β g (ttPrincipalVector w β))) := by
  intro t ht
  refine ⟨N t,D t,fun β hb _ => harmonic_induced_algebraic t β hb (irr t ht β),?_⟩
  intro β hb _
  obtain ⟨j,x,ℓ,hx,_,coef⟩ :=
    harmonic_induced_pairing t (N t) (irr t ht) (ind t ht) (exh t ht) β hb
  exact ⟨j,x,ℓ,hx,coef⟩

end QuadraticTwists.Hilbert.Hecke
