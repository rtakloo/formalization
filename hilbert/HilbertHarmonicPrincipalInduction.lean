import HilbertHarmonicPrincipalIrreducible
import HilbertHarmonicPrincipalOrbit

/-! §23, lines 5317–5326. Smooth normalized induction for the compact model. -/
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
    (M : HarmonicPrincipalHilbert w α)
local notation "K" => fieldAt w
local notation "G" => LocalPGL K
local notation "U" => unitAt w
local notation "μ₀" => localPGLHaar w
local notation "V" => ttPrincipalSpace w α
local notation "R" => ttPrincipalAction w α
local notation "u" => ttPrincipalVector w α
local notation "v" => M.inc (ttPrincipalVector w α)
local notation "S" => M.act
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "v₀" => (Valued.v : Valuation K ℤₘ₀)
local notation "D" => (fun y : Kˣ => localClass (mellinUnit y))
local notation "N" => (fun x : K => localClass (axisUnit x))
open Filter Topology

def harmonicSmoothInduced (f : G → ℂ) : Prop :=
  IsLocallyConstant f ∧ ∀ t : K, ∀ y : Kˣ, ∀ n : ℤ, v₀ y.val = ttVal n → ∀ g,
    f (N t * D y * g) = (α:ℂ)^n * (Real.sqrt q:ℂ)^(-n) * f g

theorem harmonic_induction_iff (f : G → ℂ) :
    f ∈ V ↔ harmonicSmoothInduced w α f := by
  constructor
  · intro hf
    constructor
    · rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      have ht : Tendsto (fun y : G => x⁻¹*y) (𝓝 x) (𝓝 1) := by
        simpa using (continuous_const.mul continuous_id : Continuous (fun y : G => x⁻¹*y)).tendsto x
      filter_upwards [ht.eventually hf.1] with y hy
      simpa using hy x
    intro t y n hy g
    rw [hf.2 t y n hy,div_zpow,div_eq_mul_inv,zpow_neg]
  rintro ⟨lc,cov⟩
  constructor
  · let E : Set (G × G) := {p | f (p.2*p.1) = f p.2}
    have op : IsOpen E := by
      rw [isOpen_iff_mem_nhds]
      intro p hp
      rw [IsLocallyConstant.iff_eventually_eq] at lc
      filter_upwards [((continuous_snd.mul continuous_fst :
        Continuous (fun z : G × G => z.2*z.1)).tendsto p).eventually (lc _),
        (continuous_snd.tendsto p).eventually (lc _)] with z hz hz'
      exact hz.trans (Eq.trans hp hz'.symm)
    have hs : ({1} : Set G) ×ˢ (U : Set G) ⊆ E := by
      rintro ⟨k,g⟩ ⟨hk,_⟩
      change k = 1 at hk
      change f (g*k) = f g
      rw [hk,mul_one]
    obtain ⟨A,B,oa,_,ha,hb,h⟩ := generalized_tube_lemma isCompact_singleton
      (integralPGL_compact w) op hs
    filter_upwards [oa.mem_nhds (Set.singleton_subset_iff.mp ha)] with k hk
    intro g
    obtain ⟨n,a,ha,t,y,he,hy⟩ := tt_principal_cell w g
    have eq : f (a⁻¹*k) = f a⁻¹ := h (a := (k,a⁻¹)) ⟨hk,hb ((integralPGL K).inv_mem ha)⟩
    have eg : g = N t * D y * a⁻¹ := by rw [← he,mul_inv_cancel_right]
    rw [eg,mul_assoc _ a⁻¹,cov t y n hy,cov t y n hy,eq]
  intro t y n hy g
  rw [cov t y n hy,div_zpow,div_eq_mul_inv,zpow_neg]

theorem harmonic_induction_irreducible
    (unitary : ‖(α:ℂ)‖ = 1)
    (irr : (α:ℂ)^2 ≠ (q:ℂ) → (α:ℂ)^2 ≠ (q:ℂ)⁻¹ → ∀ W : Submodule ℂ (G → ℂ), W ≠ ⊥ →
      (∀ f ∈ W, harmonicSmoothInduced w α f) →
      (∀ g : G, ∀ f ∈ W, (fun x => f (x*g)) ∈ W) →
      ∀ f, harmonicSmoothInduced w α f → f ∈ W)
    (W : Submodule ℂ M.H) (cl : IsClosed (W : Set M.H))
    (stable : ∀ g : G, ∀ z ∈ W, S g z ∈ W) (ne : W ≠ ⊥) : W = ⊤ := by
  refine harmonic_completed_irreducible w α M (harmonic_principal_cyclic w α ?_) W cl stable ne
  intro P hp st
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
    (by rintro g _ ⟨f,hf,rfl⟩; exact ⟨R g f,st g f hf,rfl⟩)
  apply top_unique
  intro f _
  obtain ⟨a,ha,e⟩ := all f.val ((harmonic_induction_iff w α _).mp f.property)
  exact (show a = f from Subtype.ext e) ▸ ha

end QuadraticTwists.Hilbert.Hecke
