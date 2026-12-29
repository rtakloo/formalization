import HilbertHarmonicPrincipalInduction
import HilbertHarmonicWeakContainment

/-! §23, lines 5317–5326. Pass compact approximation of smooth diagonal
coefficients to Hilbert vectors, using WW-F590’s Fell convention. -/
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
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
variable (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
local notation "e" => originalEquiv w L

def harmonicRegularApprox (c : L.D.G → ℂ) : Prop :=
  ∀ C : Set L.D.G, IsCompact C → ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (u : Fin n → Lp ℂ 2 L.D.μ), ∀ z ∈ C,
      ‖c z - ∑ j, harmonicRegCoeff L.D (u j) z‖ < ε

/-- The analytic induction input only concerns ordinary locally constant
functions and integrals on the maximal compact subgroup. -/
def harmonicUnitaryInductionCriterion : Prop :=
  ∀ β : ℂˣ, ‖(β:ℂ)‖ = 1 → ∀ f, harmonicSmoothInduced w β f →
    harmonicRegularApprox w L (fun z =>
      ∫ k in unitAt w, ⟪f k⁻¹,f (k⁻¹ * (e).symm z)⟫_ℂ ∂localPGLHaar w)

theorem harmonic_induction_tempered (ha : ‖(α:ℂ)‖ = 1)
    (ind : harmonicUnitaryInductionCriterion w L) (v : M.H) :
    harmonicRegularApprox w L (fun z => ⟪v,M.act ((e).symm z) v⟫_ℂ) := by
  intro C hc ε he
  have ct : Continuous (fun y : M.H => ‖v-y‖ * (‖v‖ + ‖y‖)) :=
    (continuous_const.sub continuous_id).norm.mul (continuous_const.add continuous_id.norm)
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (ct.continuousAt (x:=v)) (ε/2) (half_pos he)
  obtain ⟨f,hf⟩ := M.dense.exists_dist_lt v hδ
  have small := h (show dist (M.inc f) v < δ by rwa [dist_comm])
  simp only [sub_self,norm_zero,zero_mul,dist_zero_right,Real.norm_eq_abs] at small
  have ht := (le_abs_self _).trans_lt small
  obtain ⟨n,u,hu⟩ := ind α ha f.val ((harmonic_induction_iff w α _).mp f.property)
    C hc (ε/2) (half_pos he)
  refine ⟨n,u,?_⟩
  intro z hz
  let T := M.act ((e).symm z)
  let y := M.inc f
  have hs : ‖⟪y,T y⟫_ℂ - ∑ j, harmonicRegCoeff L.D (u j) z‖ < ε/2 := by
    unfold y T
    rw [M.inter,M.pair]
    exact hu z hz
  have diff : ‖⟪v,T v⟫_ℂ - ⟪y,T y⟫_ℂ‖ < ε/2 := by
    have eq : ⟪v,T v⟫_ℂ - ⟪y,T y⟫_ℂ = ⟪v-y,T v⟫_ℂ + ⟪y,T (v-y)⟫_ℂ := by
      rw [map_sub,inner_sub_right,inner_sub_left,sub_add_sub_cancel]
    rw [eq]
    refine lt_of_le_of_lt ((norm_add_le _ _).trans
      (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))) ?_
    rw [T.norm_map,T.norm_map,mul_comm ‖y‖,← mul_add]
    exact ht
  rw [← dist_eq_norm] at diff hs ⊢
  exact (dist_triangle _ ⟪y,T y⟫_ℂ _).trans_lt ((add_lt_add diff hs).trans_eq (add_halves ε))

/-- Exhaustion is for arbitrary irreducible continuous unitary representations
weakly contained in the left regular representation, in the dual's own coordinates. -/
def harmonicExhaustiveTemperedDual : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (S : L.D.G → H ≃ₗᵢ[ℂ] H),
    (∀ g h x, S (g*h) x = S g (S h x)) → (∀ x, Continuous (fun g => S g x)) →
    (∀ W : Submodule ℂ H, IsClosed (W : Set H) →
      (∀ g, ∀ z ∈ W, S g z ∈ W) → W ≠ ⊥ → W = ⊤) →
    (∀ v, harmonicRegularApprox w L (fun z => ⟪v,S z v⟫_ℂ)) →
    ∃ (j : L.D.Ω) (a : H ≃ₗᵢ[ℂ] L.D.X j), ∀ g z, a (S g z) = L.D.ρ j g (a z)

theorem harmonic_tempered_circle_coverage (D : MixedFamily w L)
    (irr : ∀ β : ℂˣ, (β:ℂ)^2 ≠ (q:ℂ) → (β:ℂ)^2 ≠ (q:ℂ)⁻¹ →
      ∀ W : Submodule ℂ (G → ℂ), W ≠ ⊥ →
      (∀ f ∈ W, harmonicSmoothInduced w β f) →
      (∀ g : G, ∀ f ∈ W, (fun x => f (x*g)) ∈ W) →
      ∀ f, harmonicSmoothInduced w β f → f ∈ W)
    (ind : harmonicUnitaryInductionCriterion w L)
    (exh : harmonicExhaustiveTemperedDual w L) : harmonicCircleCoverage w L D := by
  apply harmonic_completed_coverage w L D
  intro β hb B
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
  exact ⟨j,a,fun g z => by simpa only [S,(e).symm_apply_apply] using ha (e g) z⟩

end QuadraticTwists.Hilbert.Hecke
