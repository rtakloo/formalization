import HilbertHarmonicPrincipalCompletion
import HilbertTTPrincipalClosure

/-! §23, lines 5317–5326. Spherical multiplicity and irreducibility
in the completed unramified model. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical InnerProductSpace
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

theorem harmonic_completed_spherical (k : G) (hk : k ∈ U) : S k v = v := by
  rw [M.inter]
  exact congrArg M.inc (Subtype.ext (funext fun g => tt_principal_right w α g k hk))

theorem harmonic_completed_line (x : M.H) :
    (∀ k ∈ U, S k x = x) ↔ x ∈ Submodule.span ℂ {v} := by
  constructor
  · intro hx
    obtain ⟨P,hP⟩ := tt_compact_orbit_operator μ₀ U (integralPGL_compact w) S M.cont
    let W := Submodule.span ℂ {v}
    have all (z : M.H) : P z ∈ W := by
      refine M.dense.induction_on (p:=fun y => P y ∈ W) z
        (W.closed_of_finiteDimensional.preimage P.continuous) ?_
      intro f
      have hr : P (M.inc f) ∈ LinearMap.range M.inc := by
        rw [hP]
        exact tt_principal_average_range w α S M.cont M.inc (fun g y => (M.inter g y).symm) f
      obtain ⟨y,hy⟩ := hr
      have fixed (k : G) (hk : k ∈ U) : R k y = y := by
        apply M.inj
        rw [← M.inter,hy,hP]
        exact tt_principal_average_fixed μ₀ (integralPGL K) (integralPGL_open w).measurableSet
          S M.rep (M.inc f) k hk
      rw [← hy,tt_principal_line w α y fixed,map_smul]
      exact W.smul_mem _ (Submodule.mem_span_singleton_self _)
    have pe : P x = x := by
      rw [hP,setIntegral_congr_fun (integralPGL_open w).measurableSet (g:=fun _ => x) hx,
          setIntegral_const,Measure.real,localPGLHaar_unit,ENNReal.toReal_one,one_smul]
    exact pe ▸ all x
  · intro hx k hk
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul,harmonic_completed_spherical w α M k hk]

theorem harmonic_completed_total
    (cyc : Submodule.span ℂ (Set.range fun g : G => R g u) = ⊤)
    (W : Submodule ℂ M.H) (cl : IsClosed (W : Set M.H))
    (stable : ∀ g : G, ∀ z ∈ W, S g z ∈ W) (hv : v ∈ W) : W = ⊤ := by
  have sub : Submodule.span ℂ (Set.range fun g : G => R g u) ≤ W.comap M.inc := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    change M.inc (R g u) ∈ W
    rw [← M.inter]
    exact stable g _ hv
  rw [cyc] at sub
  exact top_unique (fun z _ => M.dense.induction_on (p:=fun x => x ∈ W) z cl
    (fun f => sub (Submodule.mem_top : f ∈ (⊤ : Submodule ℂ V))))

theorem harmonic_completed_irreducible
    (cyc : Submodule.span ℂ (Set.range fun g : G => R g u) = ⊤)
    (W : Submodule ℂ M.H) (cl : IsClosed (W : Set M.H))
    (stable : ∀ g : G, ∀ z ∈ W, S g z ∈ W) (ne : W ≠ ⊥) : W = ⊤ := by
  apply harmonic_completed_total w α M cyc W cl stable
  by_contra miss
  have orth : v ∈ Wᗮ := by
    apply (W.mem_orthogonal' _).mpr
    intro z hz
    let a := ∫ k in U, S k z ∂μ₀
    have hi := (M.cont z).continuousOn.integrableOn_compact (μ:=μ₀) (integralPGL_compact w)
    have cv : Convex ℝ (W : Set M.H) := (W.restrictScalars ℝ).convex
    have ha := cv.set_average_mem cl ((localPGLHaar_unit w).trans_ne one_ne_zero)
      (integralPGL_compact w).measure_lt_top.ne (f:=fun g => S g z)
      (ae_restrict_of_forall_mem (integralPGL_open w).measurableSet fun g _ => stable g z hz) hi
    rw [setAverage_eq,Measure.real,localPGLHaar_unit,ENNReal.toReal_one,inv_one,one_smul] at ha
    have fix : ∀ k ∈ U, S k a = a :=
      tt_principal_average_fixed μ₀ (integralPGL K) (integralPGL_open w).measurableSet S M.rep z
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp ((harmonic_completed_line w α M a).mp fix)
    have zero : a = 0 := by
      by_cases h : c = 0
      · rw [← hc,h,zero_smul]
      apply False.elim
      apply miss
      have t : c • v ∈ W := hc.symm ▸ (show a ∈ W from ha)
      simpa only [inv_smul_smul₀ h] using W.smul_mem c⁻¹ t
    have eq : ⟪v,a⟫_ℂ = ⟪v,z⟫_ℂ := by
      have e (k : G) (hk : k ∈ U) : ⟪v,S k z⟫_ℂ = ⟪v,z⟫_ℂ := by
        simpa only [harmonic_completed_spherical w α M k hk] using (S k).inner_map_map v z
      unfold a
      rw [← integral_inner hi v,setIntegral_congr_fun (integralPGL_open w).measurableSet
        (g:=fun _ => ⟪v,z⟫_ℂ) e,setIntegral_const,Measure.real,localPGLHaar_unit,
        ENNReal.toReal_one,one_smul]
    rw [← eq,zero,inner_zero_right]
  have st (g : G) (y : M.H) (hy : y ∈ Wᗮ) : S g y ∈ Wᗮ := by
    apply (W.mem_orthogonal _).mpr
    intro z hz
    have eq := (S g).inner_map_map (S g⁻¹ z) y
    have one : S 1 z = z := (S 1).injective (by rw [← M.rep,one_mul])
    rw [← M.rep,mul_inv_cancel,one] at eq
    exact eq.trans ((W.mem_orthogonal _).mp hy _ (stable _ _ hz))
  exact ne (W.orthogonal_eq_top_iff.mp
    (harmonic_completed_total w α M cyc Wᗮ W.isClosed_orthogonal st orth))

end QuadraticTwists.Hilbert.Hecke
