import HilbertHarmonicCircleCyclic

/-! §24, lines 5439–5440. Orbit tests for smooth principal series at good places. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical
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

theorem harmonic_principal_orbit
    (irr : ∀ M : Submodule ℂ V, M ≠ ⊥ →
      (∀ g : G, ∀ f ∈ M, R g f ∈ M) → M = ⊤)
    (v : V) (hv : v ≠ 0) :
    Submodule.span ℂ (Set.range fun g : G => R g v) = ⊤ := by
  let M := Submodule.span ℂ (Set.range fun g : G => R g v)
  apply irr
  · intro hz
    have mem : R 1 v ∈ M := Submodule.subset_span ⟨1,rfl⟩
    have one : R 1 v = v := by
      apply Subtype.ext
      funext g
      exact congrArg v.val (mul_one g)
    rw [one,show M = ⊥ from hz] at mem
    exact hv mem
  · intro g f hf
    have sub : M ≤ M.comap (R g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      change R g (R a v) ∈ M
      rw [tt_principal_rep]
      exact Submodule.subset_span ⟨g*a,rfl⟩
    exact sub hf

theorem harmonic_principal_cyclic
    (irr : ∀ M : Submodule ℂ V, M ≠ ⊥ →
      (∀ g : G, ∀ f ∈ M, R g f ∈ M) → M = ⊤) :
    Submodule.span ℂ (Set.range fun g : G => R g u) = ⊤ := by
  apply harmonic_principal_orbit w α irr
  intro hz
  have eq : ttPrincipal w α 1 = 0 := congrFun (congrArg Subtype.val hz) 1
  have hq : 0 < q := by exact_mod_cast zero_lt_one.trans (one_lt_absNorm w.maximalIdeal)
  exact zpow_ne_zero _ (div_ne_zero α.ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne')) eq

theorem harmonic_principal_inter (j : L.D.Ω) (T : V →ₗ[ℂ] L.D.X j)
    (cyc : Submodule.span ℂ (Set.range fun g : G => R g u) = ⊤)
    (orbit : ∀ a : G, T (R a u) = L.D.ρ j (originalEquiv w L a) (T u)) :
    ∀ g : G, ∀ f, T (R g f) = L.D.ρ j (originalEquiv w L g) (T f) := by
  intro g f
  have hf : f ∈ Submodule.span ℂ (Set.range fun g : G => R g u) := by
    rw [cyc]
    exact Submodule.mem_top
  induction hf using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,rfl⟩ := hz
    change T (R g (R a u)) = L.D.ρ j (originalEquiv w L g) (T (R a u))
    rw [tt_principal_rep,orbit,orbit,map_mul,L.D.rep]
  | zero => simp
  | add _ _ _ _ ih ik => rw [map_add,map_add,ih,ik,map_add,map_add]
  | smul _ _ _ ih => rw [map_smul,map_smul,ih,map_smul,map_smul]

theorem harmonic_orbit_coverage
    (irr : ∀ β : ℂˣ, ‖(β:ℂ)‖ = 1 → 0 ≤ (β:ℂ).im →
      ∀ M : Submodule ℂ (ttPrincipalSpace w β), M ≠ ⊥ →
        (∀ g : G, ∀ f ∈ M, ttPrincipalAction w β g f ∈ M) → M = ⊤)
    (occ : ∀ β : ℂˣ, ‖(β:ℂ)‖ = 1 → 0 ≤ (β:ℂ).im →
      ∃ (j : L.D.Ω) (T : ttPrincipalSpace w β →ₗ[ℂ] L.D.X j),
        T ≠ 0 ∧ ∀ g : G, T (ttPrincipalAction w β g (ttPrincipalVector w β)) =
          L.D.ρ j (originalEquiv w L g) (T (ttPrincipalVector w β))) :
    harmonicCircleCoverage w L D := by
  apply harmonic_circle_cyclic w L D
  · exact fun β hb hi => harmonic_principal_cyclic w β (irr β hb hi)
  intro β hb hi
  obtain ⟨j,T,hn,orbit⟩ := occ β hb hi
  exact ⟨j,T,hn,harmonic_principal_inter w L β j T
    (harmonic_principal_cyclic w β (irr β hb hi)) orbit⟩

end QuadraticTwists.Hilbert.Hecke
