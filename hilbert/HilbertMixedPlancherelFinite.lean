import HilbertMixedGeometricEstimate
import HilbertConductorMeasure

/-! §24. The local spectral factors have a countable cover by sets
of finite mass, using the exact conductor cutoffs of §23. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F

variable (w : FinitePlace F) {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)
    (D : MixedFamily w L) (hc : BallConductor (F:=F) w τ d)

include D hc in
theorem mixed_plancherel_sigma : SigmaFinite L.pl := by
  let U := fun r : ℕ => {σ : L.D.Ω | (D.label σ).1 ≤ r}
  have hf (r : ℕ) : L.pl (U r) < ⊤ :=
    conductor_measure L.D D.label L.h L.pl L.hp w L.ψ L.P L.H D.x D.family
      (place_normalized_character w L hc) r
  have hu : (⋃ r, U r) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro σ
    exact Set.mem_iUnion.mpr ⟨(D.label σ).1,Nat.le_refl (D.label σ).1⟩
  exact ⟨⟨⟨U,fun _ => trivial,hf,hu⟩⟩⟩

def mixedLocalWeight (weyl : Bool) (σ : L.D.Ω) : ℂ :=
  if weyl then (L.B.A σ:ℂ) * (labelSign (D.label σ).2:ℂ) else (L.B.A σ:ℂ)

include hc in
theorem mixed_weight_integrable (weyl : Bool) :
    Integrable (mixedLocalWeight w L D weyl) L.pl := by
  cases weyl
  · exact (spectral_integrable L.D L.h L.pl L.H.unit L.hp L.B).1
  · exact (mixed_weyl_scalar w L D.family D.unram hc).1

end QuadraticTwists.Hilbert.Hecke
