import HilbertMixedWeylSpectral

/-! §23. Inversion of a radial sample permutes the integer shells.
The value at zero is handled separately from the shell partition. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
variable {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)

theorem mixed_shell_inverse (f : K → ℂ) (h0 : f 0 = 0) (hi : Integrable f L.P.ν)
    (hr : ∀ k : ℤ, ∀ z y : K, ‖z‖ = q^k → ‖y‖ = q^k → f z = f y) :
    Integrable (fun z => f z⁻¹) L.P.ν ∧
    (∫ z, f z⁻¹ ∂L.P.ν) = ∫ z, f z ∂L.P.ν := by
  choose x hx using mixed_shell_rep w L
  let a := fun k => f (x k)
  obtain ⟨hm,hd,hc⟩ := mixed_radial_shells w
  have hv := mixed_radial_mass w L.P.ν L.H.inv (mixed_excluded_mass w L)
  have ha (k) (z) (hz : z ∈ mixedRadialShell w k) : f z = a k := hr k z _ hz (hx k)
  have hs : Summable fun k => ‖a k‖ := by
    refine (hasSum_integral_iUnion hm hd hi.norm.integrableOn).summable.congr ?_
    intro k
    rw [setIntegral_congr_fun (g := fun _ => ‖a k‖) (hm k)
      (fun z hz => congrArg norm (ha k z hz)),setIntegral_const,measureReal_def,hv]
    simp
  have ht := mixed_shell_integral L.P.ν _ hm hd hc hv f a h0 ha hs
  have he (k) (z) (hz : z ∈ mixedRadialShell w k) : f z⁻¹ = a (-k) := by
    apply ha
    change ‖z⁻¹‖ = q^(-k)
    rw [norm_inv,show ‖z‖ = q^k from hz,zpow_neg]
  have hu := mixed_shell_integral L.P.ν _ hm hd hc hv (fun z => f z⁻¹) (fun k => a (-k))
    (by simp [h0]) he (hs.comp_injective (Equiv.neg ℤ).injective)
  exact ⟨hu.1,hu.2.trans (((Equiv.neg ℤ).tsum_eq a).trans ht.2.symm)⟩

end QuadraticTwists.Hilbert.Hecke
