import HilbertMixedDomainIntegral

/-! §25, v1 lines 5669–5766. Use the splitting argument of
HilbertMixedOrbitSum for both real masses and complex integrals.
Only regular parameters require the summable majorant. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical

theorem mixed_cells_hasSum {E : Type} [NormedAddCommGroup E] {F : Type} [Field F] (f : Option F → E)
    (hs : Summable fun t : Fˣ => f (some (t:F))) :
    HasSum f (f none + f (some 0) + ∑' t : Fˣ, f (some (t:F))) := by
  let g := fun x : Option F => if x = none ∨ x = some 0 then (0:E) else f x
  have hi : Function.Injective (fun t : Fˣ => some (t:F)) :=
    fun _ _ h => Units.ext (Option.some.inj h)
  have hg : HasSum g (∑' t : Fˣ, f (some (t:F))) := by
    refine (hi.hasSum_iff (f := g) ?_).mp ?_
    · intro x hx
      cases x with
      | none => simp [g]
      | some a =>
        by_cases ha : a = 0
        · simp [g,ha]
        exact (hx ⟨Units.mk0 a ha,rfl⟩).elim
    · simpa [Function.comp_def,g] using hs.hasSum
  have h := ((hasSum_ite_eq none (f none)).add (hasSum_ite_eq (some 0) (f (some 0)))).add hg
  convert h using 1
  funext x
  cases x with
  | none => simp [g]
  | some a => by_cases ha : a = 0 <;> simp [g,ha]

variable {F : Type} [Field F] [NumberField F] [Countable F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "G" => (Additive Fˣ × F)
local notation "ι" => algebraMap F U
attribute [local instance] adelicMeas adelicBorel axisAction addA mixedTorusAction
  mixedTorusVAdd mixedPlaneAction
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable [MeasurableSpace (AdeleRing (𝓞 F) F)ˣ] [MeasurableMul (AdeleRing (𝓞 F) F)ˣ]
variable {μ : Measure (AdeleRing (𝓞 F) F)ˣ} {η : Measure (AdeleRing (𝓞 F) F)} [SFinite μ] [SFinite η]
    [μ.IsMulLeftInvariant] [η.IsAddLeftInvariant]

theorem mixed_domain_cells {s : Set Uˣ} {t : Set U}
    (hs : IsAddFundamentalDomain (Additive Fˣ) s μ) (ht : IsAddFundamentalDomain F t η)
    (ψ : U → ℂ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hp : ∀ y, ψ (ι y) = 1) (f : Matrix (Fin 2) (Fin 2) U → ℂ) (D : Uˣ)
    (hi : Integrable (mixedDomainTerm ψ f D none) (μ.prod η))
    (hw : Integrable (mixedDomainTerm ψ f D (some 0)) (μ.prod η))
    (hr : ∀ u : Fˣ, Integrable (mixedDomainTerm ψ f D (some (u:F))) (μ.prod η))
    (B : Fˣ → ℝ) (hb : Summable B)
    (hm : ∀ u : Fˣ, (∫ p, ‖mixedDomainTerm ψ f D (some (u:F)) p‖ ∂μ.prod η) ≤ B u) :
    let I := fun δ => ∫ p, mixedDomainTerm ψ f D δ p ∂μ.prod η
    Summable (fun u : Fˣ => I (some (u:F))) ∧
    (∫ p in s ×ˢ t, ψ p.2 * (∑' q : RationalPGL F,
      f (mixedOrbitMatrix ι p.1 (mixedAdeleRep q).val p.2 D)) ∂μ.prod η) =
      I none + I (some 0) + ∑' u : Fˣ, I (some (u:F)) := by
  intro I
  let M := fun δ => ∫ p, ‖mixedDomainTerm ψ f D δ p‖ ∂μ.prod η
  have hM : Summable (fun u : Fˣ => M (some (u:F))) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hm hb
  have hI : Summable (fun u : Fˣ => I (some (u:F))) :=
    Summable.of_norm_bounded _ hM (fun _ => norm_integral_le_integral_norm _)
  have hall (δ : Option F) : Integrable (mixedDomainTerm ψ f D δ) (μ.prod η) := by
    cases δ with
    | none => exact hi
    | some a =>
      by_cases h : a = 0
      · subst a
        exact hw
      exact hr (Units.mk0 a h)
  exact ⟨hI, (mixed_domain_integral hs ht ψ ha hp f D hall
    (mixed_cells_hasSum M hM).summable).trans (mixed_cells_hasSum I hI).tsum_eq⟩

end QuadraticTwists.Hilbert.Hecke
