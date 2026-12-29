import HilbertMixedDomainTest
import HilbertMixedStagePullback
import HilbertMixedAbsoluteSum
import HilbertConductorCharacter

/-! §25, v1 lines 5669–5678 and 5700–5738. Construct the translating
idèle, use the local product character and sum the regular majorant
independently of the identity and Weyl integrals. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Oscillation
open scoped Classical
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "ι" => algebraMap F U
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
attribute [local instance] adelicMeas adelicBorel axisAction addA mixedTorusAction
  mixedTorusVAdd mixedPlaneAction mixedIdeleMeas mixedIdeleBorel localMeas localBorel localProper
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))

theorem mixed_delta_exists :
    ∃ D : Uˣ, (∀ w, finiteAxisCoord w D.val = finiteDelta E τ L w) ∧
      ∀ j, realAxisCoord j D.val = 1 := by
  obtain ⟨a,ha,ea⟩ := mixed_finite_lift E (fun w =>
    Units.mk0 (finiteDelta E τ L w.val) (finiteDelta_ne E τ L w.val))
  let z : U := (1,a.val)
  let u : U := (1,(a⁻¹).val)
  have hz : z*u = 1 := Prod.ext (one_mul _) a.val_inv
  refine ⟨⟨z,u,hz,by rw [mul_comm,hz]⟩,?_,fun j => map_one (archCoord j)⟩
  intro w
  by_cases hw : w ∈ E
  · exact ea ⟨w,hw⟩
  rw [finiteDelta_off E τ L w hw]
  exact ha w.maximalIdeal (by simpa using hw)

def mixedDomainDelta : Uˣ := (mixed_delta_exists E τ L).choose

def mixedDomainChar (y : U) : ℂ :=
  (∏ᶠ w, τ w (y.2 w.maximalIdeal)) * ∏ j, charOne (archCoord j (y.1 j))

variable {S : Set (Ideal (𝓞 F))} {K : ℝ}
theorem mixed_domain_actual_test (r : Places S K → ℕ) (n : V → ℕ)
    (hc : ∀ w ∉ E, BallConductor (F:=F) w (τ w) 0) (δ : Option F) :
    mixedDomainTerm (mixedDomainChar τ) (eulerTest n r E (originalTests E τ L))
      (mixedDomainDelta E τ L) δ = mixedAdeleTest E τ L r n δ := by
  have h := (mixed_delta_exists E τ L).choose_spec
  funext p
  exact mixed_domain_test r E τ L n _ h.1 h.2 (mixedDomainChar τ)
    (fun w hw y hy => (hc w hw).trivial y (by rw [pow_zero]; exact (completion_le _ _).mpr hy))
    (fun _ => rfl) δ p

variable [Countable F] {μ : Measure (AdeleRing (𝓞 F) F)ˣ} {η : Measure (AdeleRing (𝓞 F) F)}
  [SFinite μ] [SFinite η] [μ.IsMulLeftInvariant] [η.IsAddLeftInvariant]

theorem mixed_domain_actual {s : Set Uˣ} {t : Set U}
    (hs : IsAddFundamentalDomain (Additive Fˣ) s μ) (ht : IsAddFundamentalDomain F t η)
    (hp : ∀ y, mixedDomainChar τ (ι y) = 1)
    (ν : ∀ w : P, Measure (fieldAt w))
    (mass : ∀ w ∉ E, ν w (unitShell w) = 1)
    (hc : ∀ w ∉ E, BallConductor (F:=F) w (τ w) 0)
    (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
    (inv : ∀ w ∉ E, ∀ a : fieldAt w, a ≠ 0 → MeasurePreserving (fun z => a*z) (ν w) (ν w))
    (hexc : ∀ w ∈ E, BallConductor (F:=F) w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (I : Ideal (𝓞 F)) (hl : 1 ≤ (Ideal.absNorm I:ℝ)) (hu : (Ideal.absNorm I:ℝ) ≤ K)
    (cop : ∀ w : P, w.maximalIdeal.asIdeal ∈ S → ¬ w.maximalIdeal.asIdeal ∣ I)
    (n : V → ℕ) (hn : ∀ j, 3 ≤ n j) :
    let r := heckeExponents (S:=S) (K:=K) I
    let g := mixedAdeleTest E τ L r n
    let J := fun δ => ∫ p, g δ p ∂μ.prod η
    Integrable (g none) (μ.prod η) →
    Integrable (g (some 0)) (μ.prod η) →
    (∀ u : Fˣ, Integrable (g (some (u:F))) (μ.prod η)) →
    (∀ u : Fˣ, (∫ p, ‖g (some (u:F)) p‖ ∂μ.prod η) ≤
      mixedFiniteMass E ν τ L r u * mixedArchMass n u) →
    Summable (fun u : Fˣ => J (some (u:F))) ∧
    (∫ p in s ×ˢ t, mixedDomainChar τ p.2 * (∑' q : RationalPGL F,
      eulerTest n r E (originalTests E τ L)
        (mixedOrbitMatrix ι p.1 (mixedAdeleRep q).val p.2 (mixedDomainDelta E τ L))) ∂μ.prod η) =
      J none + J (some 0) + ∑' u : Fˣ, J (some (u:F)) := by
  intro r g J hi hw hr hm
  let d := fun w : P => if w ∈ E then localExponent (differentIdeal ℤ (𝓞 F)) w else 0
  have hd (w : P) : BallConductor (F:=F) w (τ w) (d w) := by
    by_cases h : w ∈ E
    · simpa only [d,if_pos h] using hexc w h
    simpa only [d,if_neg h] using hc w h
  have ha := conductor_add E τ d hd (fun w hw => if_neg hw) (mixedDomainChar τ) (fun _ => rfl)
  have hb := mixed_absolute_sum E ν τ mass hc L bad inv hexc I hl hu cop n hn
  have eq := mixed_domain_actual_test E τ L r n hc
  have h := mixed_domain_cells hs ht (mixedDomainChar τ) ha hp
    (eulerTest n r E (originalTests E τ L)) (mixedDomainDelta E τ L)
  simp only [eq] at h
  exact h hi hw hr _ hb hm

end QuadraticTwists.Hilbert.Hecke
