import Manin.UnitaryActualVolume
import Manin.PeyreTests
import Manin.VolumeTransport

/-! §§2–3, v1 lines 1170–1188, 1197–1209 and 1574–1588. For (H) and
(G), compare the conductor-level limit with the Peyre integral of a
finite product test. The geometric presentation, purity criterion, local
laws and Artin identities are inputs. The comparison uses both local
normalizations of the same raw integral, including when it is zero. -/

namespace Manin

open MeasureTheory NumberField IsDedekindDomain Filter Topology Asymptotics
open scoped Classical NNReal nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]
    {S : Finset (HeightOneSpectrum (𝓞 F))} {V : ℕ → HeightOneSpectrum (𝓞 F)}
    {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] (K : I → Type)
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] [∀ i, Algebra F (K i)]
    {J : Finset I} (χ : ∀ i : J, NarrowIdele (K i.val) →* ℂ)
    (hV : Function.Injective V) (hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v)
    {X : ℕ → Type} [∀ n, MeasurableSpace (X n)]
    {μ : ∀ n, Measure (X n)} [∀ n, IsFiniteMeasure (μ n)] {R : ∀ n, Set (X n)}
    {ε : ℝ} {u : ∀ n, X n → I → ℝ} {ξ : ∀ n, X n → ℂ}
    {Z : (↥S ⊕ T) → Type*} [∀ s, MeasurableSpace (Z s)]
    {ν : ∀ s, Measure (Z s)} [∀ s, IsFiniteMeasure (ν s)]
    {v : ∀ s, Z s → I → ℝ} {φ η : ∀ s, Z s → ℂ} {C : (↥S ⊕ T) → ℝ}
    (hp : ∀ n, μ n (R n) ≠ 0) (hR : ∀ n, MeasurableSet (R n)) (hε : 0 < ε)
    (ha : (fun n ↦ (μ n).real (R n) - 1) =O[atTop] (fun n ↦ placeNorm V n ^ (-(1 + ε))))
    (hu : ∀ n, Measurable (u n)) (hn : ∀ n x, 0 ≤ u n x)
    (h0 : ∀ n, ∀ x ∈ R n, u n x = 0) (hv : ∀ s, Measurable (v s))
    (hg : ∀ i, NarrowGRS (primeModulus (K i) S))
    (he₀ : LocalEstimate (placeNorm V) ε (fun i ↦ fieldRow (K i) hcov) μ u (fun _ _ ↦ 1))

include hu hn h0 hv hg he₀ in
/-- The global measure carries the scalar `c = ρ_PU`. The unramified
alternative uses the local integrals on the compactification and the
residue `pX = ρ_PX`. In the ramified alternative there is no need for
a phase extension to the compactification. -/
theorem unitary_actual_volume_peyre (n : J → ℕ)
    (hχ : ∀ i x, ‖χ i x‖ = 1)
    (hc : ∀ i, UnitaryActualNarrowResult S V
      ((primeModulus (K i.val) S) ^ n i * primeModulus (K i.val) S) (χ i))
    (hm : ∀ k, Measurable (ξ k)) (hξ : ∀ k x, ‖ξ k x‖ = 1)
    (h1 : ∀ k, ∀ x ∈ R k, ξ k x = 1)
    (hw : ∀ s, Measurable (fun x ↦ φ s x * η s x))
    (hη : ∀ s x, ‖η s x‖ = 1) (hφ : ∀ s x, ‖φ s x‖ ≤ C s)
    (ht : ∀ (e : ∀ i : J, Ideal (𝓞 (K i.val)) → ℕ)
      (hq : ∀ i, ((primeModulus (K i.val) S) ^ n i * primeModulus (K i.val) S).val =
        ∏ P ∈ unitaryActualPrimes (K i.val) S, P ^ e i P)
      (he : ∀ i : J, ∀ P ∈ unitaryActualPrimes (K i.val) S, 0 < e i P),
      LocalEstimate (placeNorm V) ε
        (unitaryInactiveRow (K := fun i : J ↦ K i.val) hq he hcov χ) μ u ξ)
    {Y : Type*} [MeasurableSpace Y] {νY : Measure Y} {uY : Y → I → ℝ}
    {φY eY : Y → ℂ} {p : ↥(restrictedSpace R) × (∀ s, Z s) → Y} {c : ℝ≥0}
    (hπ : Measurable p)
    (hνY : νY = c • ((restrictedMeasure hp hR (summable_prime_reference_errors hV hε ha)).prod
      (Measure.pi ν)).map p)
    (huY : Measurable uY)
    (hheight : uY ∘ p = fun y ↦ (∑' k, u k (y.1.val k)) + ∑ s, v s (y.2 s))
    (hf : Measurable (fun y ↦ φY y * eY y))
    (hweight : (fun y ↦ φY y * eY y) ∘ p = fun y ↦
      (∏' k, ξ k (y.1.val k)) * ∏ s, φ s (y.2 s) * η s (y.2 s))
    {unramified : Prop} (hpurity : unramified ↔ J = Finset.univ ∧ ∀ i, χ i = 1)
    {Ω : Type} (places : ((↥S ⊕ T) ⊕ ℕ) ≃ Ω) {lU lX raw : Ω → ℂ}
    (hX : ∀ i, lX (places i) = lU (places i) * boundaryZeta (V := V) K i)
    (hraw : unramified → ∀ i, Sum.elim (fun s ↦ ∫ x, φ s x * η s x ∂ν s)
      (fun k ↦ ∫ x, ξ k x ∂μ k) i = (lU (places i))⁻¹ * raw (places i))
    {B : Ω → Type*} [∀ w, MeasurableSpace (B w)]
    {ω : ∀ w, Measure (B w)} [∀ w, IsFiniteMeasure (ω w)] (hω : ∀ w, ω w ≠ 0)
    {D : Type*} [MeasurableSpace D] {r : (∀ w, B w) → D} {pX M : ℝ≥0}
    {φD eD : D → ℂ} {s : Finset Ω} {test : ∀ w, B w → ℂ}
    (hpX : (pX : ℝ) = (c : ℝ) * ∏ i, fullZetaResidue (K i))
    (hr : Measurable r) (hM : HasProd (fun w ↦ (ω w).real Set.univ) (M : ℝ))
    (hD : unramified → Measurable (fun z ↦ φD z * eD z))
    (htest : unramified → ∀ w ∈ s, Measurable (test w))
    (hs : unramified → ∀ w ∉ s, ∀ x, test w x = 1)
    (hcoord : unramified → ∀ x, φD (r x) * eD (r x) = ∏ w ∈ s, test w (x w))
    (hlocal : unramified → ∀ w, (∫ x, test w x ∂ω w) = (lX w)⁻¹ * raw w) :
    VolumeBoxBound νY uY ∧
    (unramified → HasProd (fun w ↦ ∫ x, test w x ∂ω w) (∏' w, ∫ x, test w x ∂ω w)) ∧
    ∀ ψ : (I → ℝ) → ℂ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun t ↦ ∫ y, (φY y * eY y) * ψ (uY y - t) ∂νY) atTop
        (𝓝 (if unramified then
          (∫ z, φD z * eD z ∂peyreMeasure pX M r hω) * ∫ x, ψ x else 0)) := by
  obtain ⟨hbox, e, hq, he, hres, hlimit⟩ :=
    unitary_actual_volume_at_conductor (ν := ν) K hV hcov χ hp hR hε ha hu hn h0 hv
      hg he₀ n hχ hc hm hξ h1 hw hη hφ
  obtain ⟨hprod, hl⟩ := hlimit (ht e hq he)
  refine ⟨volumeBoxBound_transport hπ hνY huY hheight hbox, ?_, fun ψ hψ hk ↦ ?_⟩
  · intro h
    have heq := normalizedFactor_eq_artin K places hX (hraw h) (hlocal h)
    exact hasProd_artin_factors K places heq (hprod (hpurity.mp h))
  · have htrans := tendsto_volume_transport hπ hνY huY hheight hf hweight hψ (hl ψ hψ hk)
    by_cases h : unramified
    · have htriv := hpurity.mp h
      have hresidue : (∏ i : J, ((rayResidue
          ((primeModulus (K i.val) S) ^ n i * primeModulus (K i.val) S)
          (fullZetaResidue (K i.val)) / ∏ v ∈ S, (extensionZeta (K i.val) v)⁻¹ : ℝ) : ℂ)) =
          ∏ i, (fullZetaResidue (K i) : ℂ) := by
        calc
          _ = ∏ i : J, (fullZetaResidue (K i.val) : ℂ) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            have hpos : 0 < ∏ v ∈ S, (extensionZeta (K i.val) v)⁻¹ :=
              Finset.prod_pos fun v _ ↦ inv_pos.mpr (extensionZeta_pos (K i.val) v)
            rw [hres i, mul_div_cancel_right₀ _ hpos.ne']
          _ = ∏ i ∈ J, (fullZetaResidue (K i) : ℂ) :=
            (Finset.prod_subtype J (fun _ ↦ Iff.rfl)
              (fun i ↦ (fullZetaResidue (K i) : ℂ))).symm
          _ = _ := by rw [htriv.1]
      have heq := normalizedFactor_eq_artin K places hX (hraw h) (hlocal h)
      rw [if_pos htriv, hresidue, artin_main_term K places hpX heq] at htrans
      rw [if_pos h, peyre_test_integral hω pX hr (hD h) hM (htest h) (hs h) (hcoord h)]
      exact htrans
    · have hfalse : ¬ (J = Finset.univ ∧ ∀ i, χ i = 1) := fun ht' ↦ h (hpurity.mpr ht')
      simpa only [if_neg h, if_neg hfalse, mul_zero] using htrans

end Manin
