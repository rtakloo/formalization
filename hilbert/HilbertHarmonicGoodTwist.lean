import HilbertHarmonicGoodPointwise
import HilbertHarmonicDeterminantCharacter

/-! §22, line 5097. Quadratic twisting of the degree-one operator.
The determinant law holds on the entire projective shell, before
any level condition on the twisted vector is imposed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter
open scoped Classical
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar finitePGLHaar_isHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "m" => finitePGLHaar ℚ
local notation "Ω" => traceVolume (finitePGLHaar ℚ) ν
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) ν)
local notation "R" => traceRight (finitePGLHaar ℚ) ν
local notation "Q" => TraceQuotient ℚ
local notation "Λ" => MonoidHom.range (diagonalPGL ℚ)
local notation "G" => TraceGroup ℚ
local notation "P" => FinitePlace ℚ
local notation "A" => AdeleRing (𝓞 ℚ) ℚ
variable (w : P)
local notation "K" => fieldAt w
local notation "p" => harmonicRatNorm w
local notation "J" => (fun g => ((ttFiniteInsert w g,1) : TraceGroup ℚ))

theorem harmonic_good_det_degree (ψ : K →*₀ ℂ) (hs : ∀ x ≠ 0, ψ x ^ 2 = 1)
    (hu : ∀ x, ‖x‖ = 1 → ψ x = 1) (U : H ≃ₗᵢ[ℂ] H)
    (tr : ∀ (b : InvertibleAt w) (z : H),
      R (harmonicInsert w b) (U z) = ψ b.val.det • U (R (harmonicInsert w b) z))
    (z : H) :
    harmonicDegreeOne w ν (U z) = ψ (p:K) • U (harmonicDegreeOne w ν z) := by
  change harmonicDegreeOne w ν (U z) = ψ (p:K) • U.toLinearIsometry (harmonicDegreeOne w ν z)
  unfold harmonicDegreeOne
  rw [← U.toLinearIsometry.integral_comp_comm
    («μ»:=(sphericalHaar w).restrict (sphericalSet w 1))
    (fun y => R (J (pglAtHomeo w y)) z), ← integral_smul]
  apply setIntegral_congr_fun (spherical_set_open w 1).measurableSet
  rintro _ ⟨b,hb,rfl⟩
  have e := harmonic_shell_determinant w ψ hs hu (p:K)
    (harmonic_local_generator w) 1 b hb
  rw [pow_one] at e
  exact (tr b z).trans (by rw [e]; rfl)

theorem harmonic_good_global (χ : mellinClass ℚ →* ℂˣ)
    (hs : ∀ x, χ x ^ 2 = 1) (T : Finset P) (d : P → ℕ) (hd : ∀ j ∉ T, d j = 0)
    (fc : ∀ y : Aˣ, adjointRayIdele d y → χ (y : mellinClass ℚ) = 1) :
    ∃ (f : Q → ℂ) (U : H ≃ₗᵢ[ℂ] H) (ψ : ∀ j : P, fieldAt j →*₀ ℂ),
      Continuous f ∧ Function.Involutive U ∧ (∀ z, ∀ᵐ y ∂Ω, U z y = f y * z y) ∧
      (∀ y : Aˣ, f (leftProjection Λ (mellinRepresentative y)) =
        (χ (y : mellinClass ℚ)).val) ∧
      (∀ j : P, ∀ y : Aˣ, (∀ v, 0 < (mellinRealUnit v y).val) →
        (∀ i : P, i ≠ j → mellinFiniteUnit i y = 1) →
        ψ j (mellinFiniteUnit j y).val = (χ (y : mellinClass ℚ)).val) ∧
      ∀ j ∉ T, ∀ z, harmonicDegreeOne j ν (U z) =
        ψ j (harmonicRatNorm j:fieldAt j) • U (harmonicDegreeOne j ν z) := by
  obtain ⟨Ξ,ψ,hc,sqΞ,hdiag,ht,hi,hsψ,hu,he⟩ :=
    harmonic_determinant_character χ hs T d hd fc
  obtain ⟨f,U,hf,hl,hU,hm,tr,_⟩ := harmonic_automorphic_twist Λ
    ((finitePGLHaar ℚ).prod (Measure.pi ν)) Ξ hc sqΞ hdiag
  refine ⟨f,U,ψ,hf,hU,hm,fun y => (hl _).trans (ht y),he,?_⟩
  intro j hj
  apply harmonic_good_det_degree ν j (ψ j) (hsψ j) (hu j hj) U
  intro b z
  rw [← hi]
  exact tr _ _

theorem harmonic_good_remote {ι : Type} (S : Finset ι) (a : ι → G)
    (away : ∀ i ∈ S, (a i).1 w = 1) (c : ι → ℂ)
    (u : H) (b : ℂ) (eig : harmonicDegreeOne w ν u = b • u) :
    harmonicDegreeOne w ν (∑ i ∈ S, c i • R (a i) u) =
      b • ∑ i ∈ S, c i • R (a i) u := by
  obtain ⟨T,hT⟩ := harmonic_degree_operator w ν
  rw [← hT,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_smul,hT,harmonic_degree_external w ν (a i) (away i hi),eig,map_smul,smul_comm]

theorem harmonic_good_modified {ι : Type} (S : Finset ι) (a : ι → G)
    (away : ∀ i ∈ S, (a i).1 w = 1) (c : ι → ℂ)
    (z : H) (l ε : ℂ) (U : H ≃ₗᵢ[ℂ] H)
    (tw : ∀ t, harmonicDegreeOne w ν (U t) = ε • U (harmonicDegreeOne w ν t))
    (eig : harmonicDegreeOne w ν z = ((Real.sqrt p : ℂ)*l) • z)
    (M : Ideal (𝓞 ℚ)) (hM : M ≠ 0) (h : localExponent M w = 0) (n : ℕ)
    (v : KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) M)
    (modify : v.val = ∑ i ∈ S, c i • R (a i) (U z)) :
    let u : harmonicFiniteSmooth ν (fun _ => 2*n+1) :=
      ⟨v.val,harmonic_level_incl ν (fun _ => 2*n+1) M hM v.property⟩
    harmonicTranslateLaw (harmonicUpperAxis n (harmonicRealization ν (fun _ => 2*n+1) u))
      p ((p:ℂ)^(2*n+1)) (ε * ((p:ℂ)^n * (Real.sqrt p : ℂ) * l)) := by
  intro u
  rw [show ε * ((p:ℂ)^n * (Real.sqrt p : ℂ) * l) =
      (p:ℂ)^n * (Real.sqrt p : ℂ) * (ε*l) by ring]
  apply harmonic_good_realized ν w M hM n v h (ε*l)
  rw [modify]
  apply harmonic_good_remote ν w S a away c
  rw [tw,eig,map_smul,smul_smul]
  change (ε * ((Real.sqrt p : ℂ)*l)) • U z = ((Real.sqrt p : ℂ)*(ε*l)) • U z
  rw [mul_left_comm]

end QuadraticTwists.Hilbert.Hecke
