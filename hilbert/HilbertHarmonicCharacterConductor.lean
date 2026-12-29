import HilbertHarmonicDualLevels
import HilbertAdjointCharConductor
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
variable (χ : (fieldAt w)ˣ →* ℂ) (sq : ∀ x, χ x ^ 2 = 1) (hc : Continuous χ)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)

/-- For continuous quadratic local characters the infimum below is attained. -/
def harmonicCharacterConductor : ℕ :=
  sInf {n : ℕ | ∀ u, adjointRayUnit w n u → χ u = 1}

include sq hc in
theorem harmonic_character_finite_depth :
    ∃ n : ℕ, ∀ u, adjointRayUnit w n u → χ u = 1 := by
  have hq : 1 < q := by exact_mod_cast one_lt_absNorm w.maximalIdeal
  have h := (IsLocallyConstant.iff_eventually_eq _).mp (harmonic_sign_lc χ hc sq) 1
  rw [map_one] at h
  have hm : ∀ᶠ x : K in 𝓝 1, ∀ u : Kˣ, u.val = x → χ u = 1 := by
    rw [← Units.val_one (α:=K),← (IsOpenUnits.isOpenEmbedding_unitsVal (M:=K)).map_nhds_eq,
      Filter.eventually_map]
    filter_upwards [h] with u hu v hv
    exact (congrArg χ (Units.ext hv)).trans hu
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp hm
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr (zero_le_one.trans hq.le)) (inv_lt_one_of_one_lt₀ hq)
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact ⟨n,fun u hu => hb (by rw [dist_eq_norm]; exact hu.2.trans_lt hn) u rfl⟩

include sq hc in
theorem harmonic_character_le (m : ℕ) :
    harmonicCharacterConductor w χ ≤ m ↔ ∀ u, adjointRayUnit w m u → χ u = 1 := by
  have hq : 1 < q := by exact_mod_cast one_lt_absNorm w.maximalIdeal
  have he : ∀ u, adjointRayUnit w (harmonicCharacterConductor w χ) u → χ u = 1 :=
    Nat.sInf_mem (s := {n : ℕ | ∀ u, adjointRayUnit w n u → χ u = 1})
      (harmonic_character_finite_depth w χ sq hc)
  refine ⟨fun h u hu => he u ⟨hu.1,hu.2.trans ?_⟩,fun h => Nat.sInf_le h⟩
  exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hq.le) h

include sq hc in
theorem harmonic_character_zero :
    harmonicCharacterConductor w χ = 0 ↔ ∀ u : Kˣ, ‖u.val‖ = 1 → χ u = 1 := by
  rw [← Nat.le_zero, harmonic_character_le w χ sq hc]
  refine ⟨fun h u hu => h u ⟨hu,?_⟩,fun h u hu => h u hu.1⟩
  simpa [hu,sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max u.val (-1)

include sq hc in
theorem harmonic_character_exact {m : ℕ} (hm : 0 < m) :
    harmonicCharacterConductor w χ = m ↔
      (∀ u, adjointRayUnit w m u → χ u = 1) ∧
      ∃ u, adjointRayUnit w (m-1) u ∧ χ u = -1 := by
  rw [← harmonic_character_le w χ sq hc]
  constructor
  · intro he
    have hn : ¬ ∀ u, adjointRayUnit w (m-1) u → χ u = 1 := by
      rw [← harmonic_character_le w χ sq hc]
      omega
    obtain ⟨u,hu,h⟩ := by simpa only [not_forall, Classical.not_imp] using hn
    exact ⟨he.le,u,hu,(sq_eq_one_iff.mp (sq u)).resolve_left h⟩
  · rintro ⟨he,u,hu,h⟩
    by_contra hn
    have h1 := (harmonic_character_le w χ sq hc (m-1)).mp (by omega) u hu
    rw [h] at h1
    norm_num at h1

include sq hc in
theorem harmonic_character_adjoint [IsTotallyReal F] :
    harmonicCharacterConductor w χ = adjointCharConductor w χ.toHomUnits := by
  have he (m : ℕ) : harmonicCharacterConductor w χ ≤ m ↔
      ∀ u, adjointRayUnit w m u → χ.toHomUnits u = 1 := by
    rw [harmonic_character_le w χ sq hc]
    exact ⟨fun h u hu => Units.ext (h u hu),fun h u hu => congrArg Units.val (h u hu)⟩
  have hn : ∃ m, ∀ u, adjointRayUnit w m u → χ.toHomUnits u = 1 :=
    ⟨_,(he _).mp le_rfl⟩
  rw [adjointCharConductor,dif_pos hn]
  exact le_antisymm ((he _).mpr (Nat.find_spec hn)) (Nat.find_min' hn ((he _).mp le_rfl))

variable (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (label : L.D.Ω → LocalLabel)
    (bls : ∀ m : ℕ, 0 < m → (∀ u, adjointRayUnit w m u → χ u = 1) →
      (∃ u, adjointRayUnit w (m-1) u ∧ χ u = -1) →
      ∀ σ π, ∀ U : L.D.X σ ≃ₗᵢ[ℂ] L.D.X π,
        (∀ g z, L.D.ρ π (originalEquiv w L g) (U z) =
          harmonicLocalDet χ sq g • U (L.D.ρ σ (originalEquiv w L g) z)) →
        (label π).1 ≤ max (label σ).1 (2*m))

local notation "r₀" => harmonicCharacterConductor w χ

/- Booker–Lee–Strömbergsson Lemma 1.4 (1.1) is needed only at the
positive exponent detected by the last nontrivial filtration layer. -/
include hc bls in
theorem harmonic_character_bound :
    (∀ u : Kˣ, ‖u.val‖ = 1 → χ u = 1) ∨
      (0 < r₀ ∧ ∀ σ π, ∀ U : L.D.X σ ≃ₗᵢ[ℂ] L.D.X π,
        (∀ g z, L.D.ρ π (originalEquiv w L g) (U z) =
          harmonicLocalDet χ sq g • U (L.D.ρ σ (originalEquiv w L g) z)) →
        (label π).1 ≤ max (label σ).1 (2*r₀)) := by
  rcases Nat.eq_zero_or_pos r₀ with h|h
  · exact .inl ((harmonic_character_zero w χ sq hc).mp h)
  obtain ⟨hu,hv⟩ := (harmonic_character_exact w χ sq hc h).mp rfl
  exact .inr ⟨h,bls _ h hu hv⟩

include hc bls in
theorem harmonic_character_cutoff (A : MixedFamily w L) (ha : A.label = label)
    (σ π : L.D.Ω) (U : L.D.X σ ≃ₗᵢ[ℂ] L.D.X π)
    (tw : ∀ g z, L.D.ρ π (originalEquiv w L g) (U z) =
      harmonicLocalDet χ sq g • U (L.D.ρ σ (originalEquiv w L g) z)) :
    max (label π).1 (2*r₀) = max (label σ).1 (2*r₀) ∧
    ∀ c : ℕ, (label σ).1 = c ∨ (label π).1 = c →
      max (label σ).1 (label π).1 ≤ max 2 (c + 2*r₀) := by
  have he : max (label π).1 (2*r₀) = max (label σ).1 (2*r₀) := by
    rcases harmonic_character_bound w χ sq hc L label bls with hu|⟨_,hb⟩
    · rw [← ha,(harmonic_unramified_projective w L A σ π U χ sq hu tw).1]
    have rev (g z) : L.D.ρ σ (originalEquiv w L g) (U.symm z) =
        harmonicLocalDet χ sq g • U.symm (L.D.ρ π (originalEquiv w L g) z) := by
      apply U.injective
      rw [map_smul,U.apply_symm_apply,← U.apply_symm_apply z,tw,smul_smul,
        ← pow_two,harmonic_local_square,one_smul,U.symm_apply_apply]
    have h₁ := hb σ π U tw
    have h₂ := hb π σ U.symm rev
    omega
  exact ⟨he,fun c h => by omega⟩

include hc bls in
theorem harmonic_character_tests
    (D : HarmonicDualData w L label)
    (irr : ∀ σ, harmonicHilbertIrred L.D σ)
    (sep : ∀ σ π, ∀ U : L.D.X σ ≃ₗᵢ[ℂ] L.D.X π,
      (∀ g v, L.D.ρ π g (U v) = U (L.D.ρ σ g v)) → σ = π)
    (exh : harmonicExhaustiveTemperedDual w L)
    (fell : ∀ σ, harmonicFell L.D σ) :
    ∃ (t : L.D.Ω → L.D.Ω) (V : ∀ σ, L.D.X σ ≃ₗᵢ[ℂ] L.D.X (t σ)),
      Function.Involutive t ∧
      (∀ σ g z, L.D.ρ (t σ) (originalEquiv w L g) (V σ z) =
        harmonicLocalDet χ sq g • V σ (L.D.ρ σ (originalEquiv w L g) z)) ∧
      (∀ σ, max (label (t σ)).1 (2*r₀) = max (label σ).1 (2*r₀)) ∧
      ∀ c : ℕ, ∃ B : SpectralTest L.D L.h,
        (∀ σ, B.A σ = if (label σ).1 ≤ max 2 (c + 2*r₀) then 1 else 0) ∧
        ∀ J : JointLabel → Prop, (∀ p, J p → p.1.1 = c ∨ p.2.1 = c) →
          (∀ σ, J (twistPair label t σ) → B.A σ = 1 ∧ B.A (t σ) = 1) ∧
          (∀ δ : ℝ, 0 < δ → localTestConclusion L.D label L.h t r₀ c J δ) ∧
          ((∃ σ, J (twistPair label t σ)) ↔
            0 < L.pl.real {σ | J (twistPair label t σ)}) := by
  obtain ⟨t,V,inv,act,_,cut,_,tests⟩ := harmonic_dual_tests w L label D irr χ sq sep
    hc exh fell r₀ (harmonic_character_bound w χ sq hc L label bls)
  obtain ⟨A,hA,_⟩ := harmonic_assemble_dual w L label D irr
  have pair (σ) := harmonic_character_cutoff w χ sq hc L label bls A hA σ (t σ) (V σ) (act σ)
  refine ⟨t,V,inv,act,fun σ => (pair σ).1,fun c => ?_⟩
  obtain ⟨B,hB⟩ := cut (max 2 (c + 2*r₀)) (le_max_left _ _)
  refine ⟨B,hB,fun J fixed => ⟨?_,tests c J fixed⟩⟩
  intro σ h
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ((pair σ).2 c (fixed _ h))
  rw [hB,hB,if_pos h₁,if_pos h₂]
  exact ⟨rfl,rfl⟩

end QuadraticTwists.Hilbert.Hecke
