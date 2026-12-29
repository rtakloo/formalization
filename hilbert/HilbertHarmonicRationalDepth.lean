import HilbertHarmonicRationalAction
import HilbertHarmonicCharacterConductor

/-! §22, lines 5100–5107. Compare the completed unit filtration with
reduction modulo pⁿ, including the dyadic characters. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000
attribute [local instance] localMeas localBorel localProper hHaar adelicMeas adelicBorel
  realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable trace_product_haar trace_product_right
local notation "P" => FinitePlace ℚ
local notation "W" => harmonicRatPlace
variable {D : ℤ} (hD : rationalFundamental D) {p : ℕ} [Fact p.Prime]
local notation "K" => fieldAt (W p)
local notation "E" => Exists.choose (harmonic_completion (p:=p))

theorem harmonic_padic_ray_iff (n : ℕ) (x : Kˣ) (u : ℤ_[p]ˣ)
    (hu : E x.val = (u.val : ℚ_[p])) :
    adjointRayUnit (W p) n x ↔ PadicInt.toZModPow n u.val = 1 := by
  have he (z : K) : ‖E z‖ = ‖z‖ := (harmonic_completion (p:=p)).choose_spec z
  have hx : ‖x.val‖ = 1 := by rw [← he,hu]; exact PadicInt.norm_units u
  have h := PadicInt.norm_le_pow_iff_mem_span_pow (u.val-1) n
  rw [← PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,map_one,sub_eq_zero] at h
  have hp := (harmonic_rat_place p (Fact.out : p.Prime)).2
  unfold harmonicRatNorm at hp
  unfold adjointRayUnit
  rw [and_iff_right hx, hp, ← h]
  change ‖x.val-1‖ ≤ ((p:ℝ)⁻¹)^n ↔ ‖(u.val:ℚ_[p])-1‖ ≤ (p:ℝ)^(-(n:ℤ))
  rw [← hu,← map_one (E),← map_sub,he,zpow_neg,zpow_natCast,inv_pow]

theorem harmonic_ramified_ray (hp : p ∈ D.natAbs.primeFactors) (ψ : K →*₀ ℂ)
    (he : ∀ x, ψ x = harmonicPadicChar hD hp (E x)) (n : ℕ) :
    (∀ x, adjointRayUnit (W p) n x → ψ x.val = 1) ↔ rationalExponent D p ≤ n := by
  rw [← harmonic_padic_conductor hD hp n]
  constructor
  · intro h u hu
    obtain ⟨a,ha⟩ := (harmonic_completion_bijective (p:=p)).2.2 (u.val:ℚ_[p])
    have hn : a ≠ 0 := by
      intro hz
      rw [hz,map_zero] at ha
      exact (PadicInt.coe_ne_zero.mpr u.ne_zero) ha.symm
    let x := Units.mk0 a hn
    have hh := h x ((harmonic_padic_ray_iff n x u ha).mpr hu)
    change ψ a = 1 at hh
    rwa [he,ha] at hh
  intro h x hx
  let u := PadicInt.mkUnits (((harmonic_completion (p:=p)).choose_spec x.val).trans hx.1)
  rw [he]
  exact h u ((harmonic_padic_ray_iff n x u rfl).mp hx)

theorem harmonic_ramified_depth (hp : p ∈ D.natAbs.primeFactors) (ψ : K →*₀ ℂ)
    (he : ∀ x, ψ x = harmonicPadicChar hD hp (E x)) :
    let χ := ψ.toMonoidHom.comp (Units.coeHom K)
    Continuous χ ∧ (∀ x, χ x ^ 2 = 1) ∧
      harmonicCharacterConductor (W p) χ = rationalExponent D p := by
  intro χ
  have hc : Continuous χ := harmonic_ray_cont (W p) (rationalExponent D p) χ
    ((harmonic_ramified_ray hD hp ψ he _).mpr le_rfl)
  have sq (x : Kˣ) : χ x ^ 2 = 1 := by
    change ψ x.val ^ 2 = 1
    rw [he]
    exact harmonic_padic_sq hD hp _ ((map_ne_zero _).mpr x.ne_zero)
  refine ⟨hc,sq,le_antisymm ?_ ?_⟩
  · exact (harmonic_character_le _ _ sq hc _).mpr ((harmonic_ramified_ray hD hp ψ he _).mpr le_rfl)
  exact (harmonic_ramified_ray hD hp ψ he _).mp ((harmonic_character_le _ _ sq hc _).mp le_rfl)

local notation "A" => AdeleRing (𝓞 ℚ) ℚ

theorem harmonic_rational_depths (j : InfinitePlace ℚ) (hd : rationalFundamental D) :
    ∃ (Ξ : TraceGroup ℚ →* ℂ) (ψ : ∀ v : P, fieldAt v →*₀ ℂ),
      Continuous Ξ ∧ (∀ x, Ξ x ^ 2 = 1) ∧
      (∀ x ∈ (diagonalPGL ℚ).range, Ξ x = 1) ∧
      (∀ y : Aˣ, Ξ (mellinRepresentative y) = (harmonicIdeleClass hd j (y:mellinClass ℚ)).val) ∧
      (∀ v m, Ξ (harmonicInsert v m) = ψ v m.val.det) ∧
      (∀ v (h : ¬ (harmonicRatNorm v:ℤ) ∣ D),
        ψ v = harmonicRatUnram v (harmonic_rat_unit D hd v h).unit) ∧
      (∀ r : D.natAbs.primeFactors,
        letI : Fact r.val.Prime := ⟨Nat.prime_of_mem_primeFactors r.property⟩
        ∀ x, ψ (W r.val) x = harmonicPadicChar hd r.property
          ((harmonic_completion (p:=r.val)).choose x)) ∧
      ∀ v, let χ : (fieldAt v)ˣ →* ℂ := (ψ v).toMonoidHom.comp (Units.coeHom _)
           Continuous χ ∧ (∀ x, χ x ^ 2 = 1) ∧
             harmonicCharacterConductor v χ = harmonicRay D v := by
  obtain ⟨Ξ,ψ,hc,hs,hΓ,he,_,ins,unram,ram,_⟩ := harmonic_rational_components hd j
  refine ⟨Ξ,ψ,hc,hs,hΓ,he,ins,unram,ram,?_⟩
  intro v
  by_cases h : harmonicRatNorm v ∈ D.natAbs.primeFactors
  · suffices ∀ k ∈ D.natAbs.primeFactors,
        let χ : (fieldAt (W k))ˣ →* ℂ := (ψ (W k)).toMonoidHom.comp (Units.coeHom _)
        Continuous χ ∧ (∀ x, χ x ^ 2 = 1) ∧
          harmonicCharacterConductor (W k) χ = harmonicRay D (W k) by
      have d := this _ h
      rw [harmonic_rat_inverse] at d
      exact d
    intro k hk
    letI : Fact k.Prime := ⟨Nat.prime_of_mem_primeFactors hk⟩
    have d := harmonic_ramified_depth hd hk (ψ (W k)) (ram ⟨k,hk⟩)
    simpa only [harmonicRay,(harmonic_rat_place k (Fact.out : k.Prime)).2,if_pos hk] using d
  have hn : D.natAbs ≠ 0 := by
    rcases hd with h|⟨d,rfl,h,_⟩ <;> omega
  have nd : ¬ (harmonicRatNorm v:ℤ) ∣ D := fun a => h (Nat.mem_primeFactors.mpr
    ⟨harmonic_rat_prime v,by simpa using Int.natAbs_dvd_natAbs.mpr a,hn⟩)
  let χ := (ψ v).toMonoidHom.comp (Units.coeHom _)
  have sq (x : (fieldAt v)ˣ) : χ x ^ 2 = 1 := by
    change ψ v x.val ^ 2 = 1
    rw [unram v nd]
    exact (harmonic_rat_unram v _).1 _ x.ne_zero
  have unit (x : (fieldAt v)ˣ) (hx : ‖x.val‖ = 1) : χ x = 1 := by
    change ψ v x.val = 1
    rw [unram v nd]
    exact (harmonic_rat_unram v _).2.1 _ hx
  have ct := harmonic_ray_cont v 0 χ (fun x hx => unit x hx.1)
  exact ⟨ct,sq,((harmonic_character_zero v χ sq ct).mpr unit).trans (if_neg h).symm⟩

end QuadraticTwists.Hilbert.Hecke

