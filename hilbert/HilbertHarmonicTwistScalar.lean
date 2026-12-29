import HilbertHarmonicGaussScalar

/-! §30, lines 7031–7035. At good primes transport the original
tempered scalar directly along a fixed determinant twist. -/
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
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) ν)
local notation "R" => traceRight (finitePGLHaar ℚ) ν
local notation "P" => FinitePlace ℚ
variable (w : P)
local notation "K" => fieldAt w
local notation "r" => harmonicRatNorm w
local notation "L₀" => TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 ℚ)) w)

theorem harmonic_twist_tempered (e : ℤˣ) (U : H ≃ₗᵢ[ℂ] H)
    (tr : ∀ (b : InvertibleAt w) (z : H), R (harmonicInsert w b) (U z) =
      harmonicRatUnram w e b.val.det • U (R (harmonicInsert w b) z))
    (u : H) (hu : u ≠ 0) (fix : u ∈ harmonicUnitSpace w ν)
    (l : ℂ) (bd : ‖l‖ ≤ 2)
    (eig : harmonicDegreeOne w ν u = ((Real.sqrt r:ℂ)*l) • u) :
    let c := (Real.sqrt r:ℂ)*((e.val:ℂ)*l)
    U u ≠ 0 ∧ U u ∈ harmonicUnitSpace w ν ∧
    harmonicDegreeOne w ν (U u) = c • U u ∧ ‖c‖ / Real.sqrt r ≤ 2 := by
  intro c
  obtain ⟨sq,un,ev⟩ := harmonic_rat_unram w e
  refine ⟨(map_ne_zero_iff U U.injective).mpr hu,?_,?_,?_⟩
  · intro k hk
    rw [← kOneImage_zero,kOneImage_eq] at hk
    obtain ⟨b,hb,rfl⟩ := hk
    change levelRep w 0 b at hb
    have h : pglAtHomeo w (projAt w b) ∈ unitAt w := by
      rw [← kOneImage_zero,kOneImage_eq]
      exact ⟨b,hb,rfl⟩
    change R (harmonicInsert w b) (U u) = _
    rw [tr,un _ hb.1,one_smul]
    exact congrArg U (fix _ h)
  · have he := ev (r:K)⁻¹ (by rw [norm_inv,harmonic_local_generator,inv_inv])
    rw [map_inv₀,inv_eq_iff_eq_inv] at he
    have hi : (e.val:ℂ)⁻¹ = (e.val:ℂ) := by
      rcases Int.units_eq_one_or e with h|h <;> rw [h] <;> norm_num
    unfold c
    rw [harmonic_good_det_degree ν w _ sq un U tr u,he,hi,eig,map_smul,smul_smul,
      mul_left_comm]
  · have he : ‖(e.val:ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or e with h|h <;> rw [h] <;> norm_num
    have hr : 0 < Real.sqrt r := Real.sqrt_pos.mpr (by exact_mod_cast (harmonic_rat_prime w).pos)
    unfold c
    rw [norm_mul,norm_mul,he,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
      mul_div_cancel_left₀ _ hr.ne']
    exact bd

theorem harmonic_twist_scalar (e : ℤˣ) (U : H ≃ₗᵢ[ℂ] H)
    (tr : ∀ (b : InvertibleAt w) (z : H), R (harmonicInsert w b) (U z) =
      harmonicRatUnram w e b.val.det • U (R (harmonicInsert w b) z))
    (u : H) (hu : u ≠ 0) (fix : u ∈ harmonicUnitSpace w ν)
    (l : ℂ) (bd : ‖l‖ ≤ 2)
    (eig : harmonicDegreeOne w ν u = ((Real.sqrt r:ℂ)*l) • u)
    (T : Submodule ℂ H) (red : harmonicReducing ν T)
    (irr : ∀ Y, Y ≤ T → Y ≠ ⊥ → harmonicReducing ν Y → Y = T)
    (base : U u ∈ T)
    (L : L₀) (M : MixedFamily w L) (coverage : harmonicCircleCoverage w L M) :
    harmonicMixedOccurrence w ν T ∧
    ∀ t ∈ T, t ∈ harmonicUnitSpace w ν → harmonicDegreeOne w ν t =
      ((Real.sqrt r:ℂ)*((e.val:ℂ)*l)) • t := by
  obtain ⟨ne,sph,he,hb⟩ := harmonic_twist_tempered ν w e U tr u hu fix l bd eig
  obtain ⟨_,σ,_,_,hs,_,eq⟩ := harmonic_degree_match w ν L M coverage (U u) sph ne _ he hb
  rw [eq] at he ⊢
  obtain ⟨hit,all⟩ := harmonic_cartan_occurrence w ν L M σ hs T (U u) base ne sph he
  exact ⟨hit,all red.1 red.2 (fun Y h hn hc hi => irr Y h hn ⟨hc,hi⟩)⟩


local notation "W" => harmonicRatPlace

/-- The good-prime hypotheses of the pattern theorem for any one prescribed
multiplier with the unramified determinant action. No assumption on the
dimension of either level space or the twisted spectrum is required. -/
theorem harmonic_twist_good {D : ℤ} (hD : rationalFundamental D)
    (U : H ≃ₗᵢ[ℂ] H)
    (tr : ∀ (v : P) (hv : ¬ (harmonicRatNorm v:ℤ) ∣ D)
      (b : InvertibleAt v) (z : H), R (harmonicInsert v b) (U z) =
        harmonicRatUnram v (harmonic_rat_unit D hD v hv).unit b.val.det •
          U (R (harmonicInsert v b) z))
    (Nlev n : ℕ) (A : Ideal (𝓞 ℚ))
    (u : KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) A) (hu : u ≠ 0)
    (l : ℕ → ℂ)
    (orig : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev → localExponent A (W p) = 0 ∧
      harmonicDegreeOne (W p) ν u.val = ((Real.sqrt p:ℂ)*l p) • u.val)
    (bound : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev → ¬ p ∣ D.natAbs → ‖l p‖ ≤ 2)
    (N : Ideal (𝓞 ℚ))
    (away : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev → ¬ p ∣ D.natAbs → localExponent N (W p) = 0)
    (T : Submodule ℂ H) (red : harmonicReducing ν T)
    (irr : ∀ Y, Y ≤ T → Y ≠ ⊥ → harmonicReducing ν Y → Y = T)
    (base : U u.val ∈ T)
    (v : KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) N) (mem : v.val ∈ T)
    (L : ∀ a : P, TracePlace a (mixedTraceChar a) (localExponent (differentIdeal ℤ (𝓞 ℚ)) a))
    (M : ∀ a, MixedFamily a (L a))
    (coverage : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev → ¬ p ∣ D.natAbs →
      harmonicCircleCoverage (W p) (L (W p)) (M (W p))) :
    ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev →
      localExponent A (W p) = 0 ∧
      harmonicDegreeOne (W p) ν u.val = ((Real.sqrt p:ℂ)*l p) • u.val ∧
      (¬ p ∣ D.natAbs → localExponent N (W p) = 0 ∧
        harmonicDegreeOne (W p) ν v.val =
          ((Real.sqrt p:ℂ)*((rationalKronecker D p:ℂ)*l p)) • v.val) := by
  intro p pr hp
  obtain ⟨lev,e⟩ := orig p pr hp
  refine ⟨lev,e,fun hd => ⟨away p pr hp hd,?_⟩⟩
  have he := (harmonic_rat_place p pr).2
  have hw : ¬ (harmonicRatNorm (W p):ℤ) ∣ D := by
    rw [he]
    exact fun h => hd (by simpa using Int.natAbs_dvd_natAbs.mpr h)
  have hn : u.val ≠ 0 := fun h => hu (Subtype.ext h)
  have h := (harmonic_twist_scalar ν (W p) _ U (tr _ hw) u.val hn
    (harmonic_gauss_level_fixed ν _ n A u lev) (l p) (bound p pr hp hd) (by rwa [he])
    T red irr base (L _) (M _) (coverage p pr hp hd)).2 v.val mem
      (harmonic_gauss_level_fixed ν _ n N v (away p pr hp hd))
  rw [IsUnit.unit_spec,he] at h
  exact h

end QuadraticTwists.Hilbert.Hecke
