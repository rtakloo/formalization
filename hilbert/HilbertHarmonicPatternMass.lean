import HilbertHarmonicJointPositive
import HilbertHarmonicRationalDepth
import HilbertHarmonicSchmidtTests

/-! §§22 and 30, lines 5100–5112 and 7030–7035. One rational character
and one family of dual involutions for every residual sign pattern. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Finset
open scoped Classical
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 500000
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel adelicMeas adelicBorel
  realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable trace_product_haar trace_product_right
local notation "P" => FinitePlace ℚ
local notation "W" => harmonicRatPlace
section
variable (w : P) (L : TracePlace w (mixedTraceChar w)
    (localExponent (differentIdeal ℤ (𝓞 ℚ)) w))
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "M" => ambientKirillov w L.D L.ψ L.P L.h L.H
local notation "S" => ambientRealization w L.D L.ψ L.P L.h L.H
local notation "u₀" => harmonicInverseUniformizer w

/-- Schmidt's newvector hypotheses and the bound of Booker–Lee–Strömbergsson
for characters of positive conductor, in the coordinates of WW-F802. -/
structure HarmonicPatternLocal where
  label : L.D.Ω → LocalLabel
  irr : ∀ i, harmonicHilbertIrred L.D i
  v : ∀ i, L.D.X i
  a : L.D.Ω → ℤ → ℂ
  base : ∀ i, ∀ n : ℤ, ∀ᵐ y ∂L.P.ν, ‖y‖ = q ^ (-n) → L.P.W i (v i) y = a i n
  neg : ∀ i, ∀ n < 0, a i n = 0
  unram : ∀ i, (label i).1 = 0 → ∃ α β : ℂ, ‖α‖ = 1 ∧ α*β = 1 ∧
      ∀ n : ℕ, a i n = satakeValue q α β n
  special : ∀ i, (label i).1 = 1 → ∃ δ : ℂ, δ^2 = 1 ∧
      ∀ n : ℕ, a i n = (δ / (q:ℂ)) ^ n
  deep : ∀ i, 2 ≤ (label i).1 → ∀ n : ℤ, a i n = if n = 0 then 1 else 0
  fix : ∀ i m, levelRep w (label i).1 m →
      L.D.ρ i (realizedRep w M S m) (v i) = v i
  eig : ∀ i, L.D.ρ i (frickeAt w M S (u₀).val (u₀).ne_zero (label i).1) (v i) =
      (labelSign (label i).2:ℂ) • v i
  finite : ∀ r i, FiniteDimensional ℂ (invariantSpace L.D (harmonicDualLevel w L r) i)
  dim : ∀ r i, Module.finrank ℂ (invariantSpace L.D (harmonicDualLevel w L r) i) =
      r+1-(label i).1
  sep : ∀ σ π, ∀ U : L.D.X σ ≃ₗᵢ[ℂ] L.D.X π,
      (∀ g z, L.D.ρ π g (U z) = U (L.D.ρ σ g z)) → σ = π
  exh : harmonicExhaustiveTemperedDual w L
  fell : ∀ σ, harmonicFell L.D σ
  bls : ∀ (χ : (fieldAt w)ˣ →* ℂ) (sq : ∀ x, χ x ^ 2 = 1), Continuous χ →
    ∀ m : ℕ, 0 < m → (∀ u, adjointRayUnit w m u → χ u = 1) →
      (∃ u, adjointRayUnit w (m-1) u ∧ χ u = -1) →
      ∀ σ π, ∀ U : L.D.X σ ≃ₗᵢ[ℂ] L.D.X π,
        (∀ g z, L.D.ρ π (originalEquiv w L g) (U z) =
          harmonicLocalDet χ sq g • U (L.D.ρ σ (originalEquiv w L g) z)) →
        (label π).1 ≤ max (label σ).1 (2*m)

theorem harmonic_pattern_local (B : HarmonicPatternLocal w L)
    (χ : (fieldAt w)ˣ →* ℂ) (sq : ∀ x, χ x ^ 2 = 1) (hc : Continuous χ)
    (r : ℕ) (hr : harmonicCharacterConductor w χ = r) :
    ∃ (A : MixedFamily w L) (t : L.D.Ω → L.D.Ω) (V : ∀ i, L.D.X i ≃ₗᵢ[ℂ] L.D.X (t i)),
      A.label = B.label ∧ (∀ i, oldVector (A.family.table i).table 0 = B.v i) ∧
      Function.Involutive t ∧ harmonicRelativeInput w L A t r ∧
      ∀ i g z, L.D.ρ (t i) (originalEquiv w L g) (V i z) =
        harmonicLocalDet χ sq g • V i (L.D.ρ i (originalEquiv w L g) z) := by
  obtain ⟨A,ha,_,hv,_,_,_,_,_,tests⟩ := harmonic_schmidt_tests w L B.label B.irr B.v B.a
    B.base B.neg B.unram B.special B.deep B.fix B.eig B.finite B.dim B.sep B.exh B.fell
  obtain ⟨_,t,V,inv,data,act,_⟩ := tests χ sq hc (B.bls χ sq hc)
  exact ⟨A,t,V,ha,hv,inv,hr ▸ data,act⟩
end

variable (N : ℕ) (D : ℤ) (hN : Squarefree N) (hD : rationalFundamental D)
local notation "S" => patternPrimes N D
local notation "B" => D.natAbs.primeFactors
local notation "E" => harmonicRatSupport N D
local notation "ι₀" => (fun p : ↥S => W (Subtype.val p))
local notation "l" => (fun v : P => N.factorization (harmonicRatNorm v))

include hN hD in
theorem harmonic_pattern_phases :
    ∃ σ : P → ℤˣ,
      (∀ p ∈ B, (σ (W p):ℤ) = rationalUnitChar D p (-1)) ∧
      (∀ p ∈ S, (σ (W p):ℤ) = rationalKronecker D p) ∧
      ∀ e : ↥S → ℤˣ,
        (∀ v, (harmonicImageLabel D v (l v)
          (squarefreeBool (Function.extend ι₀ e (fun _ => 1) v))).2 = squarefreeSigns ι₀ σ e v) ∧
        ((∏ v ∈ E, squarefreeUnit (squarefreeSigns ι₀ σ e v) : ℤˣ):ℤ) =
          Int.sign D * rationalKronecker D (∏ p ∈ S, p) * ((∏ p, e p : ℤˣ):ℤ) := by
  have sub : (B ∪ S).image W ⊆ E := by rw [harmonic_rat_support N D hN hD]
  obtain ⟨σ,hb,hs,ho,prod⟩ := harmonic_squarefree_units N D hD W (harmonic_rat_support_inj N D) E sub
  have inj : Function.Injective ι₀ := fun i j h => Subtype.ext
    (harmonic_rat_support_inj N D (mem_union_right _ i.property) (mem_union_right _ j.property) h)
  refine ⟨σ,hb,hs,fun e => ?_⟩
  let g := Function.extend ι₀ e (fun _ => 1)
  have out (v : P) (hv : harmonicRatNorm v ∉ S) : g v = 1 := by
    apply Function.extend_apply'
    rintro ⟨p,rfl⟩
    rw [(harmonic_rat_place p.val (Nat.prime_of_mem_primeFactors (mem_filter.mp p.property).1)).2] at hv
    exact hv p.property
  constructor
  · intro v
    change (harmonicImageLabel D v (l v) (squarefreeBool (g v))).2 = squarefreeBool (σ v * g v)
    by_cases hp : (harmonicRatNorm v) ∈ B
    · have ne : (harmonicRatNorm v) ∉ S := fun h => (mem_filter.mp h).2
        (Int.natAbs_dvd_natAbs.mp (by simpa using Nat.dvd_of_mem_primeFactors hp))
      have val : (σ v:ℤ) = rationalUnitChar D (harmonicRatNorm v) (-1) := by
        simpa only [harmonic_rat_inverse] using hb _ hp
      rw [out v ne,mul_one]
      simp only [harmonicImageLabel,if_pos hp,← val]
      rcases Int.units_eq_one_or (σ v) with h|h <;> rw [h] <;> decide
    by_cases hm : (harmonicRatNorm v) ∈ S
    · have val : (σ v:ℤ) = rationalKronecker D (harmonicRatNorm v) := by
        simpa only [harmonic_rat_inverse] using hs _ hm
      have lev : l v = 1 := by simpa only [harmonic_rat_inverse] using harmonic_rat_level N D hN _ hm
      simp only [harmonicImageLabel,if_neg hp,lev,← val,pow_one]
      rcases Int.units_eq_one_or (σ v) with h|h <;> rcases Int.units_eq_one_or (g v) with k|k <;>
        rw [h,k] <;> norm_num [squarefreeBool,labelSign]
    have hv : v ∉ (B ∪ S).image W := by
      rintro h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      have eq := (harmonic_rat_place a (harmonic_rat_support_prime N D a ha)).2
      exact (mem_union.not.mpr (not_or.mpr ⟨hp,hm⟩)) (by rwa [eq])
    have lev := harmonic_rat_outside N D hN hD v (by rwa [harmonic_rat_support N D hN hD])
    simp only [harmonicImageLabel,if_neg hp,lev,out v hm,ho v hv,squarefreeBool,labelSign]
    norm_num
  have hsub : univ.image ι₀ ⊆ E := by
    intro v hv
    obtain ⟨p,_,rfl⟩ := mem_image.mp hv
    exact sub (mem_image.mpr ⟨p,mem_union_right _ p.property,rfl⟩)
  have hg : ∏ v ∈ E, g v = ∏ p, e p := by
    rw [← prod_subset hsub (f:=g) (fun v _ hv =>
      Function.extend_apply' _ _ _ (fun ⟨p,hp⟩ => hv (mem_image.mpr ⟨p,mem_univ _,hp⟩))),
      prod_image inj.injOn]
    exact prod_congr rfl fun p _ => inj.extend_apply _ _ _
  simp only [squarefreeSigns,squarefree_unit_bool,prod_mul_distrib]
  change ((∏ v ∈ E, σ v : ℤˣ) * (∏ v ∈ E, g v) : ℤˣ).val = _
  rw [hg,Units.val_mul,prod]

variable (M : ∀ v : P, TracePlace v (mixedTraceChar v) (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (Z : ∀ v, HarmonicPatternLocal v (M v))

include hN hD in
theorem harmonic_pattern_mass (j : InfinitePlace ℚ) :
    ∃ (Ξ : TraceGroup ℚ →* ℂ) (ψ : ∀ v : P, fieldAt v →*₀ ℂ)
      (A : ∀ v, MixedFamily v (M v)) (t : ∀ v, (M v).D.Ω → (M v).D.Ω)
      (V : ∀ v i, (M v).D.X i ≃ₗᵢ[ℂ] (M v).D.X (t v i)) (σ : P → ℤˣ),
      Continuous Ξ ∧ (∀ x, Ξ x ^ 2 = 1) ∧ (∀ x ∈ (diagonalPGL ℚ).range, Ξ x = 1) ∧
      (∀ y : (AdeleRing (𝓞 ℚ) ℚ)ˣ, Ξ (mellinRepresentative y) =
        (harmonicIdeleClass hD j (y:mellinClass ℚ)).val) ∧
      (∀ v m, Ξ (harmonicInsert v m) = ψ v m.val.det) ∧
      (∀ v, harmonicCharacterConductor v ((ψ v).toMonoidHom.comp (Units.coeHom _)) = harmonicRay D v) ∧
      (∀ v, (A v).label = (Z v).label ∧
        (∀ i, oldVector ((A v).family.table i).table 0 = (Z v).v i) ∧
        Function.Involutive (t v) ∧ harmonicRelativeInput v (M v) (A v) (t v) (harmonicRay D v)) ∧
      (∀ v i m z, (M v).D.ρ (t v i) ((M v).H.e (projAt v m)) (V v i z) =
        Ξ (harmonicInsert v m) • V v i ((M v).D.ρ i ((M v).H.e (projAt v m)) z)) ∧
      (∀ p ∈ B, (σ (W p):ℤ) = rationalUnitChar D p (-1)) ∧
      (∀ p ∈ S, (σ (W p):ℤ) = rationalKronecker D p) ∧
      let event := fun e v => {z | harmonicJointRule E l (squarefreeSigns ι₀ σ e)
        (fun _ => none) (fun _ => none) v (twistPair (A v).label (t v) z)}
      let mass := fun e => ∏ v ∈ E, (M v).pl.real (event e v)
      ∀ e : ↥S → ℤˣ, (∀ v, (event e v).Nonempty ∧ 0 < (M v).pl.real (event e v)) ∧
        0 < mass e ∧ mass e = mass 1 ∧
        ((∏ v ∈ E, squarefreeUnit (squarefreeSigns ι₀ σ e v) : ℤˣ):ℤ) =
          Int.sign D * rationalKronecker D (∏ p ∈ S, p) * ((∏ p, e p : ℤˣ):ℤ) := by
  letI : NeZero D.natAbs := ⟨by rcases hD with h|⟨d,rfl,h,_⟩ <;> omega⟩
  obtain ⟨Ξ,ψ,hc,hs,hΓ,tor,det,un,ram,depth⟩ := harmonic_rational_depths j hD
  choose A t V lab vec inv data act using fun v => harmonic_pattern_local v (M v) (Z v)
    ((ψ v).toMonoidHom.comp (Units.coeHom _)) (depth v).2.1 (depth v).1 _ (depth v).2.2
  obtain ⟨σ,hb,hu,phase⟩ := harmonic_pattern_phases N D hN hD
  have tr (v i m z) : (M v).D.ρ (t v i) ((M v).H.e (projAt v m)) (V v i z) =
      Ξ (harmonicInsert v m) • V v i ((M v).D.ρ i ((M v).H.e (projAt v m)) z) := by
    have eq : originalEquiv v (M v) (pglAtHomeo v (projAt v m)) = (M v).H.e (projAt v m) := by
      change (M v).H.e ((pglAtHomeo v).symm (pglAtHomeo v _)) = _
      rw [Homeomorph.symm_apply_apply]
    have h := act v i (pglAtHomeo v (projAt v m)) z
    rw [eq] at h
    rw [det]
    exact h
  refine ⟨Ξ,ψ,A,t,V,σ,hc,hs,hΓ,tor,det,fun v => (depth v).2.2,
    fun v => ⟨lab v,vec v,inv v,data v⟩,tr,hb,hu,?_⟩
  intro event mass e
  have inj : Function.Injective ι₀ := fun i j h => Subtype.ext
    (harmonic_rat_support_inj N D (mem_union_right _ i.property) (mem_union_right _ j.property) h)
  have inside (p : ↥S) : ι₀ p ∈ E := by
    rw [harmonic_rat_support N D hN hD]
    exact mem_image.mpr ⟨p,mem_union_right _ p.property,rfl⟩
  have level (p : ↥S) : l (ι₀ p) = 1 := harmonic_rat_level N D hN _ p.property
  have small (v : P) : l v ≤ 1 := by
    by_cases h : harmonicRatNorm v ∣ N
    · exact (Nat.factorization_eq_one_of_squarefree hN (harmonic_rat_prime v) h).le
    exact (Nat.factorization_eq_zero_of_not_dvd h).le.trans (Nat.zero_le _)
  let b := fun v => squarefreeBool (Function.extend ι₀ e (fun _ => 1) v)
  have good (v) (hv : l v = 0) : b v = true := by
    have ne : v ∉ Set.range ι₀ := by
      rintro ⟨p,rfl⟩
      exact zero_ne_one (hv.symm.trans (level p))
    unfold b
    rw [Function.extend_apply' _ _ _ ne]
    decide
  have pos := harmonic_joint_positive hD M A t (harmonicRay D) data ψ (fun v => (depth v).2.1)
    V act un (fun p hp => ram ⟨p,hp⟩) E l small b good (fun _ => none) (fun _ => none)
    (by simp) (by simp)
  have he : (fun v => (harmonicImageLabel D v (l v) (b v)).2) = squarefreeSigns ι₀ σ e :=
    funext (phase e).1
  dsimp only at pos
  rw [he] at pos
  refine ⟨pos.1,pos.2,?_,(phase e).2⟩
  refine harmonic_residual_product E l ι₀ inj inside level σ M A t
    (fun p => (Z (ι₀ p)).exh) (fun p => (Z (ι₀ p)).fell)
    (fun p => (Z (ι₀ p)).irr) (fun p => (Z (ι₀ p)).sep)
    (fun p => V (ι₀ p)) ?_ e
  intro p i m z
  have hn : harmonicRatNorm (ι₀ p) = p.val :=
    (harmonic_rat_place _ (Nat.prime_of_mem_primeFactors (mem_filter.mp p.property).1)).2
  have hd : ¬ (harmonicRatNorm (ι₀ p):ℤ) ∣ D := by rw [hn]; exact (mem_filter.mp p.property).2
  have hσ : (harmonic_rat_unit D hD (ι₀ p) hd).unit = σ (ι₀ p) := by
    apply Units.ext
    rw [IsUnit.unit_spec,hn]
    exact (hu _ p.property).symm
  rw [tr,det,un _ hd,hσ]

end QuadraticTwists.Hilbert.Hecke

