import HilbertHarmonicReverseNew
import HilbertHarmonicAxisImage
import HilbertHarmonicLevelClear
import HilbertHarmonicRationalIdeal
import HilbertHarmonicPointLevel
import HilbertHarmonicPatternLift
import HilbertHarmonicClassicalBound
import HilbertHarmonicClassicalChart
import HilbertHarmonicLevelDescent
import HilbertHarmonicLevelStabilizer

/-! §30, v1 lines 7024–7034. The original normalized classical form
lifts at its own rational level. The unique vector with this upper axis
lies in one of the supplied cuspidal blocks before twisting. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter
open scoped Classical InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar finitePGLHaar_isHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
  adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 6000

local notation "P" => FinitePlace ℚ
local notation "F₀" => finitePGLHaar ℚ
local notation "κ" => (fun n : ℕ => fun _ : InfinitePlace ℚ => 2*(n+1)+1)
local notation "I" => (fun n : ℕ => Ideal.span ({(n : 𝓞 ℚ)} : Set (𝓞 ℚ)))
local notation "Forms" => ({z : ℂ // 0 < Complex.im z} → ℂ)

/-- At any positive integer level, the upper axis of the lift is
exactly the normalized cusp form. No decomposition of the spectrum
or classical Hecke recurrence is needed to construct this vector. -/
theorem harmonic_reverse_level_axis
    (η : InfinitePlace ℚ → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (finite : IsFiniteMeasure (traceVolume F₀ η))
    {N n : ℕ} (hN : N ≠ 0) {f : Forms} {b : ℕ → ℂ}
    (cusp : harmonicNormalizedCusp N (2*(n+2)) f b) :
    ∃! z : harmonicFiniteSmooth η (κ n),
      z.val ∈ KLFixed η (harmonicArchSpace η (κ n)) (I N) ∧ harmonicAxisImage η n z = f := by
  have ne : I N ≠ 0 := by
    apply mt Ideal.span_singleton_eq_bot.mp
    exact Nat.cast_ne_zero.mpr hN
  obtain ⟨C,hC⟩ :=
    harmonic_classical_height_bound hN (harmonic_normalized_subspace cusp)
  have hb : ∃ C : ℝ, ∀ g ∈ harmonicPositiveReal, ‖harmonicClassicalChart n f g‖ ≤ C := by
    refine ⟨C,?_⟩
    rintro _ ⟨a,ha,rfl⟩
    rw [harmonic_chart_norm n f a ha]
    exact hC _ (harmonic_chart_positive a.val ha Complex.I (by simp)).2.2
  obtain ⟨φ,hφ,bound,arch,fixed,_,upper⟩ :=
    harmonic_level_descent N n (I N) ne (harmonic_level_stabilizer N hN)
      (harmonicClassicalChart n f) (harmonic_chart_continuous cusp) hb
      (harmonic_chart_level cusp) (fun g _ => harmonic_chart_arch cusp g)
  obtain ⟨z,hz,rep⟩ := harmonic_point_level η (κ n) finite (I N) ne φ hφ bound arch fixed
  have eq : harmonicAxisImage η n z = f := by
    funext u
    change harmonicUpperAxis (n+1) (harmonicRealization η (κ n) z) u.val = f u
    rw [rep,upper]
    exact harmonic_chart_lift n f u.val u.property
  refine ⟨z,⟨hz,eq⟩,?_⟩
  rintro y ⟨hy,ey⟩
  have mem : (y-z).val ∈ KLFixed η (harmonicArchSpace η (κ n)) (I N) :=
    (KLFixed η (harmonicArchSpace η (κ n)) (I N)).sub_mem hy hz
  have van : harmonicAxisImage η n (y-z) = 0 := by rw [map_sub,ey,eq,sub_self]
  have zero := harmonic_component_zero (n+1) (I N) (harmonic_component_dense (I N) ne)
    (harmonicRealization η (κ n) (y-z)) (harmonicRealization η (κ n) (y-z)).continuous
    (harmonic_realization_point η (κ n) (y-z))
    ((harmonic_realization_level η (κ n) (I N) (y-z)).mp mem)
    (fun w hw => congrFun van (⟨w,hw⟩ : {u : ℂ // 0 < u.im}))
  apply sub_eq_zero.mp
  apply harmonic_realization_injective η (κ n)
  rw [map_zero]
  exact ContinuousMap.ext (fun w => congrFun zero w)

/-- The reverse hypothesis of harmonic_reverse_new. Separation at good
primes selects a block, and uniqueness places the descended vector itself
in that block. The scalar witness is one. -/
theorem harmonic_reverse_axis {ι : Type}
    (N : ℕ) (D : ℤ) (hN : Squarefree N) (hD : rationalFundamental D)
    (Y₀ : ∀ w : P, HarmonicKirillovData w)
    (A : ∀ v, MixedFamily v (harmonicKirillovPlace v (Y₀ v)))
    (t : ∀ v, (harmonicKirillovPlace v (Y₀ v)).D.Ω → (harmonicKirillovPlace v (Y₀ v)).D.Ω)
    (r : P → ℕ)
    (data : ∀ v, harmonicRelativeInput v (harmonicKirillovPlace v (Y₀ v)) (A v) (t v) (r v))
    (H : ℕ → InfinitePlace ℚ → ℕ) (x : ∀ v, ι → (harmonicKirillovPlace v (Y₀ v)).D.Ω)
    (H_eq : ∀ n j, H n j = n+2)
    (η : InfinitePlace ℚ → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (finite : IsFiniteMeasure (traceVolume F₀ η))
    (ξ : Measure (AdeleRing (𝓞 ℚ) ℚ)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 ℚ) ℚ)) (axis : IsAddFundamentalDomain ℚ s ξ)
    (ha₀ : ξ (stdBox ℚ) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 ℚ)):ℝ))⁻¹)
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume F₀ η)))
    (spec : HarmonicSpectrum (traceRight F₀ η) (harmonicCuspSpace F₀ η ξ s) Q)
    (support : ∀ k i, harmonicArchAdmission η (Q i) (H k) →
      {w | ((A w).label (x w i)).1 ≠ 0}.Finite)
    (dim : ∀ k, ∀ J : Ideal (𝓞 ℚ), J ≠ 0 → FiniteDimensional ℂ
      (KLFixed η (harmonicArchSpace η (fun j => 2*H k j-1)) J))
    (products : ∀ T : Finset P, harmonicRatSupport N D ⊆ T →
      ∀ k i, harmonicArchAdmission η (Q i) (H k) →
      (∀ w ∉ T, ((A w).label (x w i)).1 = 0) → harmonicProductDisk T η Y₀ x H A Q k i)
    (spherical : ∀ w : P, ∀ i j : (harmonicKirillovPlace w (Y₀ w)).D.Ω,
      ((A w).label i).1 = 0 → ((A w).label j).1 = 0 →
      let a := harmonicClassAlpha w (harmonicKirillovPlace w (Y₀ w)) (A w) i
      let b := harmonicClassAlpha w (harmonicKirillovPlace w (Y₀ w)) (A w) j
      (b = a ∨ b = a⁻¹) →
      ∃ V : (harmonicKirillovPlace w (Y₀ w)).D.X i ≃ₗᵢ[ℂ] (harmonicKirillovPlace w (Y₀ w)).D.X j,
        ∀ g z, (harmonicKirillovPlace w (Y₀ w)).D.ρ j g (V z) =
          V ((harmonicKirillovPlace w (Y₀ w)).D.ρ i g z))
    (strong : ∀ n i j, harmonicArchAdmission η (Q i) (H n) →
      harmonicArchAdmission η (Q j) (H n) →
      (∀ᶠ w in cofinite, ((A w).label (x w i)).1 = 0 ∧
        ((A w).label (x w j)).1 = 0 ∧ x w i = x w j) → i = j) :
    let B := wwLevelIdeal (harmonicRatSupport N D) (fun w => N.factorization (harmonicRatNorm w.val))
    ∀ n f b, harmonicClassicalNew N n (harmonicCanonicalNew N hN n) f b →
      ∃ i, ∃ z : harmonicFiniteSmooth η (κ n),
        z.val ∈ KLFixed η (harmonicArchSpace η (κ n)) B ∧ z.val ∈ Q i ∧
        ∃ c : ℂ, c ≠ 0 ∧ ∀ u : {u : ℂ // 0 < Complex.im u},
          harmonicUpperAxis (n+1) (harmonicRealization η (κ n) z) u.val = c * f u := by
  intro B n f b hf
  let E := harmonicRatSupport N D
  let M := fun w : P => harmonicKirillovPlace w (Y₀ w)
  have ne : B ≠ 0 := wwLevelIdeal_ne E (fun w => N.factorization (harmonicRatNorm w.val))
  have packet : B = I N := harmonic_rat_packet_ideal N D hN hD
  have lev (w : P) : localExponent B w = N.factorization (harmonicRatNorm w) := by
    rw [packet]
    exact harmonic_rat_principal_exponent N hN.ne_zero w
  have lift : ∃! z : harmonicFiniteSmooth η (κ n),
      z.val ∈ KLFixed η (harmonicArchSpace η (κ n)) B ∧ harmonicAxisImage η n z = f := by
    rw [packet]
    exact harmonic_reverse_level_axis η finite hN.ne_zero hf.2.1
  obtain ⟨z,⟨hz,eq⟩,unique⟩ := lift
  have upper (u : {u : ℂ // 0 < Complex.im u}) :
      harmonicUpperAxis (n+1) (harmonicRealization η (κ n) z) u.val = (1:ℂ) * f u :=
    (congrFun eq u).trans (one_mul _).symm
  have distinct (w : P) : ∀ i j : (M w).D.Ω, ∀ L : (M w).D.X i ≃ₗᵢ[ℂ] (M w).D.X j,
      (∀ g a, (M w).D.ρ j g (L a) = L ((M w).D.ρ i g a)) → i = j := by
    obtain ⟨_,_,h,_⟩ := data w
    exact h
  have tensor (T : Finset P) (ht : E ⊆ T) j i a b :=
    harmonic_product_disk T η Y₀ x H A Q j i (products T ht j i a b)
  have slices := (harmonic_block_slices E η Y₀ x H A Q support tensor).1
  have weight : H n = fun _ => n+2 := funext (H_eq n)
  have atH (i : ι) (hi : harmonicArchAdmission η (Q i) (fun _ => n+2)) :
      harmonicArchAdmission η (Q i) (H n) := weight.symm ▸ hi
  have dim0 := dim n B ne
  have wt : (fun j => 2*H n j-1) = κ n := by
    funext j
    change 2*H n j-1 = 2*(n+1)+1
    have hj := H_eq n j
    omega
  rw [wt] at dim0
  obtain ⟨i,y,hy,mem,full,_⟩ :=
    harmonic_pattern_lift (s := s) η n B Q N M A x distinct spherical
      (fun i j hi hj => strong n i j (atH i hi) (atH j hj))
      hN.ne_zero ne dim0 ξ axis ha₀ spec lev
      (fun i hi w => slices w i n (atH i hi))
      hf ⟨z.val,hz⟩ 1 one_ne_zero upper
  have ye : harmonicAxisImage η n y = f := by
    funext u
    exact (full u).trans (one_mul _)
  have same : y = z := unique y ⟨hy,ye⟩
  rw [same] at mem
  exact ⟨i,z,hz,mem,1,one_ne_zero,upper⟩

end QuadraticTwists.Hilbert.Hecke
