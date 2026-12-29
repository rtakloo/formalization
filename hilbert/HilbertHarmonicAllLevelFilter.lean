import HilbertHarmonicPrescribedPositive

/-! §30, lines 7040–7046. All original signs, with arbitrary overlap
between the level and the discriminant. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open QuadraticTwists.Hilbert.Density
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
variable {ι : Type}

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 500000

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst
  axisMeas axisInv hHaar trace_product_haar projMeas projBorel

local notation "P" => FinitePlace ℚ
variable (N : ℕ) (D : ℤ) (hN : Squarefree N) (hD : rationalFundamental D)
local notation "S" => patternPrimes N D
local notation "E" => harmonicRatSupport N D
local notation "ι₀" => (fun p : ↥S => harmonicRatPlace (Subtype.val p))
local notation "l" => (fun v : P => N.factorization (harmonicRatNorm v))


def harmonicResidualSigns (ε : ↥N.primeFactors → ℤˣ) (p : ↥S) : ℤˣ :=
  ε ⟨p.val,(mem_filter.mp p.property).1⟩

include hN in
theorem harmonic_all_level_filter (ε : ↥N.primeFactors → ℤˣ)
    (M : ∀ v : P, TracePlace v (mixedTraceChar v) (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (A : ∀ v, MixedFamily v (M v)) (t : ∀ v, (M v).D.Ω → (M v).D.Ω)
    (r : P → ℕ) (data : ∀ v, harmonicRelativeInput v (M v) (A v) (t v) (r v))
    (ψ : ∀ v : P, fieldAt v →*₀ ℂ)
    (sq : ∀ v (x : (fieldAt v)ˣ), ψ v x.val ^ 2 = 1)
    (V : ∀ v i, (M v).D.X i ≃ₗᵢ[ℂ] (M v).D.X (t v i))
    (act : ∀ v i g z, (M v).D.ρ (t v i) (originalEquiv v (M v) g) (V v i z) =
      harmonicLocalDet ((ψ v).toMonoidHom.comp (Units.coeHom _)) (sq v) g •
        V v i ((M v).D.ρ i (originalEquiv v (M v) g) z))
    (un : ∀ v (hd : ¬ (harmonicRatNorm v:ℤ) ∣ D),
      ψ v = harmonicRatUnram v (harmonic_rat_unit D hD v hd).unit)
    (ram : ∀ p (hp : p ∈ D.natAbs.primeFactors),
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      ∀ x, ψ (harmonicRatPlace p) x = harmonicPadicChar hD hp ((harmonic_completion (p:=p)).choose x))
    (x : ∀ v, ι → (M v).D.Ω) (adm : ℕ → ι → Prop) (s₀ : ℕ → Finset ι)
    (original : ∀ k i, i ∈ s₀ k ↔ adm k i ∧ ∀ v, ((A v).label (x v i)).1 = l v) :
    let L := fun v i => (A v).label (x v i)
    let T := fun v i => (A v).label (t v (x v i))
    let e := harmonicResidualSigns N D ε
    let old := harmonicLevelSigns N ε
    let image := fun v => harmonicImageLabel D v (l v) ((old v).getD true)
    let η := fun v => (image v).2
    let lev := fun v => some (image v).1
    let U := fun v => {z | harmonicJointRule E l η old lev v
        (twistPair (A v).label (t v) z)}
    (∀ k i, i ∈ (s₀ k).filter (fun i => ∀ p : ↥N.primeFactors,
        squarefreeUnit (L (harmonicRatPlace p.val) i).2 = ε p) ↔
      harmonicOriginal E l η old lev adm L T k i) ∧
    (((∏ v ∈ E, squarefreeUnit (η v) : ℤˣ):ℤ) =
      Int.sign D * rationalKronecker D (∏ p ∈ S, p) * ((∏ p, e p : ℤˣ):ℤ)) ∧
    (∀ n : ℕ, (-1:ℝ)^(n+1) * (∏ v ∈ E, labelSign (η v)) = 1 ↔
      (-1:ℤ)^(n+1) * (Int.sign D * rationalKronecker D (∏ p ∈ S, p) *
        ((∏ p, e p : ℤˣ):ℤ)) = 1) ∧
    (∀ v, (U v).Nonempty ∧ 0 < (M v).pl.real (U v)) ∧
    0 < ∏ v ∈ E, (M v).pl.real (U v) := by
  intro L T e old image η lev U
  obtain ⟨σ,hb,hs,phases⟩ := harmonic_pattern_phases N D hN hD
  obtain ⟨phase,prod⟩ := phases e
  letI : NeZero D.natAbs := ⟨by rcases hD with h|⟨d,rfl,h,_⟩ <;> omega⟩
  have localInputs := data
  choose χ₀ sq₀ sep cont exh fell irr bls maps using localInputs
  have tr (v i m z) : (M v).D.ρ (t v i) ((M v).H.e (projAt v m)) (V v i z) =
      ψ v m.val.det • V v i ((M v).D.ρ i ((M v).H.e (projAt v m)) z) := by
    have eq : originalEquiv v (M v) (pglAtHomeo v (projAt v m)) = (M v).H.e (projAt v m) := by
      change (M v).H.e ((pglAtHomeo v).symm (pglAtHomeo v _)) = _
      rw [Homeomorph.symm_apply_apply]
    have h := act v i (pglAtHomeo v (projAt v m)) z
    rw [eq] at h
    exact h
  have indexing := harmonic_pattern_row N D hN hD σ hb hs M A t irr V
    (fun v hd i m z => by rw [tr,un _ hd])
    (fun p hp i m z => by rw [tr,ram p hp]) x adm s₀ original
  let lab := fun (_ : ℕ) i p => squarefreeUnit (L (ι₀ p) i).2
  have small (v : P) : l v ≤ 1 := by
    by_cases h : harmonicRatNorm v ∣ N
    · exact (Nat.factorization_eq_one_of_squarefree hN (harmonic_rat_prime v) h).le
    exact (Nat.factorization_eq_zero_of_not_dvd h).le.trans (Nat.zero_le _)
  let b := fun v => (old v).getD true
  have good (v) (hv : l v = 0) : b v = true := by
    have hp : harmonicRatNorm v ∉ N.primeFactors := by
      intro hm
      exact zero_ne_one (hv.symm.trans (Nat.factorization_eq_one_of_squarefree hN
        (harmonic_rat_prime v) (Nat.dvd_of_mem_primeFactors hm)))
    unfold b old harmonicLevelSigns
    rw [dif_neg hp]
    rfl
  have eq : η = squarefreeSigns ι₀ σ e := by
    funext v
    refine Eq.trans ?_ (phase v)
    change (harmonicImageLabel D v (l v) (b v)).2 = _
    by_cases hd : harmonicRatNorm v ∈ D.natAbs.primeFactors
    · simp only [harmonicImageLabel,if_pos hd]
    by_cases h : harmonicRatNorm v ∣ N
    · have hn := Nat.mem_primeFactors.mpr ⟨harmonic_rat_prime v,h,hN.ne_zero⟩
      have hm : harmonicRatNorm v ∈ S := mem_filter.mpr ⟨hn,fun hh => hd
        (Nat.mem_primeFactors.mpr ⟨harmonic_rat_prime v,
          by simpa using Int.natAbs_dvd_natAbs.mpr hh,NeZero.ne _⟩)⟩
      let p : ↥S := ⟨harmonicRatNorm v,hm⟩
      have inj : Function.Injective ι₀ := fun i j he => Subtype.ext
        (harmonic_rat_support_inj N D (mem_union_right _ i.property) (mem_union_right _ j.property) he)
      have atv : Function.extend ι₀ e (fun _ => 1) v = e p := by
        have hp := inj.extend_apply e (fun _ => 1) p
        change Function.extend ι₀ e (fun _ => 1) (harmonicRatPlace (harmonicRatNorm v)) = _ at hp
        rwa [harmonic_rat_inverse] at hp
      rw [atv]
      simp only [b,old,harmonicLevelSigns,dif_pos hn]
      rfl
    have out : v ∉ Set.range ι₀ := by
      rintro ⟨p,rfl⟩
      have hn := (mem_filter.mp p.property).1
      rw [(harmonic_rat_place p.val (Nat.prime_of_mem_primeFactors hn)).2] at h
      exact h (Nat.dvd_of_mem_primeFactors hn)
    rw [good v (Nat.factorization_eq_zero_of_not_dvd h),Function.extend_apply' _ _ _ out]
    rfl
  have depth (k i) (hi : i ∈ s₀ k) (v) (hv : v ∈ E) : (T v i).1 = (image v).1 := by
    have lc := ((original k i).mp hi).2
    rw [harmonic_rat_support N D hN hD] at hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    have prime := harmonic_rat_support_prime N D p hp
    have hn := (harmonic_rat_place p prime).2
    simp only [image,harmonicImageLabel,hn]
    rcases mem_union.mp hp with hd|hd
    · letI : Fact p.Prime := ⟨prime⟩
      letI : NeZero (rationalModulus D p) :=
        ⟨by rw [rational_modulus_pow]; exact pow_ne_zero _ prime.ne_zero⟩
      rw [if_pos hd]
      exact (harmonic_gauss_actual_scalar M A (fun v => x v i) (fun v => t v (x v i))
        hD hd (V _ _) (by intro m z; rw [tr,ram p hd,← RingHom.map_det]) (irr _)
          ((lc _).le.trans (small _))).1
    have nd := (mem_filter.mp hd).2
    have nmem : p ∉ D.natAbs.primeFactors := fun hh => nd
      (Int.natAbs_dvd_natAbs.mp (by simpa using Nat.dvd_of_mem_primeFactors hh))
    rw [if_neg nmem]
    have hnd : ¬ (harmonicRatNorm (harmonicRatPlace p):ℤ) ∣ D := by rwa [hn]
    exact (harmonic_unramified_kronecker D hD _ hnd (M _) (A _) (x _ i) _ (V _ _)
      (by intro m z; rw [tr,un _ hnd])).1.trans (by simpa only [hn] using lc (harmonicRatPlace p))
  refine ⟨?_,by rw [eq]; exact prod,by rw [eq]; exact harmonic_pattern_positive_iff N D hN hD σ hb hs e,?_⟩
  · intro k i
    have base := harmonic_prescribed_original N D hN hD ε η adm L T k i
    have sel : harmonicOriginal E l η (fun _ => none) (fun _ => none) adm L T k i ↔
        i ∈ s₀ k ∧ lab k i = e := by
      rw [eq,← indexing e k i,patternRow,mem_filter]
    rw [mem_filter]
    constructor
    · rintro ⟨hi,all⟩
      have res : lab k i = e := funext fun p => all ⟨p.val,(mem_filter.mp p.property).1⟩
      obtain ⟨ha,hc,hf⟩ := base.mpr ⟨sel.mpr ⟨hi,res⟩,all⟩
      refine ⟨ha,hc,fun v hv => ⟨(hf v hv).1,(hf v hv).2.1,?_⟩⟩
      intro m hm
      exact (depth k i hi v hv).trans (Option.some.inj hm)
    · rintro ⟨ha,hc,hf⟩
      have h := base.mp ⟨ha,hc,fun v hv => ⟨(hf v hv).1,(hf v hv).2.1,by simp⟩⟩
      exact ⟨(sel.mp h.1).1,h.2⟩
  exact harmonic_joint_positive hD M A t r data ψ sq V act un ram E l small b good
    old lev (fun v _ z hz => by simp [b,hz]) (fun _ _ _ h => Option.some.inj h)

end QuadraticTwists.Hilbert.Hecke
