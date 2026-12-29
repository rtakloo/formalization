import HilbertHarmonicAtkinFinite
import HilbertDifferentDiscriminant
import HilbertLevelIdeal

/-! §30, lines 7022–7023. The level ideal on the rational packet,
the finite-level test on integral determinant-one matrices, and the
unit different in the measure normalizations. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset
open scoped Classical ENNReal
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
local notation "P" => FinitePlace ℚ
local notation "R" => 𝓞 ℚ
local notation "I" => (fun n : ℕ => Ideal.span ({(n:R)} : Set R))
local notation "q" => harmonicRatNorm

/-- Any finite set containing the prime divisors of the level works.
The additional places contribute exponent zero. -/
theorem harmonic_rat_level_ideal (N : ℕ) (hn : N ≠ 0) (E : Finset P)
    (cover : ∀ p ∈ N.primeFactors, harmonicRatPlace p ∈ E) :
    wwLevelIdeal E (fun w => N.factorization (q w.val)) = I N := by
  have sub : N.primeFactors ⊆ E.image q := by
    intro p hp
    exact mem_image.mpr ⟨harmonicRatPlace p,cover p hp,
      (harmonic_rat_place p (Nat.prime_of_mem_primeFactors hp)).2⟩
  let L := wwLevelIdeal E (fun w => N.factorization (q w.val))
  have fiber : L ∈ idealNormFiber ℚ N := by
    rw [ideal_norm_fiber_mem]
    calc
      Ideal.absNorm L = ∏ w : ↥E, q w.val ^ N.factorization (q w.val) := by
        unfold L wwLevelIdeal
        rw [map_prod]
        exact prod_congr rfl fun w _ => map_pow Ideal.absNorm _ _
      _ = ∏ w ∈ E, q w ^ N.factorization (q w) :=
        prod_attach E (fun w => q w ^ N.factorization (q w))
      _ = ∏ p ∈ E.image q, p ^ N.factorization p := by
        rw [prod_image (Function.LeftInverse.injective harmonic_rat_inverse).injOn]
      _ = ∏ p ∈ N.primeFactors, p ^ N.factorization p := by
        symm
        refine prod_subset sub ?_
        intro p hp h
        obtain ⟨w,_,rfl⟩ := mem_image.mp hp
        have nd : ¬ q w ∣ N := fun dv =>
          h (Nat.mem_primeFactors.mpr ⟨harmonic_rat_prime w,dv,hn⟩)
        rw [Nat.factorization_eq_zero_of_not_dvd nd,pow_zero]
      _ = N := Nat.factorization_prod_pow_eq_self hn
  rw [ideal_degree_one_fiber (Module.finrank_self ℚ) N (Nat.pos_of_ne_zero hn),
    mem_singleton] at fiber
  exact fiber

/-- The level used by the reverse lift is independent of the twist. -/
theorem harmonic_rat_packet_ideal (N : ℕ) (D : ℤ) (hN : Squarefree N)
    (hD : rationalFundamental D) :
    wwLevelIdeal (harmonicRatSupport N D) (fun w => N.factorization (q w.val)) = I N := by
  apply harmonic_rat_level_ideal N hN.ne_zero
  intro p hp
  rw [harmonic_rat_support_iff N D hN hD,harmonic_rat_dvd,
    (harmonic_rat_place p (Nat.prime_of_mem_primeFactors hp)).2]
  exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) _

/-- At every finite place the principal level has the classical valuation. -/
theorem harmonic_rat_principal_exponent (N : ℕ) (hn : N ≠ 0) (w : P) :
    localExponent (I N) w = N.factorization (q w) := by
  let E := N.primeFactors.image harmonicRatPlace
  have cover : ∀ p ∈ N.primeFactors, harmonicRatPlace p ∈ E :=
    fun _ hp => mem_image_of_mem _ hp
  rw [← harmonic_rat_level_ideal N hn E cover,wwLevelIdeal_exponent]
  split
  · rfl
  next hw =>
    symm
    apply Nat.factorization_eq_zero_of_not_dvd
    intro dv
    exact hw (mem_image.mpr ⟨q w,Nat.mem_primeFactors.mpr
      ⟨harmonic_rat_prime w,dv,hn⟩,harmonic_rat_inverse w⟩)

/-- A projective scalar between integral unit-determinant representatives
has unit norm. Thus every prime-power test reads the actual lower-left entry. -/
theorem harmonic_rat_integral_prime (p : ℕ) (hp : p.Prime) (r : ℕ)
    (a b c d : ℤ) (det : a*d-b*c = 1) :
    finiteDiagonal ℚ (localClass (harmonicIntegralUnit ℚ a b c d det)) (harmonicRatPlace p) ∈
      kOneImage (harmonicRatPlace p) r ↔ ((p^r:ℕ):ℤ) ∣ c := by
  let w := harmonicRatPlace p
  letI : Fact p.Prime := ⟨hp⟩
  have hc : ‖(c:fieldAt w)‖ ≤ ((q w:ℝ)^r)⁻¹ ↔ ((p^r:ℕ):ℤ) ∣ c := by
    obtain ⟨e,he⟩ := harmonic_completion (p:=p)
    rw [← he,map_intCast,(harmonic_rat_place p hp).2,Nat.cast_pow]
    simpa only [zpow_neg,zpow_natCast] using (padicNormE.norm_int_le_pow_iff_dvd (p:=p) c r)
  let B : LocalMat (fieldAt w) := !![(a:fieldAt w),b;c,d]
  have hd : B.det = 1 := by
    simp [B,Matrix.det_fin_two,← Int.cast_mul,← Int.cast_sub,det]
  let m : InvertibleAt w := ⟨B,hd.trans_ne one_ne_zero⟩
  have eq : finiteDiagonal ℚ (localClass (harmonicIntegralUnit ℚ a b c d det)) w =
      localClass (detUnit m) := by
    change localClass (mapUnits₂ (finiteEmbedding w) (harmonicIntegralUnit ℚ a b c d det)) = _
    rw [harmonic_integral_map]
    exact congrArg localClass (Units.ext rfl)
  rw [eq,← hc,kOneImage_eq]
  constructor
  · rintro ⟨u,hu,he⟩
    change levelRep w r u at hu
    change localClass (detUnit u) = localClass (detUnit m) at he
    obtain ⟨s,hs⟩ := local_class_scale he
    rw [detUnit_val,detUnit_val] at hs
    have hm : ‖m.val.det‖ = 1 := by change ‖B.det‖ = 1; rw [hd,norm_one]
    rw [hs,Matrix.det_smul,norm_mul,norm_pow,hu.1,mul_one,Fintype.card_fin] at hm
    have hunit : ‖s.val‖ = 1 := by nlinarith [norm_nonneg s.val]
    change ‖m.val 1 0‖ ≤ _
    rw [hs,Matrix.smul_apply,smul_eq_mul,norm_mul,hunit,one_mul]
    exact hu.2.2.2.1
  intro h
  refine ⟨m,?_,rfl⟩
  change levelRep w r m
  exact ⟨by change ‖B.det‖ = 1; rw [hd,norm_one],harmonic_atkin_int w a,
    harmonic_atkin_int w b,h,harmonic_atkin_int w d⟩

/-- On integral determinant-one representatives the finite stabilizer
at the principal level is exactly the classical congruence condition. -/
theorem harmonic_rat_integral_iff (N : ℕ) (hn : N ≠ 0)
    (a b c d : ℤ) (det : a*d-b*c = 1) :
    finiteDiagonal ℚ (localClass (harmonicIntegralUnit ℚ a b c d det)) ∈ KLLevelSet (I N) ↔
      (N:ℤ) ∣ c := by
  constructor
  · intro h
    rw [Int.natCast_dvd,Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p r hp hr
    have hw := h (harmonicRatPlace p)
    rw [harmonic_rat_principal_exponent N hn,(harmonic_rat_place p hp).2] at hw
    have dv := (harmonic_rat_integral_prime p hp _ a b c d det).mp hw
    exact dvd_trans (pow_dvd_pow _ ((hp.pow_dvd_iff_le_factorization hn).mp hr))
      (Int.natCast_dvd.mp dv)
  exact harmonic_integral_level N (I N) (fun w => (harmonic_rat_principal_exponent N hn w).le)
    a b c d det

local notation "𝔇" => differentIdeal ℤ (𝓞 ℚ)

theorem harmonic_rat_different : 𝔇 = 1 := by
  rw [Ideal.one_eq_top,← Ideal.absNorm_eq_one_iff,different_norm_discriminant ℚ]
  simp [Rat.numberField_discr]

/-- No extra prime has to be added to cover the different. -/
theorem harmonic_rat_different_cover (E : Finset P) :
    ∀ w : P, w.maximalIdeal.asIdeal ∣ 𝔇 → w ∈ E := by
  intro w hw
  have h := map_dvd Ideal.absNorm hw
  rw [harmonic_rat_different,map_one] at h
  exact ((harmonic_rat_prime w).not_dvd_one h).elim

/-- Both normalizing masses in the rational application are one. -/
theorem harmonic_rat_different_scale :
    (∀ w : P, localExponent 𝔇 w = 0) ∧
    (∀ w : P, differentScale (localExponent 𝔇) w = 1) ∧
    ENNReal.ofReal (Real.sqrt (Ideal.absNorm 𝔇:ℝ))⁻¹ = 1 := by
  have exponent (w : P) : localExponent 𝔇 w = 0 := by
    rw [harmonic_rat_different,localExponent,Associates.mk_one,Associates.factors_one]
    exact Associates.count_zero (Associates.irreducible_mk.mpr w.maximalIdeal.irreducible)
  refine ⟨exponent,fun w => ?_,?_⟩
  · simp [differentScale,exponent]
  simp [harmonic_rat_different]

end QuadraticTwists.Hilbert.Hecke
