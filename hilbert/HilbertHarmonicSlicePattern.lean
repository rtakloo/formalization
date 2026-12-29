import HilbertHarmonicOrbitPattern
import HilbertHarmonicDegreeCommute

/-! §30, lines 7036–7039. Factor the coefficient by compressing the
remaining insertions to each local new line. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Finset ContinuousLinearMap
open scoped Classical InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 250000
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar finitePGLHaar_isHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
local notation "P" => FinitePlace ℚ
variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) ν)
local notation "R" => traceRight (finitePGLHaar ℚ) ν
variable (Nlev : ℕ) (D : ℤ) (hN : Squarefree Nlev) (hD : rationalFundamental D)
local notation "S" => patternPrimes Nlev D
local notation "B₀" => D.natAbs.primeFactors
local notation "W" => harmonicRatPlace

variable (η : ℕ → ℤˣ)

local notation "E" => harmonicRatSupport Nlev D
variable (M : ∀ v : P, TracePlace v (mixedTraceChar v)
    (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (J : ∀ v, MixedFamily v (M v)) (σ₀ : ∀ v, (M v).D.Ω)
local notation "u₁" => (fun v : E => harmonicAxisNew M J σ₀ v)

theorem harmonic_slice_step
    (v : H)
    (slice : ∀ i : E, ∃ A : (M i).D.X (σ₀ i) →ₗᵢ[ℂ] H,
      A ((‖u₁ i‖ : ℂ)⁻¹ • u₁ i) = v ∧
      ∀ m z, A ((M i).D.ρ (σ₀ i) ((M i).H.e (projAt i.val m)) z) =
        R (harmonicInsert i.val m) (A z)) (i : E) (a : FinitePGL ℚ) (ha : a i.val = 1)
    (g : LocalPGL (fieldAt i.val)) :
    ⟪v,R (a * ttFiniteInsert i.val g,1) v⟫_ℂ =
      (⟪u₁ i,(M i).D.ρ (σ₀ i) (originalEquiv i.val (M i) g) (u₁ i)⟫_ℂ /
        (‖u₁ i‖:ℂ)^2) * ⟪v,R (a,1) v⟫_ℂ := by
  obtain ⟨A,hA,act⟩ := slice i
  let T := (‖u₁ i‖:ℂ)⁻¹ • A.toContinuousLinearMap
  have tv : T (u₁ i) = v := (map_smul A _ _).symm.trans hA
  have ht (m : InvertibleAt i.val) (x) :
      T ((M i).D.ρ (σ₀ i) ((M i).H.e (projAt i.val m)) x) =
        R (harmonicInsert i.val m) (T x) := by
    change (‖u₁ i‖:ℂ)⁻¹ • A ((M i).D.ρ (σ₀ i) ((M i).H.e (projAt i.val m)) x) = R (harmonicInsert i.val m) ((‖u₁ i‖:ℂ)⁻¹ • A x)
    rw [act,map_smul]
  let C := fun x => adjoint T (R (a,1) (T x))
  have comm (k : (M i).D.G) (x) :
      C ((M i).D.ρ (σ₀ i) k x) = (M i).D.ρ (σ₀ i) k (C x) := by
    obtain ⟨m,rfl⟩ := harmonic_action_surj i.val (M i) k
    apply ext_inner_left ℂ
    intro y
    obtain ⟨z,rfl⟩ := ((M i).D.ρ (σ₀ i) ((M i).H.e (projAt i.val m))).surjective y
    refine Eq.trans ?_ (ambient_unitary i.val (M i).D (M i).ψ (M i).P (M i).h (M i).H
      (σ₀ i) ((M i).H.e (projAt i.val m)) z (C x)).symm
    change ⟪_,adjoint T (R (a,1) (T ((M i).D.ρ (σ₀ i) ((M i).H.e (projAt i.val m)) x)))⟫_ℂ = ⟪z,adjoint T (R (a,1) (T x))⟫_ℂ
    rw [adjoint_inner_right,adjoint_inner_right,ht,ht,← traceRight_mul,
      harmonic_external_commute i.val (a,1) ha,traceRight_mul,
      LinearIsometryEquiv.inner_map_map]
  obtain ⟨hn,hf,line⟩ := harmonic_new_line i.val (M i) (J i) (σ₀ i) _ rfl
  obtain ⟨c,hc⟩ := line (C (u₁ i)) (by
    intro k hk
    rw [← comm]
    exact congrArg C (hf k hk))
  change c • u₁ i = C (u₁ i) at hc
  have pair (x) : ⟪v,R (a,1) (T x)⟫_ℂ = ⟪u₁ i,C x⟫_ℂ := by
    unfold C
    rw [adjoint_inner_right,tv]
  have self : ⟪v,R (a,1) v⟫_ℂ = c * (‖u₁ i‖:ℂ)^2 := by
    have e := pair (u₁ i)
    rw [tv,← hc,inner_smul_right,inner_self_eq_norm_sq_to_K] at e
    exact e
  obtain ⟨m,rfl⟩ := pglAt_surj i.val g
  have eq : originalEquiv i.val (M i) (pglAtHomeo i.val (projAt i.val m)) =
      (M i).H.e (projAt i.val m) := by
    change (M i).H.e ((pglAtHomeo i.val).symm (pglAtHomeo i.val _)) = _
    rw [Homeomorph.symm_apply_apply]
  rw [eq,self]
  rw [show ((a * ttFiniteInsert i.val (pglAtHomeo i.val (projAt i.val m)),1) : TraceGroup ℚ) = (a,1) * harmonicInsert i.val m from Prod.ext rfl (one_mul _).symm]
  rw [traceRight_mul]
  have e := pair ((M i).D.ρ (σ₀ i) ((M i).H.e (projAt i.val m)) (u₁ i))
  rw [ht,tv,comm,← hc,map_smul,inner_smul_right] at e
  rw [e]
  have nz : (‖u₁ i‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn)
  field_simp; ring

theorem harmonic_slice_factor
    (v : H)
    (slice : ∀ i : E, ∃ A : (M i).D.X (σ₀ i) →ₗᵢ[ℂ] H,
      A ((‖u₁ i‖ : ℂ)⁻¹ • u₁ i) = v ∧
      ∀ m z, A ((M i).D.ρ (σ₀ i) ((M i).H.e (projAt i.val m)) z) =
        R (harmonicInsert i.val m) (A z)) (unit : ‖v‖ = 1)
    (tail : ∀ y ∈ omittedUnits E, R (y,1) v = v)
    (a : FinitePGL ℚ) (ha : a ∈ finiteCylinder E) :
    let c := ∏ i : E, (‖u₁ i‖:ℂ)
    ⟪c • v,R (a,1) (c • v)⟫_ℂ =
      ∏ i : E, ⟪u₁ i,(M i).D.ρ (σ₀ i) (originalEquiv i.val (M i) (a i.val)) (u₁ i)⟫_ℂ := by
  intro c
  let b := fun (i : E) (g : LocalPGL (fieldAt i.val)) =>
    ⟪u₁ i,(M i).D.ρ (σ₀ i) (originalEquiv i.val (M i) g) (u₁ i)⟫_ℂ / (‖u₁ i‖:ℂ)^2
  have h (s : Finset E) (y : FinitePGL ℚ) (hy : y ∈ finiteCylinder E)
      (off : ∀ i : E, i ∉ s → y i.val = 1) :
      ⟪v,R (y,1) v⟫_ℂ = ∏ i ∈ s, b i (y i.val) := by
    induction s using Finset.induction_on generalizing y with
    | empty =>
      have hh : y ∈ omittedUnits E := ⟨hy,funext fun i => off i (by simp)⟩
      rw [tail _ hh,inner_self_eq_norm_sq_to_K,unit,prod_empty]
      simp
    | @insert i s hi ih =>
      let t := ttFiniteInsert i.val (y i.val)
      let z := y * t⁻¹
      have zi : z i.val = 1 := by
        change y i.val * (ttFiniteInsert i.val (y i.val) i.val)⁻¹ = 1
        rw [tt_finsert_same,mul_inv_cancel]
      have zj (w : P) (hw : w ≠ i.val) : z w = y w := by
        change y w * (ttFiniteInsert i.val (y i.val) w)⁻¹ = _
        rw [tt_finsert_other _ _ hw,inv_one,mul_one]
      have hz : z ∈ finiteCylinder E := by
        intro w hw
        rw [zj w (fun e => hw (e.symm ▸ i.property))]
        exact hy w hw
      have hz' (j : E) (hj : j ∉ s) : z j.val = 1 := by
        by_cases e : j = i
        · subst j; exact zi
        rw [zj j.val (fun h => e (Subtype.ext h))]
        exact off j (by simp [e,hj])
      have e := harmonic_slice_step ν Nlev D M J σ₀ v slice i z zi (y i.val)
      rw [show z * ttFiniteInsert i.val (y i.val) = y from inv_mul_cancel_right _ _,
        ih z hz hz'] at e
      rw [e,prod_insert hi]
      congr 1
      exact prod_congr rfl fun j hj => congrArg (b j)
        (zj _ (fun h => hi (Subtype.ext h ▸ hj)))
  have hc : conj c = c := by simp [c]
  have nz : c ≠ 0 := prod_ne_zero_iff.mpr fun i _ =>
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (harmonic_axis_new_nonzero M J σ₀ i))
  rw [map_smul,inner_smul_left,inner_smul_right,hc,h univ a ha (by simp)]
  unfold b
  rw [prod_div_distrib,prod_pow]
  rw [← mul_assoc,← pow_two]
  exact mul_div_cancel₀ _ (pow_ne_zero 2 nz)

include hN hD in
theorem harmonic_slice_pattern
    (v : H)
    (slice : ∀ i : E, ∃ A : (M i).D.X (σ₀ i) →ₗᵢ[ℂ] H,
      A ((‖u₁ i‖ : ℂ)⁻¹ • u₁ i) = v ∧
      ∀ m z, A ((M i).D.ρ (σ₀ i) ((M i).H.e (projAt i.val m)) z) =
        R (harmonicInsert i.val m) (A z))
    (j : InfinitePlace ℚ)
    (exh : ∀ w, harmonicExhaustiveTemperedDual w (M w))
    (fell : ∀ w, harmonicFell (M w).D (σ₀ w))
    (ir : ∀ w i, harmonicHilbertIrred (M w).D i)
    (ind : ∀ w, harmonicUnitaryInductionCriterion w (M w))
    (principal : ∀ (w : P) (β : ℂˣ),
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ) →
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ)⁻¹ →
      ∀ Y : Submodule ℂ (LocalPGL (fieldAt w) → ℂ), Y ≠ ⊥ →
      (∀ f ∈ Y, harmonicSmoothInduced w β f) →
      (∀ g : LocalPGL (fieldAt w), ∀ f ∈ Y, (fun x => f (x*g)) ∈ Y) →
      ∀ f, harmonicSmoothInduced w β f → f ∈ Y)
    (cond : ∀ v, ((J v).label (σ₀ v)).1 = Nlev.factorization (harmonicRatNorm v))
    (sign : ∀ p : ℕ, p.Prime → p ∣ Nlev →
      (labelSign ((J (W p)).label (σ₀ (W p))).2 : ℂ) = ((η p:ℤ):ℂ))
    (n : ℕ)
    (T : Submodule ℂ H) (red : harmonicReducing ν T)
    (irr : ∀ Y, Y ≤ T → Y ≠ ⊥ → harmonicReducing ν Y → Y = T)
    (unit : ‖v‖ = 1)
    (tail : ∀ y ∈ omittedUnits E, R (y,1) v = v)
    (image : v ∈ T)
    (adm : ∀ i : E, harmonicAdmissible (M i).D (σ₀ i))
    (sm : v ∈ harmonicFiniteSmooth ν (fun _ => 2*n+1))
    (l : ℕ → ℂ)
    (base : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev →
      harmonicDegreeOne (W p) ν v = ((Real.sqrt p:ℂ)*l p) • v)
    (bound : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev → ¬ p ∣ D.natAbs → ‖l p‖ ≤ 2)
    (ε : ℤˣ) (he : (ε:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p))
    (neg : patternRoot ε n * (∏ p : S, η p.val) = -1) :
    ∃ z : harmonicFiniteSmooth ν (fun _ => 2*n+1), z.val = (∏ i : E, (‖u₁ i‖:ℂ)) • v ∧ z ≠ 0 ∧
    let a := harmonicAxisPositive (harmonicUpperAxis n (harmonicRealization ν (fun _ => 2*n+1) z))
    let term := fun (s : ℂ) (i : ℕ) =>
      (rationalKronecker D (i+1):ℂ) * (a (i+1) / a 1) / (↑((i:ℝ)+1):ℂ)^s
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ s : ℂ, (n:ℝ)+3 < s.re →
        Summable (fun i => ‖term s i‖) ∧ HasSum (term s) (L s)) ∧
      L (n+1:ℕ) = 0 ∧
      ∀ L' : ℂ → ℂ, Differentiable ℂ L' → ∀ B : ℝ,
        (∀ x : ℝ, B < x → HasSum (term x) (L' x)) → L' = L := by
  let c := ∏ i : E, (‖u₁ i‖:ℂ)
  refine harmonic_orbit_pattern ν Nlev D hN hD η M J σ₀ j exh fell ir ind principal
    cond sign n T red irr (c • v) (harmonic_slice_factor ν Nlev D M J σ₀ v slice unit tail)
    (T.smul_mem _ image) adm (Submodule.smul_mem _ _ sm) l ?_ bound ε he neg
  intro p pr hp
  obtain ⟨L,hL⟩ := harmonic_degree_operator (W p) ν
  rw [← hL,map_smul,hL,base p pr hp,smul_comm]

end QuadraticTwists.Hilbert.Hecke
