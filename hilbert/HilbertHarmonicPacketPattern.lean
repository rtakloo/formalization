import HilbertHarmonicSlicePattern
import HilbertHarmonicTwistGram
import HilbertHarmonicSphericalInsertion
import HilbertHarmonicGaussExpansion

/-! §30, lines 7036–7039. The normalized packet vector and its own classical coefficients. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Finset ContinuousLinearMap
open scoped Classical InnerProductSpace ComplexConjugate
set_option maxHeartbeats 3000000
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
    (J : ∀ v, MixedFamily v (M v))
open Function.Periodic

theorem harmonic_packet_rescale (n : ℕ)
    (x : harmonicFiniteSmooth ν (fun _ => 2*n+1)) (N : Ideal (𝓞 ℚ))
    (hv : x.val ∈ KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) N)
    (c : ℂ) (hn : c ≠ 0) (m : ℕ) (hm : 0 < m) :
    let F := fun y => harmonicUpperAxis n (harmonicRealization ν (fun _ => 2*n+1) y)
    harmonicAxisPositive (F (c • x)) m / harmonicAxisPositive (F (c • x)) 1 =
      harmonicAxisPositive (F x) m / harmonicAxisPositive (F x) 1 := by
  intro F
  let k := fun _ : InfinitePlace ℚ => 2*n+1
  let g := F x
  let t := F (c • x)
  have he (w : ℂ) : c * g w = t w := by
    simp only [g,t,F,harmonicUpperAxis,map_smul,ContinuousMap.smul_apply,smul_eq_mul]
    rw [mul_left_comm]
  have pg := harmonic_axis_period n (harmonicRealization ν k x) N
    ((harmonic_realization_level ν k N x).mp hv)
  have hg := harmonic_upper_hol n _ (harmonic_realization_point ν k x)
  have cg := harmonic_strip_zero _ pg (harmonic_upper_strip ν n x)
  have pt : Function.Periodic t 1 := fun w => by rw [← he,← he,show g (w+1) = g w from pg w]
  have ht := harmonic_upper_hol n _ (harmonic_realization_point ν k (c • x))
  have ct := harmonic_strip_zero _ pt (harmonic_upper_strip ν n (c • x))
  let b := fun i : ℕ => c * harmonicTaylor g i - harmonicTaylor t i
  have hb : b = 0 := by
    apply harmonic_translate_unique
    · have hzero : cuspFunction 1 g 0 = 0 := cuspFunction_zero_of_zero_at_inf one_pos cg
      simp [b,harmonicTaylor,hzero,
        cuspFunction_zero_of_zero_at_inf one_pos ct]
    intro w hw
    have hs := ((harmonic_taylor_expansion g pg hg cg w hw).mul_left c).sub
      (harmonic_taylor_expansion t pt ht ct w hw)
    rw [he,sub_self] at hs
    simpa only [b,sub_mul,mul_assoc] using hs
  have hs (m : ℕ) (hm : 0 < m) : c * harmonicAxisPositive g m = harmonicAxisPositive t m := by
    simpa only [harmonic_taylor_positive _ hm] using sub_eq_zero.mp (show b m = 0 from congrFun hb m)
  change harmonicAxisPositive t m / harmonicAxisPositive t 1 = _
  rw [← hs m hm,← hs 1 one_pos,mul_div_mul_left _ _ hn]

variable {ι : Type} (component : ∀ w, ι → (M w).D.Ω) {L₀ : Finset ι}
    {B : Set (Ideal (𝓞 ℚ))} {K : ℝ} {r : Places B K → ℕ} {x : ι → Places B K → ℝ}
    (a : L₀)
local notation "σ₀" => (fun w => component w a.val)
local notation "u₁" => (fun v : E => harmonicAxisNew M J σ₀ v)
local notation "u₂" => (fun i : E => (‖u₁ i‖ : ℂ)⁻¹ • u₁ i)

include hN hD in
theorem harmonic_packet_pattern
    (n : ℕ)
    (Q : PacketModel E mixedTraceChar (fun w _ => M w) (fun w _ => component w)
      L₀ r x ν (fun _ => 2*n+1) H)
    (hr : Q.ρ = R) (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ B)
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
    (T : Submodule ℂ H) (red : harmonicReducing ν T)
    (irr : ∀ Y, Y ≤ T → Y ≠ ⊥ → harmonicReducing ν Y → Y = T)
    (image : Q.vector a u₂ ∈ T)
    (adm : ∀ i : E, harmonicAdmissible (M i).D (σ₀ i))
    (sm : Q.vector a u₂ ∈ harmonicArchSpace ν (fun _ => 2*n+1))
    (l : ℕ → ℂ)
    (base : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev →
      harmonicDegreeOne (W p) ν (Q.vector a u₂) = ((Real.sqrt p:ℂ)*l p) • Q.vector a u₂)
    (bound : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev → ¬ p ∣ D.natAbs → ‖l p‖ ≤ 2)
    (ε : ℤˣ) (he : (ε:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p))
    (neg : patternRoot ε n * (∏ p : S, η p.val) = -1) :
    ∃ z : harmonicFiniteSmooth ν (fun _ => 2*n+1), z.val = Q.vector a u₂ ∧ ‖z.val‖ = 1 ∧
    let a := harmonicAxisPositive (harmonicUpperAxis n (harmonicRealization ν (fun _ => 2*n+1) z))
    let term := fun (s : ℂ) (i : ℕ) =>
      (rationalKronecker D (i+1):ℂ) * (a (i+1) / a 1) / (↑((i:ℝ)+1):ℂ)^s
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ s : ℂ, (n:ℝ)+3 < s.re →
        Summable (fun i => ‖term s i‖) ∧ HasSum (term s) (L s)) ∧
      L (n+1:ℕ) = 0 ∧
      ∀ L' : ℂ → ℂ, Differentiable ℂ L' → ∀ B : ℝ,
        (∀ x : ℝ, B < x → HasSum (term x) (L' x)) → L' = L := by
  let v := Q.vector a u₂
  let k := fun _ : InfinitePlace ℚ => 2*n+1
  have normu (i : E) : ‖u₂ i‖ = 1 := by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (harmonic_axis_new_nonzero M J σ₀ i))]
  have unit : ‖v‖ = 1 := by
    have hh : ⟪v,v⟫_ℂ = 1 := by
      rw [show v = Q.vector a u₂ from rfl,Q.vector_pair]
      exact prod_eq_one fun i _ => by rw [inner_self_eq_norm_sq_to_K,normu]; simp
    rw [inner_self_eq_norm_sq_to_K] at hh
    have h : ‖v‖^2 = (1:ℝ) := by
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_pow,Complex.ofReal_one] using hh
    nlinarith [norm_nonneg v]
  have tail (y) (hy : y ∈ omittedUnits E) : R (y,1) v = v := by
    unfold v
    rw [harmonic_packet_cylinder ν k Q hr bad a u₂ y hy.1]
    apply congrArg (Q.vector a)
    funext i
    have eq : y i.val = 1 := congrFun (show finiteProjection E y = 1 from hy.2) i
    rw [eq,map_one,packetBad_one]
  let d := fun w : E => ((J w).label (σ₀ w)).1
  let N := wwLevelIdeal E d
  have fixed : v ∈ KLFixed ν (harmonicArchSpace ν k) N := by
    refine ⟨sm,?_⟩
    intro y hy
    have cyl : y ∈ finiteCylinder E := fun w _ => harmonic_level_unit_mem w N hy
    unfold v
    rw [harmonic_packet_cylinder ν k Q hr bad a u₂ y cyl]
    apply congrArg (Q.vector a)
    funext i
    have h := hy i.val
    rw [show N = wwLevelIdeal E d from rfl,wwLevelIdeal_exponent,dif_pos i.property,kOneImage_eq] at h
    obtain ⟨m,hm,e⟩ := h
    rw [← e,map_smul]
    have eq : originalEquiv i.val (M i) (pglAtHomeo i.val (projAt i.val m)) =
        (M i).H.e (projAt i.val m) := by
      change (M i).H.e ((pglAtHomeo i.val).symm (pglAtHomeo i.val _)) = _
      rw [Homeomorph.symm_apply_apply]
    rw [Function.comp_apply,eq]
    exact congrArg (fun z => (‖u₁ i‖ : ℂ)⁻¹ • z) (((J i).family.table (σ₀ i)).fixed m hm)
  let w : harmonicFiniteSmooth ν k := ⟨v,harmonic_level_incl ν k N (wwLevelIdeal_ne E d) fixed⟩
  refine ⟨w,rfl,unit,?_⟩
  have sl : ∀ i : E, ∃ A : (M i).D.X (σ₀ i) →ₗᵢ[ℂ] H,
      A (u₂ i) = v ∧ ∀ m z, A ((M i).D.ρ (σ₀ i) ((M i).H.e (projAt i.val m)) z) =
        R (harmonicInsert i.val m) (A z) := by
    intro i
    obtain ⟨A,hA,tr⟩ := harmonic_packet_slice Q a u₂ i bad (fun j _ => normu j)
      (finitePGLHaar ℚ) (LinearIsometry.id) (fun g z => by simp [hr])
    refine ⟨A,?_,fun m z => tr z m⟩
    rw [hA,Function.update_eq_self]
    rfl
  obtain ⟨z,hz,_,out⟩ := harmonic_slice_pattern ν Nlev D hN hD η M J σ₀ v sl j exh fell ir ind
    principal cond sign n T red irr unit tail image adm w.property l base bound ε he neg
  let c := ∏ i : E, (‖u₁ i‖:ℂ)
  have hn : c ≠ 0 := prod_ne_zero_iff.mpr fun i _ =>
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (harmonic_axis_new_nonzero M J σ₀ i))
  have eq : z = c • w := Subtype.ext hz
  rw [eq] at out
  dsimp only at out ⊢
  simp only [harmonic_packet_rescale ν n w N fixed c hn _ (Nat.succ_pos _)] at out
  exact out

end QuadraticTwists.Hilbert.Hecke
