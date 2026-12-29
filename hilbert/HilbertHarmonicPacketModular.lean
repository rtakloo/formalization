import HilbertHarmonicUpperSlash
import HilbertHarmonicIntegralLevel

/-! §22, lines 5090–5097. The normalized packet functions at level N. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Finset ContinuousLinearMap
open scoped Classical InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar finitePGLHaar_isHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
local notation "P" => FinitePlace ℚ
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL ℚ))


open Function.Periodic
local notation "U₀" => {z : ℂ // 0 < Complex.im z}

theorem harmonic_integral_upper (n : ℕ) (φ : TraceQuotient ℚ → ℂ)
    (arch : harmonicArchPoint (fun _ => 2*(n+1)+1) φ)
    (a b c d : ℤ) (det : a*d-b*c = 1)
    (act : ∀ g : InfinitePlace ℚ → RealPGL,
      φ (q (1,fun j => realClass (harmonicIntegralUnit ℝ a b c d det) * g j)) = φ (q (1,g)))
    (z : ℂ) (hz : 0 < z.im) :
    let w := (a*z+b)/(c*z+d)
    0 < w.im ∧ harmonicUpperAxis (n+1) φ w =
      (c*z+d)^(2*(n+2)) * harmonicUpperAxis (n+1) φ z := by
  let γ := harmonicIntegralUnit ℝ a b c d det
  have hd : (a:ℝ)*d-b*c = 1 := by exact_mod_cast det
  have pos := (harmonic_slash_factor γ a b c d rfl hd z hz).2.2.1
  have law := harmonic_upper_slash (n+1) φ arch 1 γ a b c d rfl hd z hz
  have unit : (1,1) = (1 : TraceGroup ℚ) := rfl
  have eq : (1,fun _ => realClass γ) * harmonicRealLift (z-Complex.I) =
      (1,fun _ => realClass γ * (harmonicAffine (z-Complex.I))⁻¹) := by
    simp [harmonicRealLift]
    rfl
  rw [eq,act (fun _ => (harmonicAffine (z-Complex.I))⁻¹)] at law
  constructor
  · simpa using pos
  simpa only [Complex.ofReal_intCast,unit,quotientRight_one,harmonicUpperAxis,harmonicRealLift,
    show 2*(n+1)+2 = 2*(n+2) by omega,show 2*(n+1)+1+1 = 2*(n+2) by omega] using law

variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) ν)
local notation "R" => traceRight (finitePGLHaar ℚ) ν
variable (Nlev : ℕ) (D : ℤ) (hN : Squarefree Nlev) (hD : rationalFundamental D)
local notation "S" => patternPrimes Nlev D
local notation "B₀" => D.natAbs.primeFactors
local notation "W" => harmonicRatPlace



local notation "E" => harmonicRatSupport Nlev D
variable (A : ∀ w : P, HarmonicKirillovData w)
local notation "M" => (fun w => harmonicKirillovPlace w (A w))
variable (J : ∀ w, MixedFamily w (harmonicKirillovPlace w (A w)))
variable {ι : Type} (component : ∀ w, ι → (harmonicKirillovPlace w (A w)).D.Ω)
local notation "k" => (fun n : ℕ => fun _ : InfinitePlace ℚ => 2*(n+1)+1)
local notation "u₀" => (fun (i : ι) (v : E) => harmonicAxisNew M J (fun w => component w i) v)
local notation "u₂" => (fun (i : ι) (v : E) => (‖u₀ i v‖ : ℂ)⁻¹ • u₀ i v)

theorem harmonic_packet_modular
    (n : ℕ) {L₀ : Finset ι} (a : L₀)
    {B : Set (Ideal (𝓞 ℚ))} {K : ℝ} {r : Places B K → ℕ} {x : ι → Places B K → ℝ}
    (Q : PacketModel E mixedTraceChar (fun w _ => M w) (fun w _ => component w)
      L₀ r x ν (k n) H)
    (hr : Q.ρ = R) (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ B)
    (model : ∀ j, harmonicDiskModel (ν j) (k n j))
    (cond : ∀ w, ((J w).label (component w a.val)).1 = Nlev.factorization (harmonicRatNorm w))
    (v : harmonicFiniteSmooth ν (k n)) (eq : v.val = Q.vector a (u₂ a.val))

    (first : harmonicAxisPositive (harmonicUpperAxis (n+1) (harmonicRealization ν (k n) v)) 1 ≠ 0) :
    let f := harmonicUpperAxis (n+1) (harmonicRealization ν (k n) v)
    let c₁ := harmonicAxisPositive f 1
    let F := fun z : U₀ => f z.val / c₁
    let coeff := fun m => harmonicAxisPositive f m / c₁
    DifferentiableOn ℂ (fun z => f z / c₁) {z : ℂ | 0 < z.im} ∧
    coeff 1 = 1 ∧
    (∀ z : U₀, HasSum (fun m : ℕ => coeff (m+1) *
      Complex.exp (2*Real.pi*Complex.I*((m:ℂ)+1)*z.val)) (F z)) ∧
    ∀ a b c d : ℤ, a*d-b*c = 1 → (Nlev:ℤ) ∣ c → ∀ z : U₀,
      let w := (a*z.val+b)/(c*z.val+d)
      ∃ hw : 0 < w.im, f w = (c*z.val+d)^(2*(n+2)) * f z.val ∧
        F ⟨w,hw⟩ = (c*z.val+d)^(2*(n+2)) * F z := by
  intro f c₁ F coeff
  have arch := harmonic_realization_point ν (k n) v
  have law (a₀ b c d : ℤ) (det : a₀*d-b*c = 1) (hc : (Nlev:ℤ) ∣ c) :=
    harmonic_integral_upper n _ arch a₀ b c d det
      (harmonic_packet_integral_action ν Nlev D A J component n a Q hr bad model cond v eq
        a₀ b c d det hc)
  have hol := harmonic_upper_hol (n+1) _ arch
  refine ⟨hol.div_const c₁,div_self first,?_,?_⟩
  · intro z
    have per : Function.Periodic f 1 := by
      intro y
      by_cases hy : 0 < y.im
      · simpa [f] using (law 1 1 0 1 (by norm_num) (dvd_zero _) y hy).2
      have h : Real.sqrt y.im = 0 := Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hy)
      simp [f,harmonicUpperAxis,h]
    have hz := harmonic_strip_zero _ per (harmonic_upper_strip ν (n+1) v)
    have hs := harmonic_taylor_expansion f per hol hz z.val z.property
    have h0 : harmonicTaylor f 0 = 0 := by
      simp [harmonicTaylor,f,cuspFunction_zero_of_zero_at_inf one_pos hz]
    let b := fun m : ℕ => harmonicTaylor f m * qParam 1 z.val ^ m
    have tail : HasSum (fun m : ℕ => harmonicTaylor f (m+1) * qParam 1 z.val ^ (m+1)) (f z.val) := by
      change HasSum (fun m : ℕ => b (m+1)) (f z.val)
      rw [hasSum_nat_add_iff]
      simpa only [b,sum_range_one,h0,zero_mul,add_zero] using hs
    convert tail.div_const (c₁) using 1
    funext m
    rw [harmonic_taylor_positive f (Nat.succ_pos m)]
    have pow : qParam 1 z.val ^ (m+1) = Complex.exp (2*Real.pi*Complex.I*((m:ℂ)+1)*z.val) := by
      unfold qParam
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [pow]
    dsimp only [f]
    ring

  · intro a₀ b c d det hc z w
    obtain ⟨hw,h⟩ := law a₀ b c d det hc z.val z.property
    exact ⟨hw,h,by dsimp only [F,w,f]; rw [h,mul_div_assoc]⟩

end QuadraticTwists.Hilbert.Hecke
