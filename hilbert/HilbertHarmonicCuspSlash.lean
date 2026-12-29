import HilbertHarmonicIntegralLevel
import HilbertHarmonicUpperSlash

/-! §30, lines 7022–7035. Period and decay at arbitrary integral cusps. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Set Complex
open scoped Classical Topology
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  finitePGLHaar_isHaar
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 40000
local notation "G" => TraceGroup ℚ
local notation "Q" => TraceQuotient ℚ
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL ℚ))
open Filter Function.Periodic
local notation "I∞" => comap Complex.im atTop
local notation "lift" => (fun (γ : RealMatˣ) => ((1,fun _ => realClass γ) : G))

def harmonicCuspLift (n : ℕ) (φ : Q → ℂ) (γ : RealMatˣ) (z : ℂ) :=
  ((Real.sqrt z.im:ℂ)^(2*n+2))⁻¹ * φ (q (lift γ * harmonicRealLift (z-I)))

theorem harmonic_cusp_conjugate (N : ℕ) (a b c d : ℤ) (det : a*d-b*c = 1) :
    ∃ A B C D : ℤ, ∃ hd : A*D-B*C = 1, (N:ℤ) ∣ C ∧
      harmonicIntegralUnit ℝ a b c d det * axisUnit (N:ℝ) =
        harmonicIntegralUnit ℝ A B C D hd * harmonicIntegralUnit ℝ a b c d det := by
  let γ := harmonicIntegralUnit ℝ a b c d det
  let A := 1-(N:ℤ)*a*c
  let B := (N:ℤ)*a^2
  let C := (N:ℤ)*(-(c^2))
  let D := 1+(N:ℤ)*a*c
  have hd : A*D-B*C = 1 := by unfold A B C D; ring
  let δ := harmonicIntegralUnit ℝ A B C D hd
  have prod : γ * axisUnit (N:ℝ) = δ * γ := by
    apply Units.ext
    rw [Units.val_mul,Units.val_mul]
    have h : (a:ℝ)*d-b*c = 1 := by exact_mod_cast det
    have mat : (!![(a:ℝ),b;c,d] : RealMat) * !![1,(N:ℝ);0,1] =
        !![(A:ℝ),B;C,D] * (!![(a:ℝ),b;c,d] : RealMat) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,A,B,C,D]
      · ring
      · linear_combination -((N:ℝ)*a) * h
      · ring
      · linear_combination -((N:ℝ)*c) * h
    exact mat
  exact ⟨A,B,C,D,hd,⟨-(c^2),rfl⟩,prod⟩
theorem harmonic_periodic_strip_zero (f : ℂ → ℂ) (N : ℕ) (hN : 0 < N)
    (per : Function.Periodic f (N:ℂ))
    (bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ z.im → |z.re| ≤ N →
      ‖f z‖ ≤ C / Real.sqrt z.im) : ZeroAtFilter I∞ f := by
  obtain ⟨C,_,hc⟩ := bound
  have ht : Tendsto Complex.im I∞ atTop := tendsto_comap
  have hsq : Tendsto (fun z : ℂ => Real.sqrt z.im) I∞ atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [ht.eventually (eventually_ge_atTop (b^2))] with z hz
    exact Real.le_sqrt_of_sq_le hz
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun z => norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop (a:=C) hsq)
  filter_upwards [ht.eventually (eventually_ge_atTop (1:ℝ))] with z hz
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  let w := z - (↑⌊z.re/N⌋:ℂ)*(N:ℂ)
  have hw : w.im = z.im := by simp [w]
  have hr : w.re = Int.fract (z.re/N) * N := by
    simp only [w,sub_re,mul_re,Complex.intCast_re,Complex.natCast_re,Complex.intCast_im,
      zero_mul,sub_zero,Int.fract,sub_mul,div_mul_cancel₀ _ hn.ne']
  have h : |w.re| ≤ N := by
    rw [hr,abs_of_nonneg (mul_nonneg (Int.fract_nonneg _) hn.le)]
    exact mul_le_of_le_one_left hn.le (Int.fract_lt_one _).le
  have e := hc w (hw.symm ▸ hz) h
  rw [hw,show f w = f z from per.sub_int_mul_eq _] at e
  exact e

variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure] (n : ℕ)
local notation "V" => harmonicFiniteSmooth ν (fun _ => 2*n+1)
local notation "realize" => harmonicRealization ν (fun _ => 2*n+1)

theorem harmonic_cusp_strip (v : V) (γ : RealMatˣ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ z.im → |z.re| ≤ N →
      ‖harmonicCuspLift n (realize v) γ z‖ ≤ C / Real.sqrt z.im := by
  let j := Rat.infinitePlace
  have cont : Continuous (fun x => lift γ * harmonicRealShift x) :=
    continuous_const.mul harmonic_real_shift_cont
  obtain ⟨C,hC,hg⟩ := harmonic_realization_growth ν (fun _ => 2*n+1) v j
    ((isCompact_Icc (a:=-(N:ℝ)) (b:=N)).image cont)
  refine ⟨C,hC,fun z hz hx => ?_⟩
  have hy : 1 ≤ Real.sqrt z.im := by simpa using Real.sqrt_le_sqrt hz
  have hp : 0 < Real.sqrt z.im := zero_lt_one.trans_le hy
  rw [harmonicCuspLift,harmonic_strip_lift j (zero_lt_one.trans_le hz),← mul_assoc,
    norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg hp.le]
  refine (mul_le_mul_of_nonneg_left (hg _ hy _ ⟨_,abs_le.mp hx,rfl⟩) (by positivity)).trans ?_
  rw [inv_mul_le_iff₀ (pow_pos hp _),← mul_div_assoc,le_div_iff₀ hp]
  have hpow := pow_le_pow_right₀ hy (show 2 ≤ 2*n+2 by omega)
  calc
    _ = Real.sqrt z.im ^ 2 * C := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow hC
theorem harmonic_cusp_period (n N : ℕ) (φ : Q → ℂ)
    (lev : ∀ a b c d : ℤ, ∀ det : a*d-b*c = 1, (N:ℤ) ∣ c →
      ∀ g : InfinitePlace ℚ → RealPGL,
        φ (q (1,fun j => realClass (harmonicIntegralUnit ℝ a b c d det) * g j)) = φ (q (1,g)))
    (a b c d : ℤ) (det : a*d-b*c = 1) :
    Function.Periodic (harmonicCuspLift n φ (harmonicIntegralUnit ℝ a b c d det)) (N:ℂ) := by
  let γ := harmonicIntegralUnit ℝ a b c d det
  obtain ⟨A,B,C,D,hd,hc,prod⟩ := harmonic_cusp_conjugate N a b c d det
  let δ := harmonicIntegralUnit ℝ A B C D hd
  have move : realClass γ * realClass (axisUnit (N:ℝ)) = realClass δ * realClass γ :=
    (map_mul realClass γ (axisUnit (N:ℝ))).symm.trans
      ((congrArg realClass prod).trans (map_mul realClass δ γ))
  have key (s : ℂ) :
      φ (q (lift γ * (harmonicRealShift N * harmonicRealLift s))) =
      φ (q (lift γ * harmonicRealLift s)) := by
    have eq : lift γ * (harmonicRealShift N * harmonicRealLift s) =
        (1,fun _ => realClass δ * (realClass γ * (harmonicAffine s)⁻¹)) := by
      apply Prod.ext
      · simp [harmonicRealShift,harmonicRealLift]
      funext j
      change realClass γ * (realClass (axisUnit (N:ℝ)) * (harmonicAffine s)⁻¹) = _
      exact (mul_assoc _ _ _).symm.trans ((congrArg (· * (harmonicAffine s)⁻¹) move).trans
        (mul_assoc _ _ _))
    have eq₂ : lift γ * harmonicRealLift s = (1,fun _ => realClass γ * (harmonicAffine s)⁻¹) := by
      apply Prod.ext
      · exact one_mul _
      rfl
    rw [eq,eq₂]
    exact lev A B C D hd hc (fun _ => realClass γ * (harmonicAffine s)⁻¹)
  intro z
  unfold harmonicCuspLift
  rw [add_im,natCast_im,add_zero]
  by_cases h : 0 < z.im
  · have hs : z-I ∈ harmonicUpper := by change 0 < 1+(z-I).im; simpa using h
    have p : z+(N:ℂ)-I = z-I+((N:ℝ):ℂ) := by push_cast; ring
    rw [p,harmonic_real_lift_add _ hs,key]
  simp [Real.sqrt_eq_zero_of_nonpos (not_lt.mp h)]

theorem harmonic_cusp_slash (v : V) (N : ℕ) (hN : 0 < N)
    (lev : ∀ a b c d : ℤ, ∀ det : a*d-b*c = 1, (N:ℤ) ∣ c →
      ∀ g : InfinitePlace ℚ → RealPGL,
        realize v (q (1,fun j => realClass (harmonicIntegralUnit ℝ a b c d det) * g j)) =
          realize v (q (1,g)))
    (a b c d : ℤ) (det : a*d-b*c = 1) (r : ℂ) :
    let f := fun z => harmonicUpperAxis n (realize v) z / r
    let slash := fun z : ℂ => f ((a*z+b)/(c*z+d)) / (c*z+d)^(2*n+2)
    (∀ z : ℂ, 0 < z.im → slash (z+N) = slash z) ∧ ZeroAtFilter I∞ slash := by
  intro f slash
  let γ := harmonicIntegralUnit ℝ a b c d det
  let F := harmonicCuspLift n (realize v) γ
  have per : Function.Periodic F (N:ℂ) := harmonic_cusp_period n N _ lev a b c d det
  have zero := harmonic_periodic_strip_zero F N hN per (harmonic_cusp_strip ν n v γ N)
  have eq (z : ℂ) (hz : 0 < z.im) : slash z = F z / r := by
    have hd : (a:ℝ)*d-b*c = 1 := by exact_mod_cast det
    have ne := (harmonic_slash_factor γ a b c d rfl hd z hz).1
    have h := harmonic_upper_slash n _ (harmonic_realization_point ν _ v) 1 γ a b c d rfl hd z hz
    have unit : (1,1) = (1 : TraceGroup ℚ) := rfl
    simp only [Complex.ofReal_intCast,unit,quotientRight_one] at h ne
    unfold slash f
    rw [h,div_right_comm,mul_div_cancel_left₀ _ (pow_ne_zero _ ne)]
    rfl
  constructor
  · intro z hz
    rw [eq _ (by simpa using hz),eq z hz,per z]
  have lim : Tendsto (fun z => F z / r) I∞ (nhds 0) := by
    simpa using (show Tendsto F I∞ (nhds 0) from zero).div_const r
  exact lim.congr' ((tendsto_comap (f:=Complex.im) (x:=atTop)).eventually
    (eventually_gt_atTop (0:ℝ)) |>.mono fun z hz => (eq z hz).symm)

local notation "P" => FinitePlace ℚ
attribute [local instance] localMeas localBorel localProper hHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) ν)
local notation "R" => traceRight (finitePGLHaar ℚ) ν
variable (Nlev : ℕ) (D : ℤ) (hN : Squarefree Nlev) (hD : rationalFundamental D)
local notation "E" => harmonicRatSupport Nlev D
variable (A : ∀ w : P, HarmonicKirillovData w)
local notation "M" => (fun w => harmonicKirillovPlace w (A w))
variable (J : ∀ w, MixedFamily w (harmonicKirillovPlace w (A w)))
variable {ι : Type} (component : ∀ w, ι → (harmonicKirillovPlace w (A w)).D.Ω)
local notation "k" => (fun n : ℕ => fun _ : InfinitePlace ℚ => 2*(n+1)+1)
local notation "u₀" => (fun (i : ι) (v : E) => harmonicAxisNew M J (fun w => component w i) v)
local notation "u₂" => (fun (i : ι) (v : E) => (‖u₀ i v‖ : ℂ)⁻¹ • u₀ i v)

theorem harmonic_packet_cusp_slash
    (n : ℕ) {L₀ : Finset ι} (a : L₀)
    {B : Set (Ideal (𝓞 ℚ))} {K : ℝ} {r : Places B K → ℕ} {x : ι → Places B K → ℝ}
    (Q₀ : PacketModel E mixedTraceChar (fun w _ => M w) (fun w _ => component w)
      L₀ r x ν (k n) H)
    (hr : Q₀.ρ = R) (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ B)
    (model : ∀ j, harmonicDiskModel (ν j) (k n j))
    (cond : ∀ w, ((J w).label (component w a.val)).1 = Nlev.factorization (harmonicRatNorm w))
    (v : harmonicFiniteSmooth ν (k n)) (eq : v.val = Q₀.vector a (u₂ a.val))
    (hpos : 0 < Nlev) (a₀ b₀ c₀ d₀ : ℤ) (det : a₀*d₀-b₀*c₀ = 1) :
    let F := harmonicUpperAxis (n+1) (harmonicRealization ν (k n) v)
    let f := fun z => F z / harmonicAxisPositive F 1
    let slash := fun z : ℂ => f ((a₀*z+b₀)/(c₀*z+d₀)) / (c₀*z+d₀)^(2*(n+2))
    (∀ z : ℂ, 0 < z.im → slash (z+Nlev) = slash z) ∧ ZeroAtFilter I∞ slash := by
  intro F f slash
  have act := harmonic_packet_integral_action ν Nlev D A J component n a Q₀ hr bad model cond v eq
  simpa only [slash,f,F,show 2*(n+2) = 2*(n+1)+2 by omega] using
    harmonic_cusp_slash ν (n+1) v Nlev hpos act a₀ b₀ c₀ d₀ det (harmonicAxisPositive F 1)

end QuadraticTwists.Hilbert.Hecke
