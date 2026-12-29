import HilbertHarmonicAxisMatrix
import Mathlib.Analysis.NormedSpace.FunctionSeries

/-! §30, lines 7036–7046. Analytic inputs to the rational sign
calculation from pointwise Fourier expansion and Fricke covariance. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Filter Asymptotics MeasureTheory
open scoped Topology Classical
set_option maxHeartbeats 1200000

variable {F : ℝ → ℂ} {a : ℕ → ℂ} {r : ℕ} {N : ℝ} {e : ℂ}

def harmonicFourierTerm (a : ℕ → ℂ) (i : ℕ) (t : ℝ) : ℂ :=
  a i * Real.exp (-(2*Real.pi*((i:ℝ)+1))*t)

def harmonicFourierAxis (a : ℕ → ℂ) (F : ℝ → ℂ) : Prop :=
  ∀ t ∈ Set.Ioi (0:ℝ), HasSum (fun i => harmonicFourierTerm a i t) (F t)

/-- Compare with the expansion at a smaller height, saving a common
exponential factor from the missing constant term. -/
theorem harmonic_axis_term_bound (a : ℕ → ℂ) (i : ℕ) {x t : ℝ} (h : x ≤ t) :
    ‖harmonicFourierTerm a i t‖ ≤
      ‖harmonicFourierTerm a i x‖ * Real.exp (-(2*Real.pi)*(t-x)) := by
  simp only [harmonicFourierTerm, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [mul_assoc ‖a i‖, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  nlinarith [show 0 ≤ Real.pi * i * (t-x) by
    exact mul_nonneg (by positivity) (sub_nonneg.mpr h)]

theorem harmonic_axis_continuous (h : harmonicFourierAxis a F) :
    ContinuousOn F (Set.Ioi 0) := by
  intro x hx
  obtain ⟨y,hy,hyx⟩ := exists_between (show 0 < x from hx)
  have hc : ContinuousOn (fun t => ∑' i, harmonicFourierTerm a i t) (Set.Ioi y) := by
    refine continuousOn_tsum (fun i => ?_) (h y hy).summable.norm ?_
    · unfold harmonicFourierTerm
      fun_prop
    intro i t ht
    have he : Real.exp (-(2*Real.pi)*(t-y)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (by have := Real.pi_pos; linarith) (sub_nonneg.mpr (le_of_lt ht)))
    exact (harmonic_axis_term_bound a i (le_of_lt ht)).trans
      (mul_le_of_le_one_right (norm_nonneg _) he)
  have hc' : ContinuousOn F (Set.Ioi y) :=
    hc.congr fun t ht => (h t (hy.trans ht)).tsum_eq.symm
  exact (hc'.continuousAt (isOpen_Ioi.mem_nhds hyx)).continuousWithinAt

theorem harmonic_axis_rapid (h : harmonicFourierAxis a F) (s : ℝ) :
    F =O[atTop] (· ^ s) := by
  refine IsBigO.trans ?_ (isLittleO_exp_neg_mul_rpow_atTop
    (show 0 < 2*Real.pi by positivity) s).isBigO
  let C := ∑' i, ‖harmonicFourierTerm a i 1‖
  refine isBigO_iff.mpr ⟨C * Real.exp (2*Real.pi), ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  rw [(h t (lt_of_lt_of_le zero_lt_one ht)).tsum_eq.symm,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc, ← Real.exp_add,
    show 2*Real.pi + -(2*Real.pi)*t = -(2*Real.pi)*(t-1) by ring]
  unfold C
  rw [← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm (h t (lt_of_lt_of_le zero_lt_one ht)).summable.norm).trans
    (((h t (lt_of_lt_of_le zero_lt_one ht)).summable.norm).tsum_le_tsum
      (fun i => harmonic_axis_term_bound a i ht) ((h 1 (by simp)).summable.norm.mul_right _))

theorem harmonic_axis_cusp (h : harmonicFourierAxis a F) (hn : 0 < N)
    (fr : harmonicFrickeAxis F N r e) (s : ℝ) :
    F =O[𝓝[>] 0] (· ^ s) := by
  let u := fun t : ℝ => (N*t)⁻¹
  have hu : Tendsto u (𝓝[>] 0) atTop := by
    simpa [u,mul_inv,mul_comm] using tendsto_inv_nhdsGT_zero.const_mul_atTop (inv_pos.mpr hn)
  obtain ⟨C,hC⟩ := isBigO_iff.mp ((harmonic_axis_rapid h (-s-↑(2*r:ℕ))).comp_tendsto hu)
  refine isBigO_iff.mpr ⟨‖e * (N:ℂ)^r‖ * C * N^s,?_⟩
  filter_upwards [hC,self_mem_nhdsWithin] with t ht htp
  have ht' : 0 < t := htp
  have hp : 0 < u t := by unfold u; positivity
  have eq : (N * u t)⁻¹ = t := by unfold u; field_simp
  have he := fr (u t) hp
  rw [eq] at he
  simp only [Function.comp_apply, Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le] at ht
  rw [he,norm_mul,norm_mul,norm_pow,norm_mul Complex.I,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_of_nonneg hp.le,Real.norm_of_nonneg (Real.rpow_pos_of_pos ht' _).le]
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_
  have heq : (u t)^(2*r) * (u t)^(-s-↑(2*r:ℕ)) = N^s*t^s := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hp, show (↑(2*r:ℕ):ℝ) + (-s-↑(2*r:ℕ)) = -s by ring,
      ← Real.mul_rpow hn.le ht'.le]
    unfold u
    rw [Real.inv_rpow (by positivity),Real.rpow_neg (by positivity),inv_inv]
  rw [mul_assoc (_ * C), ← heq]
  ring

/-- Remove the gamma factor using its entire reciprocal, including
at nonpositive integral Mellin arguments. -/
def harmonicAxisContinuation (F : ℝ → ℂ) (r : ℕ) (z : ℂ) : ℂ :=
  let u := z + ((r:ℂ)-1/2)
  (↑(2*Real.pi:ℝ):ℂ)^u * (Complex.Gamma u)⁻¹ * mellin F u

theorem harmonic_axis_entire (h : harmonicFourierAxis a F) (hn : 0 < N)
    (fr : harmonicFrickeAxis F N r e) :
    Differentiable ℂ (harmonicAxisContinuation F r) := by
  have hm : Differentiable ℂ (mellin F) := fun u =>
    mellin_differentiableAt_of_isBigO_rpow
      ((harmonic_axis_continuous h).locallyIntegrableOn measurableSet_Ioi)
      (harmonic_axis_rapid h (-(u.re+1))) (by linarith)
      (harmonic_axis_cusp h hn fr (-(u.re-1))) (by linarith)
  have hp : Differentiable ℂ (fun u : ℂ => (↑(2*Real.pi:ℝ):ℂ)^u) := fun u =>
    differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (by positivity)))
  have hu : Differentiable ℂ (fun z : ℂ => z + ((r:ℂ)-1/2)) := by fun_prop
  exact ((hp.mul Complex.differentiable_one_div_Gamma).mul hm).comp hu

theorem harmonic_axis_series (h : harmonicFourierAxis a F)
    {z w : ℂ} (hz : 1 < z.re)
    (hd : HasSum (fun i => a i / (↑((i:ℝ)+1):ℂ)^(z+((r:ℂ)-1/2))) w) :
    harmonicAxisContinuation F r z = w := by
  let u := z + ((r:ℂ)-1/2)
  have hu : 0 < u.re := by
    unfold u
    simp
    linarith [Nat.cast_nonneg (α:=ℝ) r]
  have hg := Complex.Gamma_ne_zero_of_re_pos hu
  have hp : (↑(2*Real.pi:ℝ):ℂ)^u ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (by positivity)))
  change (↑(2*Real.pi:ℝ):ℂ)^u * (Complex.Gamma u)⁻¹ * mellin F u = w
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat] at hp
  rw [harmonic_mellin_unfold (a:=a) h hu hd]
  field_simp
  ring

/-- The canonical entire continuation satisfies the complete analytic
input. Only convergence on some half-plane is used, with no specified
continuation of the original series. -/
theorem harmonic_axis_data_series (h : harmonicFourierAxis a F) (hn : 0 < N)
    (fr : harmonicFrickeAxis F N r e) (B : ℝ)
    (dir : ∀ z : ℂ, B < z.re → Summable
      (fun i => a i / (↑((i:ℝ)+1):ℂ)^(z+((r:ℂ)-1/2)))) :
    harmonicAxisData F r (harmonicAxisContinuation F r) := by
  refine ⟨(harmonic_axis_continuous h).locallyIntegrableOn measurableSet_Ioi,
    harmonic_axis_rapid h, harmonic_axis_cusp h hn fr, harmonic_axis_entire h hn fr,
    a, max 1 B, h, ?_⟩
  intro z hz
  obtain ⟨h1,hB⟩ := max_lt_iff.mp hz
  have d := (dir z hB).hasSum
  rw [harmonic_axis_series h h1 d]
  exact d

theorem harmonic_axis_data_given (h : harmonicFourierAxis a F) (hn : 0 < N)
    (fr : harmonicFrickeAxis F N r e) {L : ℂ → ℂ} (hL : Differentiable ℂ L)
    (B : ℝ) (dir : ∀ z : ℂ, B < z.re → HasSum
      (fun i => a i / (↑((i:ℝ)+1):ℂ)^(z+((r:ℂ)-1/2))) (L z)) :
    harmonicAxisData F r L :=
  ⟨(harmonic_axis_continuous h).locallyIntegrableOn measurableSet_Ioi,
    harmonic_axis_rapid h, harmonic_axis_cusp h hn fr, hL, a, B, h, dir⟩

open NumberField Finset Real
set_option synthInstance.maxHeartbeats 250000
local notation "P" => FinitePlace ℚ
local notation "G" => TraceGroup ℚ
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL ℚ))
local notation "p" => harmonicRatNorm

variable {τ : ∀ v : P, fieldAt v → ℂ} {d : P → ℕ}
    (M : ∀ v, TracePlace v (τ v) (d v)) (J : ∀ v, MixedFamily v (M v))
    (σ : ∀ v, (M v).D.Ω) (E : Finset P)
local notation "c₀" => (fun v : P => Prod.fst (MixedFamily.label (J v) (σ v)))
local notation "u₀" => (fun v : E => harmonicAxisNew M J σ v)
local notation "w₀" => (fun v : E => harmonicAxisW M J σ v)
variable (Φ : TraceQuotient ℚ → MultilinearMap ℂ (fun v : E => (M v).D.X (σ v)) ℂ)

/-- The actual normalized tensor evaluation gives both the entire
series continuation and F611 equation without an analytic L-function input. -/
theorem harmonic_axis_adelic_series
    (outside : ∀ g : G, ∀ y ∈ omittedUnits E, Φ (q (g*(y,1))) u₀ = Φ (q g) u₀)
    (act : ∀ (g : G) (v : E) (m : InvertibleAt v.val),
      Φ (q (g * harmonicInsert v.val m)) u₀ =
      Φ (q g) (Function.update (β := fun v : E => (M v).D.X (σ v)) u₀ v
        ((M v).D.ρ (σ v) ((M v).H.e (projAt v.val m))
        (harmonicAxisNew M J σ v))))
    (n : ℕ)
    (weight : harmonicArchPoint (fun _ => 2*n+1) (fun y => Φ y u₀))
    (unram : ∀ v ∉ E, ((J v).label (σ v)).1 = 0)
    (hf : harmonicFourierAxis a (fun t => harmonicAxisEval M σ E Φ n t u₀))
    (B : ℝ) (dir : ∀ z : ℂ, B < z.re → Summable
      (fun i => a i / (↑((i:ℝ)+1):ℂ)^(z+((↑(n+1:ℕ):ℂ)-1/2)))) :
    let f := fun t => harmonicAxisEval M σ E Φ n t u₀
    let L := harmonicAxisContinuation f (n+1)
    harmonicAxisData f (n+1) L ∧
    harmonicStandardFE 1 (fun a : Nat.Primes => a.val) (fun _ : Unit => 2*(n+1))
      (fun a => (J (harmonicRatPlace a.val)).label (σ (harmonicRatPlace a.val))) L := by
  intro f L
  let C := ∏ v ∈ E, (p v:ℝ)^(c₀ v)
  have hc : 0 < C :=
    prod_pos fun v _ => pow_pos (by exact_mod_cast (harmonic_rat_prime v).pos) _
  have fr : harmonicFrickeAxis f C (n+1)
      (∏ v ∈ E, (labelSign ((J v).label (σ v)).2:ℂ)) := by
    intro t ht
    refine (harmonic_axis_covariance M J σ E Φ outside act n weight t ht).trans ?_
    rw [harmonic_axis_local_product]
    unfold C f
    ring
  have dat := harmonic_axis_data_series hf hc fr B dir
  exact ⟨dat,harmonic_axis_adelic_fe M J σ E Φ outside act n weight unram L dat⟩

end QuadraticTwists.Hilbert.Hecke
