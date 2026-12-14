import QuadraticTwists.Gaussian
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Positive and signed tilts of short-sum moments (§16)

The generic probability theorem used as an external premise is stated
in MethodOfMoments. All square tilts, polarization, conditioning and the
passage to a central-logarithm rectangle are deductions. The prime-sum
moment asymptotics are arithmetic obligations, not standard inputs.
-/
noncomputable section
open Real Finset Filter Topology
open scoped Classical

namespace QuadraticTwists.Gaussian
open Projection

/-- Standard normal moments by integration by parts. -/
def wick : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | j+2 => ((j:ℝ)+1) * wick j

variable {n : ℕ → ℕ}

def mon (x y : Vector n) (a b : ℕ) : Vector n :=
  fun k i => (x k i)^a * (y k i)^b

def region (x y : Vector n) (I : Box) (ξ : ℝ) : Event n :=
  fun k => (univ.filter fun i => I.l + ξ < x k i ∧ x k i < I.u - ξ) ∩
    (univ.filter fun i => I.r + ξ < y k i ∧ y k i < I.s - ξ)

def limitMass (I : Box) (ξ : ℝ) := γ I.l I.u ξ * γ I.r I.s ξ

def Valid (I : Box) (ξ : ℝ) :=
  I.l + ξ < I.u - ξ ∧ I.r + ξ < I.s - ξ

/-- External standard theorem. The two-dimensional method of moments
for probabilities with independent standard normal target, restricted
to bounded open rectangles with ordered endpoints. This follows by the
binomial theorem on projections, normal moment determinacy, the
Fréchet–Shohat and Cramér–Wold theorems and the continuity-set theorem. -/
def MethodOfMoments : Prop :=
  ∀ {N : ℕ → ℕ} (p : Laws N) (x y : Vector N),
    (∀ a b, Tendsto (fun k => (p k).avg (mon x y a b k)) atTop (𝓝 (wick a * wick b))) →
    ∀ I ξ, Valid I ξ → Tendsto (fun k => (p k).mass (region x y I ξ k))
      atTop (𝓝 (limitMass I ξ))

def Mixed (μ : Laws n) (x y f : Vector n) (m : ℝ) : Prop :=
  ∀ a b, Tendsto (fun k => (μ k).avg (fun i => f k i * mon x y a b k i))
    atTop (𝓝 (m * (wick a * wick b)))

def Rectangles (μ : Laws n) (x y f : Vector n) (m : ℝ) : Prop :=
  ∀ I ξ, Valid I ξ → Tendsto
    (fun k => restricted (μ k) (region x y I ξ k) (f k)) atTop (𝓝 (m * limitMass I ξ))

def square (f : Vector n) : Vector n := fun k i => (f k i)^2
def plus (f g : Vector n) : Vector n := fun k i => f k i + g k i
def prod (f g : Vector n) : Vector n := fun k i => f k i * g k i

/-- On zero-mass rows the original law is retained. -/
def tilt {d : ℕ} (p : Law d) (f : Fin d → ℝ) (hf : ∀ i, 0 ≤ f i) : Law d :=
  if h : 0 < p.avg f then
    { w := fun i => p.w i * f i / p.avg f
      nonneg := fun i => div_nonneg (mul_nonneg (p.nonneg _) (hf _)) h.le
      total := by rw [← sum_div]; exact div_self h.ne' }
  else p

theorem tilt_avg {d : ℕ} (p : Law d) (f g : Fin d → ℝ) (hf : ∀ i, 0 ≤ f i)
    (h : 0 < p.avg f) :
    (tilt p f hf).avg g = p.avg (fun i => f i * g i) / p.avg f := by
  rw [tilt,dif_pos h]
  unfold Law.avg
  rw [Finset.sum_div]
  exact sum_congr rfl fun _ _ => by dsimp; ring

theorem tilt_mass {d : ℕ} (p : Law d) (f : Fin d → ℝ) (hf : ∀ i, 0 ≤ f i)
    (h : 0 < p.avg f) (D : Finset (Fin d)) :
    p.avg f * (tilt p f hf).mass D = restricted p D f := by
  rw [tilt,dif_pos h]
  unfold Law.mass restricted
  dsimp only
  rw [← sum_div,mul_div_cancel₀ _ h.ne']

variable {μ : Laws n} {x y f g : Vector n} {m s c₀ : ℝ}

theorem Mixed.total (h : Mixed μ x y f m) :
    Tendsto (fun k => (μ k).avg (f k)) atTop (𝓝 m) := by
  simpa [mon,wick] using h 0 0

/-- Passage from moments to rectangles for an unnormalized positive
density. The zero limit mass case uses only positivity. -/
theorem Mixed.positive (h : Mixed μ x y f m) (M : MethodOfMoments)
    (hf : ∀ k i, 0 ≤ f k i) : Rectangles μ x y f m := by
  intro I ξ hI
  have hn : 0 ≤ m := ge_of_tendsto' h.total (fun k =>
    sum_nonneg fun i _ => mul_nonneg ((μ k).nonneg _) (hf k i))
  rcases hn.eq_or_lt with hzero|hpos
  · rw [← hzero,zero_mul]
    have htot := h.total
    rw [← hzero] at htot
    exact squeeze_zero (fun k => sum_nonneg fun i _ =>
      mul_nonneg ((μ k).nonneg _) (hf k i))
      (fun k => sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
        mul_nonneg ((μ k).nonneg _) (hf k i)) htot
  let ν : Laws n := fun k => tilt (μ k) (f k) (hf k)
  have he := h.total.eventually_const_lt hpos
  have ht (a b : ℕ) : Tendsto (fun k => (ν k).avg (mon x y a b k)) atTop
      (𝓝 (wick a * wick b)) := by
    have hv := (h a b).div h.total hpos.ne'
    rw [mul_div_cancel_left₀ _ hpos.ne'] at hv
    exact hv.congr' (he.mono fun k hk =>
      (tilt_avg (μ k) (f k) (mon x y a b k) (hf k) hk).symm)
  exact (h.total.mul (M ν x y ht I ξ hI)).congr' (he.mono fun k hk =>
    tilt_mass (μ k) (f k) (hf k) hk _)

theorem Mixed.sum_square (hf : Mixed μ x y (square f) m) (hg : Mixed μ x y (square g) s)
    (hfg : Mixed μ x y (prod f g) c₀) :
    Mixed μ x y (square (plus f g)) (m+s+2*c₀) := by
  intro a b
  have h := ((hf a b).add (hg a b)).add ((hfg a b).const_mul 2)
  rw [show m*(wick a*wick b)+s*(wick a*wick b)+2*(c₀*(wick a*wick b)) =
      (m+s+2*c₀)*(wick a*wick b) by ring] at h
  apply h.congr
  intro k
  unfold Law.avg square plus prod
  rw [Finset.mul_sum, ← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- Recovery of a possibly signed product with no lower bound for
its limiting mass. -/
theorem Mixed.signed (hf : Mixed μ x y (square f) m) (hg : Mixed μ x y (square g) s)
    (hfg : Mixed μ x y (prod f g) c₀) (M : MethodOfMoments) :
    Rectangles μ x y (prod f g) c₀ := by
  intro I ξ hI
  have h1 := hf.positive M (fun _ _ => sq_nonneg _) I ξ hI
  have h2 := hg.positive M (fun _ _ => sq_nonneg _) I ξ hI
  have h3 := (hf.sum_square hg hfg).positive M (fun _ _ => sq_nonneg _) I ξ hI
  have h := ((h3.sub h1).sub h2).div_const 2
  rw [show ((m+s+2*c₀)*limitMass I ξ-m*limitMass I ξ-s*limitMass I ξ)/2 =
      c₀*limitMass I ξ by ring] at h
  apply h.congr
  intro k
  unfold restricted square plus prod
  rw [← sum_sub_distrib,← sum_sub_distrib,Finset.sum_div]
  exact sum_congr rfl fun _ _ => by ring


variable {X Y : Coordinate n} {v w t : Vector n}

theorem Mixed.square_limit (h : Mixed μ x y (square f) m) (M : MethodOfMoments)
    {I : Box} {ξ : ℝ} (hi : Valid I ξ) :
    Tendsto (fun k => (μ k).sq (region x y I ξ k) (f k))
      atTop (𝓝 (limitMass I ξ * m)) := by
  rw [mul_comm]
  exact h.positive M (fun _ _ => sq_nonneg _) I ξ hi

/-- For a probability law (for example normalized by a fixed local
test) only six nonnegative moment sequences are needed. The fourth
and third moments of the separate components are kept distinct. -/
structure Projected (μ : Laws n) (x y v w t : Vector n) : Prop where
  law : Mixed μ x y (fun _ _ => 1) 1
  v2 : Mixed μ x y (square v) (1+1/θ)
  w2 : Mixed μ x y (square w) (1+1/θ)
  both : Mixed μ x y (square (plus v w)) (4+2/θ)
  t2 : Mixed μ x y (square t) (4+2*c)
  all : Mixed μ x y (square (plus t (plus v w))) ((4+2/θ)+3*(4+2*c))

theorem region_limit (h : Mixed μ x y (fun _ _ => 1) 1) (M : MethodOfMoments)
    {I : Box} {ξ : ℝ} (hi : Valid I ξ) :
    Tendsto (fun k => (μ k).mass (region x y I ξ k)) atTop (𝓝 (limitMass I ξ)) := by
  simpa only [restricted,mul_one,one_mul,Law.mass] using
    h.positive M (fun _ _ => zero_le_one) I ξ hi

/-- A finite open rectangle in Theorem 1.2. Every polynomial test
in the two short variables occurs only against nonnegative squares.
The central-logarithm event is absent from all assumptions. -/
theorem joint (M : MethodOfMoments) (I : Box)
    (hx : X.Upper μ) (hy : Y.Upper μ) (hv : X.Smooth μ v) (hw : Y.Smooth μ w)
    (hm : Projected μ X.Z Y.Z v w t)
    {e : ℕ → ℝ} (hp : ∀ j, 0 < e j) (he : Tendsto e atTop (𝓝 0))
    (hi : ∀ j, Valid I (e j))
    (hc : ∀ j, 0 < limitMass I (e j) → ∃ A B : ℕ → ℝ,
      Tendsto A atTop (𝓝 1.26) ∧ Tendsto B atTop (𝓝 2.29) ∧
      ∀ᶠ k in atTop, Parts (μ k) (I.core X Y (e j) k) (t k) (A k) (B k)) :
    (Φ I.u - Φ I.l) * (Φ I.s - Φ I.r) * (1/10^16) ≤
      liminf (fun k => (μ k).mass (I.target X Y k)) atTop := by
  apply le_of_tendsto (((normal_limit he I.l I.u).mul
    (normal_limit he I.r I.s)).mul_const (1/10^16))
  refine Eventually.of_forall fun j => ?_
  change limitMass I (e j) * (1/10^16) ≤ _
  by_cases hz : 0 < limitMass I (e j)
  · obtain ⟨A,B,ha,hb,hb'⟩ := hc j hz
    have hr := region_limit hm.law M (hi j)
    have hpair := conditioned_pair (v := v) (w := w) (t := t) hz hr
      (hm.v2.square_limit M (hi j)) (hm.w2.square_limit M (hi j))
      (hm.both.square_limit M (hi j)) (hm.t2.square_limit M (hi j))
      (hm.all.square_limit M (hi j)) ha hb hb'
    exact rectangle_inner I hx hy hv hw (hp j) hr hpair
  · exact (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hz) (by positivity)).trans
      (mass_liminf (fun k => (μ k).mass_nonneg (I.target X Y k))
        (fun k => (μ k).mass_le_one _) (Eventually.of_forall fun k => (μ k).mass_nonneg _))


/-- The mixed local density domination in §16. The variables a and b are
the signed reciprocal square roots of the primes in the application.
A denotes the set of factors retained after removing the monomial primes.
The majorant C only uses the larger fixed product. -/
theorem density_product {ι : Type*} [DecidableEq ι] {A P : Finset ι} (hap : A ⊆ P)
    (a b r s : ι → ℝ) (ha : ∀ i ∈ P, (a i)^2 < 1)
    (hb : ∀ i ∈ P, (b i)^2 < 1) {C : ℝ}
    (hc : ∏ i ∈ P, ((1-a i*b i)/√((1-a i^2)*(1-b i^2))) ≤ C) :
    (∏ i ∈ A, ((1-a i*b i)*r i*s i))^2 ≤
    C^2 * (∏ i ∈ A, ((1-a i^2)*r i^2)) * (∏ i ∈ A, ((1-b i^2)*s i^2)) := by
  let d := fun i => (1-a i*b i)/√((1-a i^2)*(1-b i^2))
  have hd (i : ι) (hi : i ∈ P) : 1 ≤ d i :=
    density_ratio_ge_one _ _ (ha i hi) (hb i hi)
  have he : ∏ i ∈ A, d i ≤ C := by
    refine le_trans ?_ hc
    have hP : P.filter (· ∈ A) = A := by ext; simp only [mem_filter, and_iff_right_of_imp (fun h => hap h)]
    change (∏ i ∈ A, d i) ≤ ∏ i ∈ P, d i
    rw [← hP,prod_filter]
    apply Finset.prod_le_prod
    · intro i hi
      split
      · exact zero_le_one.trans (hd i hi)
      · norm_num
    · intro i hi
      split
      · exact le_rfl
      exact hd i hi
  have hn : 0 ≤ ∏ i ∈ A, d i := prod_nonneg fun i hi =>
    zero_le_one.trans (hd i (hap hi))
  have hl : 0 ≤ ∏ i ∈ A, ((1-a i^2)*r i^2) := prod_nonneg fun i hi =>
    mul_nonneg (sub_nonneg.mpr (ha i (hap hi)).le) (sq_nonneg _)
  have hr : 0 ≤ ∏ i ∈ A, ((1-b i^2)*s i^2) := prod_nonneg fun i hi =>
    mul_nonneg (sub_nonneg.mpr (hb i (hap hi)).le) (sq_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn he 2) hl) hr)
  rw [← prod_pow,← prod_pow,← prod_mul_distrib,← prod_mul_distrib]
  apply le_of_eq
  apply prod_congr rfl
  intro i hi
  have h : 0 < (1-a i^2)*(1-b i^2) :=
    mul_pos (sub_pos.mpr (ha i (hap hi))) (sub_pos.mpr (hb i (hap hi)))
  unfold d
  rw [div_pow,sq_sqrt h.le]
  field_simp
  ring

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

/-- Pointwise supporting inequality for an arbitrary mixed density. -/
theorem density_point {C d u v x y α β : ℝ}
    (hc : 0 ≤ C) (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : d^2 ≤ C^2*u*v)
    :
    2*α*β*|d*x*y| ≤ C*(β^2*(u*x^2)+α^2*(v*y^2)) := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = (2*α*β)^2 * (x*y)^2 * d^2 := by rw [mul_pow,sq_abs]; ring
    _ ≤ (2*α*β)^2 * (x*y)^2 * (C^2*u*v) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ _ := by
      apply sub_nonneg.mp
      convert sq_nonneg (C*(β^2*(u*x^2)-α^2*(v*y^2))) using 1
      ring

/-- Integrated Cauchy bound with two different positive densities.
In §16 the application has α² = H∂ and β² = H, where a positive
upper envelope can be used for H∂. -/
theorem density_integral {C α β : ℝ} (hc : 0 ≤ C) (hp : 0 < α) (hq : 0 < β)
    (d u v f g : Ω → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hd : ∀ i, (d i)^2 ≤ C^2*u i*v i)
    (hi : Integrable (fun i => d i*f i*g i) ν)
    (hf : Integrable (fun i => u i*(f i)^2) ν)
    (hg : Integrable (fun i => v i*(g i)^2) ν)
    (hf' : (∫ i, u i*(f i)^2 ∂ν) ≤ α^2)
    (hg' : (∫ i, v i*(g i)^2 ∂ν) ≤ β^2) :
    |∫ i, d i*f i*g i ∂ν| ≤ C*α*β := by
  have h := integral_mono (hi.abs.const_mul (2*α*β))
    (((hf.const_mul (β^2)).add (hg.const_mul (α^2))).const_mul C)
    (fun i => density_point hc (hu i) (hv i) (hd i))
  simp only [Pi.add_apply, integral_const_mul, integral_add (hf.const_mul (β^2)) (hg.const_mul (α^2))] at h
  refine le_trans abs_integral_le_integral_abs ?_
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*α*β)
  refine h.trans ?_
  calc
    _ ≤ C*(β^2*α^2+α^2*β^2) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hf' (sq_nonneg _))
          (mul_le_mul_of_nonneg_left hg' (sq_nonneg _))) hc
    _ = 2*α*β*(C*α*β) := by ring


/-- Replacement of the two outside cutoffs by the full cutoff X, for
fixed inside divisors. The two mixed products use different reference
densities. Integrability holds for continuous data on a compact finite
product with finite measure. -/
theorem replace_cutoffs {C α β : ℝ} (hc : 0 ≤ C) (hp : 0 < α) (hq : 0 < β)
    (d u v f g F G : Ω → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hd : ∀ i, (d i)^2 ≤ C^2*u i*v i)
    (hfg : Integrable (fun i => d i*f i*g i) ν)
    (hFg : Integrable (fun i => d i*F i*g i) ν)
    (hFG : Integrable (fun i => d i*F i*G i) ν)
    (hf : Integrable (fun i => u i*(f i-F i)^2) ν)
    (hg : Integrable (fun i => v i*(g i-G i)^2) ν)
    (hF : Integrable (fun i => u i*(F i)^2) ν)
    (hG : Integrable (fun i => v i*(g i)^2) ν)
    (hf' : (∫ i, u i*(f i-F i)^2 ∂ν) ≤ α^2)
    (hg' : (∫ i, v i*(g i-G i)^2 ∂ν) ≤ α^2)
    (hF' : (∫ i, u i*(F i)^2 ∂ν) ≤ β^2)
    (hG' : (∫ i, v i*(g i)^2 ∂ν) ≤ β^2) :
    |(∫ i, d i*f i*g i ∂ν) - (∫ i, d i*F i*G i ∂ν)| ≤ 2*C*α*β := by
  have e1 : (fun i => d i*f i*g i) - (fun i => d i*F i*g i) =
      fun i => d i*(f i-F i)*g i := by funext i; simp only [Pi.sub_apply]; ring
  have e2 : (fun i => d i*F i*g i) - (fun i => d i*F i*G i) =
      fun i => d i*F i*(g i-G i) := by funext i; simp only [Pi.sub_apply]; ring
  have hi := hfg.sub hFg
  have hj := hFg.sub hFG
  rw [e1] at hi
  rw [e2] at hj
  have ha := density_integral hc hp hq d u v (fun i => f i-F i) g hu hv hd hi hf hG hf' hG'
  have hb := density_integral hc hq hp d u v F (fun i => g i-G i) hu hv hd hj hF hg hF' hg'
  rw [← e1] at ha
  rw [← e2] at hb
  rw [integral_sub' hfg hFg] at ha
  rw [integral_sub' hFg hFG] at hb
  exact (abs_sub_le _ (∫ i, d i*F i*g i ∂ν) _).trans
    ((add_le_add ha hb).trans_eq (by ring))

/-- Polynomial losses from grouping by equal primes are absorbed by
the short-sum cutoff. Take t = B₀^(1/4) and b = 1/2 in the mixed case. -/
theorem boundary_decay {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (j : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun k => (1+(t k)^4)^j * exp (-b*t k)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((4*j:ℕ):ℝ)
    b hb).comp ht
  have h' : Tendsto (fun k => (2:ℝ)^j * ((t k)^(4*j) * exp (-b*t k))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_natCast,mul_zero] using h.const_mul ((2:ℝ)^j)
  apply squeeze_zero' (Eventually.of_forall fun k => by positivity) _ h'
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with k hk
  have hf : 1+(t k)^4 ≤ 2*(t k)^4 := by linarith only [one_le_pow₀ hk (n := 4)]
  rw [← mul_assoc, pow_mul,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hf j) (exp_pos _).le

/-- Summation over all monomials, with absolute errors bounded by a
common cutoff times the local weights. -/
theorem monomial_errors {ι : Type*} (s : ℕ → Finset ι) (u e : ℕ → ι → ℝ)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (j : ℕ)
    {b C : ℝ} (hb : 0 < b)
    (hu : ∀ᶠ k in atTop, ∑ i ∈ s k, u k i ≤ C*(1+(t k)^4)^j)
    (he : ∀ᶠ k in atTop, ∀ i ∈ s k, |e k i| ≤ u k i*exp (-b*t k)) :
    Tendsto (fun k => ∑ i ∈ s k, e k i) atTop (𝓝 0) := by
  have h := (boundary_decay ht j hb).const_mul C
  rw [mul_zero] at h
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ h
  filter_upwards [hu,he] with k hk he'
  rw [← mul_assoc]
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine (sum_le_sum he').trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right hk (exp_pos _).le


/-- A common error bookkeeping statement for §16. For fixed powers a,b
the expansion has the uninserted trace main term times the independent
moment, plus a trace error and the sum of the errors for each pattern of
primes. The last sum is bounded before normalization. -/
theorem insertion {ι : Type*} (u e : ℕ → ι → ℝ)
    (S : ℕ → Finset ι) {a b : ℕ}
    {U V W t L : ℕ → ℝ} {c₁ C : ℝ}
    (ht : Tendsto t atTop atTop) (j : ℕ) (hc : 0 < c₁)
    (hu : ∀ᶠ k in atTop, ∑ i ∈ S k, u k i ≤ C*(1+(t k)^4)^j)
    (he : ∀ᶠ k in atTop, ∀ i ∈ S k, |e k i| ≤ u k i*exp (-c₁*t k))
    (hU : Tendsto U atTop (𝓝 m))
    (hV : Tendsto V atTop (𝓝 (wick a * wick b)))
    (hW : Tendsto W atTop (𝓝 0)) (hL : ∀ᶠ k in atTop, 1 ≤ L k)
    (hid : ∀ᶠ k in atTop, (μ k).avg (fun i => f k i * mon x y a b k i) =
      U k * V k + W k + (∑ i ∈ S k, e k i) / L k) :
    Tendsto (fun k => (μ k).avg (fun i => f k i * mon x y a b k i))
      atTop (𝓝 (m*(wick a * wick b))) := by
  have hz := monomial_errors S u e ht j hc hu he
  have hz' : Tendsto (fun k => (∑ i ∈ S k, e k i) / L k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero] at hz ⊢
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hz
    filter_upwards [hL] with k hk
    simp only [Function.comp_apply,abs_div]
    exact div_le_self (abs_nonneg _) (hk.trans (le_abs_self _))
  have h := ((hU.mul hV).add hW).add hz'
  rw [add_zero,add_zero] at h
  exact h.congr' (hid.mono fun _ h => h.symm)

theorem Mixed.add (hf : Mixed μ x y f m) (hg : Mixed μ x y g s) :
    Mixed μ x y (plus f g) (m+s) := by
  intro a b
  rw [add_mul]
  apply ((hf a b).add (hg a b)).congr
  intro k
  simp only [Law.avg,plus, add_mul,mul_add,sum_add_distrib]

/-- Build all the positive squares from ordinary products, including
the two signed mixed V_i T terms. -/
theorem of_products
    (hμ : Mixed μ x y (fun _ _ => 1) 1)
    (hv : Mixed μ x y (square v) (1+1/θ))
    (hw : Mixed μ x y (square w) (1+1/θ))
    (hvw : Mixed μ x y (prod v w) 1)
    (ht : Mixed μ x y (square t) (4+2*c))
    (htv : Mixed μ x y (prod t v) (2+c))
    (htw : Mixed μ x y (prod t w) (2+c)) :
    Projected μ x y v w t := by
  have hs := hv.sum_square hw hvw
  rw [show (1+1/θ)+(1+1/θ)+2*1 = 4+2/θ by ring] at hs
  have hm := htv.add htw
  have he : plus (prod t v) (prod t w) = prod t (plus v w) := by
    funext k i
    exact (mul_add _ _ _).symm
  rw [he] at hm
  have hall := ht.sum_square hs hm
  rw [show (4+2*c)+(4+2/θ)+2*((2+c)+(2+c)) = (4+2/θ)+3*(4+2*c) by ring] at hall
  exact ⟨hμ,hv,hw,hs,ht,hall⟩

end QuadraticTwists.Gaussian
