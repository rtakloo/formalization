import QuadraticTwists.DerivativeResidue

/-!
# Exponential rank tails in §21

The estimate following Theorem 21.1 with an explicit constant.
The test polynomial is given by its recurrence. Its trigonometric
identity and its growth outside the unit interval are proved below.
-/
noncomputable section
namespace QuadraticTwists.RankTail
open Real MeasureTheory Filter Topology Rank

def T : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, y => y
  | n+2, y => 2*y*T (n+1) y - T n y

theorem T_cont (n : ℕ) : Continuous (T n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact continuous_const
  | one => exact continuous_id
  | more n i j => exact ((continuous_const.mul continuous_id).mul j).sub i

theorem T_cos (n : ℕ) (u : ℝ) : T n (cos u) = cos (n*u) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [T]
  | one => simp [T]
  | more n h k =>
    rw [T,h,k]
    have he : ((n+2:ℕ):ℝ)*u = ((n+1:ℕ):ℝ)*u + u := by push_cast; ring
    have hf : (n:ℝ)*u = ((n+1:ℕ):ℝ)*u - u := by push_cast; ring
    rw [he,hf,cos_add,cos_sub]
    ring

theorem T_norm (n : ℕ) :
    (∫ y in (0:ℝ)..1, T n y * T n y) ≤ 1 := by
  have hc := T_cont n
  have hh (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) : T n y * T n y ≤ (1:ℝ) := by
    have he : T n y = cos (n*arccos y) := by
      simpa [Real.cos_arccos (show -1 ≤ y by linarith [hy.1]) hy.2] using T_cos n (arccos y)
    rw [he,← sq]
    exact Real.cos_sq_le_one _
  have hl := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((hc.mul hc).intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1) hh
  simpa using hl

def Λ (x : ℝ) := 1+x+√(x*(2+x))
def other (x : ℝ) := 1+x-√(x*(2+x))

theorem positive {x : ℝ} (hx : 0 ≤ x) : 0 < Λ x := by unfold Λ; positivity

theorem roots {x : ℝ} (hx : 0 ≤ x) : Λ x * other x = 1 := by
  unfold Λ other
  nlinarith only [Real.sq_sqrt (show 0 ≤ x*(2+x) by positivity)]

theorem T_formula (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    2*T n (1+x) = Λ x ^ n + other x ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [T]; norm_num
  | one => simp [T,Λ,other]; ring
  | more n h k =>
    have hr : 2*(1+x) = Λ x + other x := by unfold Λ other; ring
    rw [T,hr,mul_sub,← mul_assoc,mul_comm (2:ℝ) (Λ x + other x),mul_assoc,k,h]
    simp only [pow_succ]
    have hi := congrArg (fun t => (Λ x ^ n + other x ^ n)*t) (roots hx)
    dsimp only at hi
    linarith only [hi]

theorem T_lower (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (Λ x)^n / 2 ≤ T n (1+x) := by
  have hn : 0 ≤ other x := nonneg_of_mul_nonneg_right (by rw [roots hx]; norm_num) (positive hx)
  linarith only [T_formula n hx,pow_nonneg hn n]

/-- Standard basis fact used with the Legendre data. A polynomial of
degree at most n and parity n has an expansion in this basis. We require
the expansion only for the displayed Chebyshev polynomials. -/
def Expansion (L : Legendre) : Prop :=
  ∀ n, ∃ u : ℕ → ℝ, ∀ y, T n y = ∑ i ∈ indices n, u i * L.P i y

variable (L : Legendre)

theorem test (h : Expansion L) (n : ℕ) (x : ℝ) : T n (1+x)^2 ≤ L.D n x := by
  have hs : L.InSpan n (fun _ y => T n y) := fun _ => h n
  have ht := L.tangent hs x (T_cont n) (T n (1+x))
  have hu := mul_le_mul_of_nonneg_left (T_norm n) (sq_nonneg (T n (1+x)))
  linarith only [ht,hu]


theorem dilate {x a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hx : c*a ≤ x) : c * Λ a ≤ Λ x := by
  have hx₀ := (mul_nonneg hc ha).trans hx
  have hb : c*(2+a) ≤ 2+x := by linarith
  have hr : c*√(a*(2+a)) ≤ √(x*(2+x)) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact (show c^2*(a*(2+a)) = c*a*(c*(2+a)) by ring).trans_le
      (mul_le_mul hx hb (by positivity) hx₀)
  unfold Λ
  linarith

def shrink (n : ℕ) := 1 - 1 / (2*((n:ℝ)+1))

theorem shrink_range (n : ℕ) : 0 ≤ shrink n ∧ shrink n ≤ 1 := by
  unfold shrink
  exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])),
    sub_le_self _ (by positivity)⟩

theorem shrink_pow (n : ℕ) : 1/2 ≤ shrink n ^ n := by
  have hh := (shrink_range n).1
  unfold shrink at hh
  unfold shrink
  rw [sub_eq_add_neg]
  refine le_trans ?_ (one_add_mul_le_pow (by linarith) n)
  have he : (n:ℝ) * (1 / (2*((n:ℝ)+1))) ≤ 1/2 := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

theorem kernel_lower (h : Expansion L) (n : ℕ) {x a : ℝ} (ha : 0 < a)
    (hx : shrink n * a ≤ x) : Λ a ^ (2*n) / 16 ≤ L.D n x := by
  obtain ⟨hc,hc'⟩ := shrink_range n
  have hp := positive ha.le
  have ht : Λ a ^ n / 4 ≤ T n (1+x) := by
    have hs := pow_le_pow_left₀ (mul_nonneg hc hp.le) (dilate ha.le hc hc' hx) n
    rw [mul_pow] at hs
    have hu := mul_le_mul_of_nonneg_right (shrink_pow n) (pow_nonneg hp.le n)
    linarith only [hu,hs,T_lower n ((mul_nonneg hc ha.le).trans hx)]
  have hh := pow_le_pow_left₀ (by positivity) ht 2
  rw [mul_comm 2 n,pow_mul]
  apply le_trans _ (test L h n x)
  convert hh using 1
  ring

theorem S_lower (h : Expansion L) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    a * Λ a ^ (2*n) / (32*((n:ℝ)+1)) ≤ L.S n a := by
  let t := shrink n * a
  obtain ⟨hc,hc'⟩ := shrink_range n
  have ht : 0 ≤ t := mul_nonneg hc ha.le
  have hta : t ≤ a := mul_le_of_le_one_left ha.le hc'
  have hd := L.D_cont n
  have hi := intervalIntegral.integral_mono_on (μ := volume) hta
    (continuous_const.intervalIntegrable t a) (hd.intervalIntegrable t a)
    (fun x hx => kernel_lower L h n ha hx.1)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hi
  have he : a * Λ a ^ (2*n) / (32*((n:ℝ)+1)) =
      (a-t)*(Λ a^(2*n)/16) := by
    unfold t shrink
    field_simp
    ring
  rw [he]
  apply hi.trans
  unfold Legendre.S
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hd.intervalIntegrable 0 t) (hd.intervalIntegrable t a)]
  exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg_of_forall ht (L.D_nonneg n))

theorem tail_bound (h : Expansion L) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    1/(1+L.S n a) ≤ 32*((n:ℝ)+1)/(a*Λ a^(2*n)) := by
  have hp := positive ha.le
  have hs := L.S_nonneg n ha.le
  have hb := (div_le_iff₀ (by positivity : 0 < 32*((n:ℝ)+1))).mp (S_lower L h n ha)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem base_at_third : Λ (1/3) = (4+√7)/3 := by
  have he : √((1/3:ℝ)*(2+1/3)) = √7/3 := by
    rw [show ((1/3:ℝ)*(2+1/3)) = 7/3^2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3)]
  rw [Λ,he]
  ring


open Arithmetic Arithmetic.Instance Rank.Twists

variable (X : ℕ → Arithmetic.Instance) (μ : ∀ k, Law (X k).F.d)
    (n : ℕ) (b : ℕ → ℝ)

/-- These are the unoptimized arithmetic assumptions of §21.1, at
the lengths appropriate to conductor exponent δ. -/
def Input (δ : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → a < Residue.length δ →
    ∃ M, Residue.CoefficientLimits X μ n a (fun k => (X k).scale (b k)) M

theorem exponential (basis : Expansion L) (rule : Residue.Leibniz)
    {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1/2) (h : Input X μ n b δ) :
    limsup ((family X μ).mass (tail X μ n)) atTop ≤
      32*((n:ℝ)+1)/(Residue.length δ*Λ (Residue.length δ)^(2*n)) :=
  (Residue.conditional_rank X μ L rule n b hd hd' h).2.trans
    (tail_bound L basis n (div_pos (by linarith) (by positivity)))

/-- A fixed twist and a subpower-conductor sequence share the same
endpoint. No interchange of limits in n and k is used. -/
theorem all_lengths (h : ∀ δ : ℝ, 0 < δ → δ < 1/2 → Input X μ n b δ) :
    Input X μ n b 0 := by
  intro a ha h'
  have h₁ : 0 < 1-3*a := by
    norm_num [Residue.length] at h'
    linarith
  have h₂ : 0 < (1-3*a)/(2+3*a) := by positivity
  obtain ⟨δ,hd,hδ⟩ := exists_between (lt_min (by norm_num : (0:ℝ)<1/2) h₂)
  obtain ⟨hu,hv⟩ := lt_min_iff.mp hδ
  apply h δ hd hu a ha
  rw [Residue.length, lt_div_iff₀ (by positivity)]
  linarith only [(lt_div_iff₀ (by positivity)).mp hv]

theorem fixed (basis : Expansion L) (rule : Residue.Leibniz)
    (h : Input X μ n b 0) :
    limsup ((family X μ).mass (tail X μ n)) atTop ≤
      96*((n:ℝ)+1)/(((4+√7)/3)^(2*n)) := by
  have ht := exponential L X μ n b basis rule (le_refl (0:ℝ)) (by norm_num) h
  rw [show Residue.length 0 = 1/3 by norm_num [Residue.length],base_at_third] at ht
  convert ht using 1
  ring

theorem subpower (basis : Expansion L) (rule : Residue.Leibniz)
    (h : ∀ δ : ℝ, 0 < δ → δ < 1/2 → Input X μ n b δ) :
    limsup ((family X μ).mass (tail X μ n)) atTop ≤
      96*((n:ℝ)+1)/(((4+√7)/3)^(2*n)) :=
  fixed L X μ n b basis rule (all_lengths X μ n b h)

end QuadraticTwists.RankTail

namespace QuadraticTwists.RankTail
open Rank

/-- Bonnet's classical Legendre recurrence, including j = 0. -/
structure Bonnet (L : Legendre) : Prop where
  zero : ∀ y, L.P 0 y = 1
  recurrence : ∀ (i : ℕ) (y : ℝ),
    (2*(i:ℝ)+1)*y*L.P i y = ((i:ℝ)+1)*L.P (i+1) y + (i:ℝ)*L.P (i-1) y

def InBasis (L : Legendre) (n : ℕ) (f : ℝ → ℝ) :=
  ∃ u : ℕ → ℝ, ∀ y, f y = ∑ i ∈ indices n, u i * L.P i y

variable {L : Legendre} {n : ℕ} {f g : ℝ → ℝ}

theorem InBasis.add (hf : InBasis L n f) (hg : InBasis L n g) :
    InBasis L n (fun y => f y + g y) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  exact ⟨fun i => u i + v i, fun y => by simp only [hu,hv,add_mul,Finset.sum_add_distrib]⟩

theorem InBasis.scale (hf : InBasis L n f) (r : ℝ) :
    InBasis L n (fun y => r*f y) := by
  obtain ⟨u,hu⟩ := hf
  exact ⟨fun i => r*u i, fun y => by simp only [hu,Finset.mul_sum,mul_assoc]⟩

theorem single {i : ℕ} (hi : i ∈ indices n) : InBasis L n (L.P i) := by
  refine ⟨fun j => if i = j then 1 else 0,fun y => ?_⟩
  simp [ite_mul,hi]

theorem assemble {I : Finset ℕ} {F : ℕ → ℝ → ℝ} (h : ∀ i ∈ I, InBasis L n (F i)) :
    InBasis L n (fun y => ∑ i ∈ I, F i y) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,fun _ => by simp⟩
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem InBasis.raise (hf : InBasis L n f) : InBasis L (n+2) f := by
  obtain ⟨u,hu⟩ := hf
  rw [show f = (fun y => ∑ i ∈ indices n, u i * L.P i y) from funext hu]
  apply assemble (F := fun i y => u i * L.P i y)
  intro i hi
  have h : i ∈ indices (n+2) := by
    simp only [indices,Finset.mem_filter,Finset.mem_range] at hi ⊢
    omega
  exact (single h).scale (u i)

theorem times_variable (H : Bonnet L) {i : ℕ} (hi : i ∈ indices n) :
    InBasis L (n+1) (fun y => y * L.P i y) := by
  have hp : i+1 ∈ indices (n+1) := by
    simp only [indices,Finset.mem_filter,Finset.mem_range] at hi ⊢
    omega
  have hu := (single (L := L) hp).scale ((i:ℝ)+1)
  have hv : InBasis L (n+1) (fun y => (i:ℝ)*L.P (i-1) y) := by
    by_cases h : i = 0
    · exact ⟨fun _ => 0, fun _ => by simp [h]⟩
    have hm : i-1 ∈ indices (n+1) := by
      simp only [indices,Finset.mem_filter,Finset.mem_range] at hi ⊢
      omega
    exact (single hm).scale i
  convert (hu.add hv).scale (2*(i:ℝ)+1)⁻¹ using 1
  funext y
  rw [← H.recurrence, mul_assoc (2*(i:ℝ)+1), inv_mul_cancel_left₀ (by positivity)]

theorem InBasis.times (hf : InBasis L n f) (H : Bonnet L) :
    InBasis L (n+1) (fun y => y*f y) := by
  obtain ⟨u,hu⟩ := hf
  simp_rw [hu,Finset.mul_sum]
  apply assemble (F := fun i y => y * (u i * L.P i y))
  intro i hi
  convert (times_variable H hi).scale (u i) using 1
  funext y
  ring

theorem expansion (H : Bonnet L) : Expansion L := by
  intro n
  change InBasis L n (T n)
  induction n using Nat.twoStepInduction with
  | zero =>
    convert single (L := L) (show 0 ∈ indices 0 by simp [indices]) using 1
    funext y
    exact (H.zero y).symm
  | one =>
    have ht := times_variable H (show 0 ∈ indices 0 by simp [indices])
    simpa [H.zero,show T 1 = id by rfl] using ht
  | more n ih ik =>
    convert ((ik.times H).scale 2).add (ih.raise.scale (-1)) using 1
    funext y
    rw [T]
    ring

end QuadraticTwists.RankTail

namespace QuadraticTwists.RankTail
open Real Filter Topology Rank Arithmetic Arithmetic.Instance Rank.Twists

theorem S_zero (L : Legendre) (H : Bonnet L) (a : ℝ) : L.S 0 a = a := by
  have hi : indices 0 = {0} := by decide
  simp [Legendre.S,Legendre.D,hi,H.zero]

theorem S_one (L : Legendre) (H : Bonnet L) (a : ℝ) :
    L.S 1 a = (1+a)^3-1 := by
  have h₁ (y : ℝ) : L.P 1 y = y := by
    simpa [H.zero] using (H.recurrence 0 y).symm
  have hi : indices 1 = {1} := by decide
  rw [← Derivative.cubic]
  apply intervalIntegral.integral_congr
  intro x _
  simp [Legendre.D,hi,h₁]
  ring

theorem proportion_one (L : Legendre) (H : Bonnet L) {δ : ℝ}
    (hd : 0 ≤ δ) (hd' : δ < 1/2) :
    L.S 1 (Residue.length δ) / (1 + L.S 1 (Residue.length δ)) =
      1 - ((3+3*δ)/(4+δ))^3 := by
  rw [S_one L H]
  have h : 1 + Residue.length δ = (4+δ)/(3+3*δ) := by
    unfold Residue.length
    field_simp
    ring
  have h₁ : 0 < 1 + Residue.length δ := by
    have hs : 0 < Residue.length δ := div_pos (by linarith) (by positivity)
    positivity
  rw [show 1+((1+Residue.length δ)^3-1) = (1+Residue.length δ)^3 by ring,
    sub_div,div_self (by positivity),h,one_div,← inv_pow,inv_div]

def threshold (X : Arithmetic.Instance) (b : ℝ) :=
  Real.log (2*(X.F.halfWeight : ℝ)) ^ (1/2 : ℝ) *
    Real.exp (-b*√(Real.log (Real.log (2*(X.F.halfWeight : ℝ)))))

theorem log_pos (X : Arithmetic.Instance) : 0 < Real.log (2*(X.F.halfWeight:ℝ)) := by
  have hK : 1 ≤ (X.F.halfWeight:ℝ) := by exact_mod_cast X.F.weight_pos
  exact Real.log_pos (by linarith)

theorem scale_pos (X : Arithmetic.Instance) (b : ℝ) : 0 < X.scale b :=
  mul_pos (Real.rpow_pos_of_pos (log_pos X) _) (Real.exp_pos _)

theorem threshold_pos (X : Arithmetic.Instance) (b : ℝ) : 0 < threshold X b :=
  mul_pos (Real.rpow_pos_of_pos (log_pos X) _) (Real.exp_pos _)

theorem scale_log (X : Arithmetic.Instance) (b : ℝ) :
    threshold X b = X.scale b * Real.log (2*(X.F.halfWeight:ℝ)) := by
  unfold threshold scale
  dsimp only
  rw [mul_right_comm _ (Real.exp _),← Real.rpow_add_one (log_pos X).ne',
      show (-(1/2):ℝ)+1 = 1/2 by norm_num]

variable (X : ℕ → Arithmetic.Instance) (μ : ∀ k, Law (X k).F.d) (b : ℕ → ℝ)

theorem first_detected {k : ℕ} (i : Fin (X k).F.d) (hzero : (X k).X.central i = 0)
    (hi : i ∈ event X μ 1 (fun k => (X k).scale (b k)) k) :
    threshold (X k) (b k) ≤ ‖deriv ((X k).X.L i) ((X k).F.halfWeight : ℂ)‖ := by
  obtain ⟨j,hj,hb⟩ := hi
  rw [show indices 1 = {1} by decide,Finset.mem_singleton] at hj
  subst j
  let t := Real.log (2*((X k).F.halfWeight:ℝ) * (X k).D.q)
  have ht : Real.log (2*((X k).F.halfWeight:ℝ)) ≤ t := by
    have hK : 0 < (X k).F.halfWeight := (X k).F.weight_pos
    have hq : (1:ℝ) ≤ (X k).D.q := by exact_mod_cast (X k).D.positive
    exact Real.log_le_log (by positivity) (le_mul_of_one_le_right (by positivity) hq)
  have hp := (log_pos _).trans_le ht
  change (X k).scale (b k) ≤ ‖unscaled X k i 1 / (t:ℂ)^1‖ at hb
  have he : unscaled X k i 1 = deriv ((X k).X.L i) ((X k).F.halfWeight : ℂ) :=
    completed_deriv (X k) i hzero
  rw [he,pow_one,norm_div,Complex.norm_of_nonneg hp.le,le_div_iff₀ hp] at hb
  rw [scale_log]
  exact (mul_le_mul_of_nonneg_left ht (scale_pos _ _).le).trans hb

theorem lower_one (L : Legendre) (H : Bonnet L) (rule : Residue.Leibniz)
    {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1/2) (h : Input X μ 1 b δ)
    (fe : ∀ k, (X k).FE) (neg : ∀ k, Arithmetic.sign (X k).F (X k).D = -1) :
    1 - ((3+3*δ)/(4+δ))^3 ≤
      liminf ((family X μ).mass (derivativeEvent X μ (fun k => threshold (X k) (b k)))) atTop := by
  rw [← proportion_one L H hd hd']
  apply (Residue.conditional_rank X μ L rule 1 b hd hd' h).1.trans
  apply liminf_le_liminf
  · refine Eventually.of_forall fun k => ?_
    unfold Moments.Family.mass Moments.Family.mean
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ ((family X μ).nonneg k i)
    dsimp only
    by_cases hi : i ∈ event X μ 1 (fun k => (X k).scale (b k)) k
    · have hj : i ∈ derivativeEvent X μ (fun k => threshold (X k) (b k)) k :=
        first_detected X μ b i ((X k).vanishes (fe k) (neg k) i) hi
      rw [if_pos hi,if_pos hj]
    · rw [if_neg hi]
      split <;> norm_num
  · exact isBoundedUnder_of_eventually_ge
      (Eventually.of_forall ((family X μ).mass_nonneg _))
  · exact isCoboundedUnder_ge_of_eventually_le _ (Eventually.of_forall fun k =>
      ((family X μ).mass_le_total _ k).trans (total_one X μ k).le)

end QuadraticTwists.RankTail

namespace QuadraticTwists.RankTail
open Real Filter Topology Rank Arithmetic Arithmetic.Instance Rank.Twists

/-- The exponential tail from the Bonnet recurrence and the analytic
coefficient estimates alone, for each fixed n. -/
theorem exponential_rank (L : Legendre) (H : Bonnet L) (rule : Residue.Leibniz)
    (X : ℕ → Arithmetic.Instance) (μ : ∀ k, Law (X k).F.d) (n : ℕ) (b : ℕ → ℝ)
    {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1/2) (h : Input X μ n b δ) :
    limsup ((family X μ).mass (tail X μ n)) atTop ≤
      32*((n:ℝ)+1)/(Residue.length δ*Λ (Residue.length δ)^(2*n)) :=
  exponential L X μ n b (expansion H) rule hd hd' h

theorem simple_zeros (L : Legendre) (H : Bonnet L) (rule : Residue.Leibniz)
    (X : ℕ → Arithmetic.Instance) (μ : ∀ k, Law (X k).F.d) (b : ℕ → ℝ)
    (h : Input X μ 1 b 0)
    (fe : ∀ k, (X k).FE) (neg : ∀ k, Arithmetic.sign (X k).F (X k).D = -1) :
    37/64 ≤ liminf ((family X μ).mass (simpleEvent X μ)) atTop := by
  have ht := lower_one X μ b L H rule (le_refl (0:ℝ)) (by norm_num) h fe neg
  norm_num at ht ⊢
  apply ht.trans
  apply liminf_le_liminf
  · refine Eventually.of_forall fun k => ?_
    unfold Moments.Family.mass Moments.Family.mean
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ ((family X μ).nonneg k i)
    dsimp only
    by_cases hi : i ∈ derivativeEvent X μ (fun k => threshold (X k) (b k)) k
    · have h₁ : threshold (X k) (b k) ≤ ‖deriv ((X k).X.L i) ((X k).F.halfWeight : ℂ)‖ := hi
      have hj : i ∈ simpleEvent X μ k :=
        ⟨(X k).vanishes (fe k) (neg k) i,norm_pos_iff.mp ((threshold_pos _ _).trans_le h₁)⟩
      rw [if_pos hi,if_pos hj]
    · rw [if_neg hi]
      split <;> norm_num
  · exact isBoundedUnder_of_eventually_ge
      (Eventually.of_forall ((family X μ).mass_nonneg _))
  · exact isCoboundedUnder_ge_of_eventually_le _ (Eventually.of_forall fun k =>
      ((family X μ).mass_le_total _ k).trans (total_one X μ k).le)

end QuadraticTwists.RankTail
