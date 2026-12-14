import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.ModularForms.LevelOne
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic twists of modular and Hilbert modular forms in a single weight

Selected results from Ramin Takloo-Bighash, version 2026-12-13 18:02 CST.
Single-file edition of the partial Lean 4.19.0 formalization. Sections
indicate the corresponding files in the Lake package. Import this file
or the modular project separately. They define the same names.

The arithmetic results here are implications. In particular, PairData,
Moments.Family.Bounds and Derivative.Inputs contain analytic hypotheses.
Their verification for the arithmetic families is outside this file.
See the accompanying coverage guide for the precise scope.
-/

/-! ## Finite.lean -/
section
/-! # Weighted inequalities for §§13, 15 and 20
A finite population and nonnegative weights. No independence or sign
constraint on the random variables is implicit. -/
open Finset Real
noncomputable section
namespace QuadraticTwists

structure Law (n : ℕ) where
  w : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

namespace Law
variable {n : ℕ} (μ : Law n) (s : Finset (Fin n))

def mass : ℝ := ∑ i ∈ s, μ.w i
def avg (f : Fin n → ℝ) : ℝ := ∑ i, μ.w i * f i
def sq (f : Fin n → ℝ) : ℝ := ∑ i ∈ s, μ.w i * f i ^ 2
def norm (f : Fin n → ℝ) : ℝ := √(μ.sq s f)
def moment (k : ℕ) (f : Fin n → ℝ) : ℝ := μ.avg fun i => |f i| ^ k

theorem mass_nonneg : 0 ≤ μ.mass s :=
  sum_nonneg fun i _ => μ.nonneg i

theorem mass_mono {s t : Finset (Fin n)} (h : s ⊆ t) : μ.mass s ≤ μ.mass t :=
  sum_le_sum_of_subset_of_nonneg h fun i _ _ => μ.nonneg i

theorem mass_le_one : μ.mass s ≤ 1 :=
  (μ.mass_mono (subset_univ s)).trans_eq μ.total

variable (f g : Fin n → ℝ)

theorem sq_nonneg' : 0 ≤ μ.sq s f :=
  sum_nonneg fun i _ => mul_nonneg (μ.nonneg i) (sq_nonneg _)

theorem norm_nonneg : 0 ≤ μ.norm s f := sqrt_nonneg _

theorem norm_sq : μ.norm s f ^ 2 = μ.sq s f :=
  sq_sqrt (μ.sq_nonneg' s f)

theorem norm_le_full : μ.norm s f ≤ μ.norm univ f :=
  sqrt_le_sqrt <| sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun i _ _ => mul_nonneg (μ.nonneg i) (sq_nonneg _))

theorem moment_nonneg (k : ℕ) : 0 ≤ μ.moment k f :=
  by unfold moment avg; exact sum_nonneg fun i _ => mul_nonneg (μ.nonneg i) (pow_nonneg (abs_nonneg _) k)

theorem restricted_moment_le (k : ℕ) :
    ∑ i ∈ s, μ.w i * |f i| ^ k ≤ μ.moment k f :=
  sum_le_sum_of_subset_of_nonneg (subset_univ s)
    fun i _ _ => mul_nonneg (μ.nonneg i) (pow_nonneg (abs_nonneg _) _)

theorem cross_sq :
    (∑ i ∈ s, μ.w i * (f i * g i)) ^ 2 ≤ μ.sq s f * μ.sq s g := by
  apply sum_sq_le_sum_mul_sum_of_sq_eq_mul
  · exact fun i _ => mul_nonneg (μ.nonneg i) (sq_nonneg _)
  · exact fun i _ => mul_nonneg (μ.nonneg i) (sq_nonneg _)
  · intros; ring

theorem norm_triangle :
    μ.norm s (fun i => f i + g i) ≤ μ.norm s f + μ.norm s g := by
  have cross : ∑ i ∈ s, μ.w i * (f i * g i) ≤ μ.norm s f * μ.norm s g := by
    have h := le_sqrt_of_sq_le (μ.cross_sq s f g)
    rw [Real.sqrt_mul (μ.sq_nonneg' s f)] at h
    exact h
  apply sqrt_le_iff.mpr
  refine ⟨add_nonneg (μ.norm_nonneg s f) (μ.norm_nonneg s g), ?_⟩
  rw [add_sq, μ.norm_sq, μ.norm_sq]
  calc
    _ = μ.sq s f + 2 * (∑ i ∈ s, μ.w i * (f i * g i)) + μ.sq s g := by
      unfold sq
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := by linarith only [cross]

theorem norm_const_two : μ.norm s (fun _ => 2) = 2 * √(μ.mass s) := by
  have he : μ.sq s (fun _ => 2) = (2:ℝ)^2 * μ.mass s := by
    unfold mass sq
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i _ => mul_comm _ _
  unfold norm
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]

theorem abs_avg_sq :
    (∑ i ∈ s, μ.w i * |f i|) ^ 2 ≤ μ.mass s * μ.sq s f := by
  apply sum_sq_le_sum_mul_sum_of_sq_eq_mul
  · exact fun i _ => μ.nonneg i
  · exact fun i _ => mul_nonneg (μ.nonneg i) (sq_nonneg _)
  · intro i _
    rw [mul_pow, sq_abs]
    ring

theorem abs_avg_le : (∑ i, μ.w i * |f i|) ≤ μ.norm univ f := by
  have h := μ.abs_avg_sq univ f
  have h1 : μ.mass univ = 1 := μ.total
  rw [h1, one_mul] at h
  exact le_sqrt_of_sq_le h


/-- Restricted Hölder, with no division by the mass of the event. -/
theorem cube_sq : μ.sq s f ^ 3 ≤ μ.mass s * μ.moment 3 f ^ 2 := by
  let A := ∑ i ∈ s, μ.w i * |f i|
  have hA : 0 ≤ A := sum_nonneg fun i _ => mul_nonneg (μ.nonneg i) (abs_nonneg _)
  have hB := μ.sq_nonneg' s f
  have h : μ.sq s f ^ 2 ≤ A * μ.moment 3 f := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (μ.restricted_moment_le s f 3) hA)
    apply sum_sq_le_sum_mul_sum_of_sq_eq_mul
    · exact fun i _ => mul_nonneg (μ.nonneg i) (abs_nonneg _)
    · exact fun i _ => mul_nonneg (μ.nonneg i) (pow_nonneg (abs_nonneg _) 3)
    · intro i _
      rw [← sq_abs (f i)]
      ring
  rcases hB.eq_or_lt with h0|hpos
  · rw [← h0, zero_pow (by decide : 3 ≠ 0)]
    exact mul_nonneg (μ.mass_nonneg s) (sq_nonneg _)
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ = (μ.sq s f ^ 2) ^ 2 := by ring
    _ ≤ (A * μ.moment 3 f) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h 2
    _ = A ^ 2 * μ.moment 3 f ^ 2 := mul_pow _ _ _
    _ ≤ (μ.mass s * μ.sq s f) * μ.moment 3 f ^ 2 :=
      mul_le_mul_of_nonneg_right (μ.abs_avg_sq s f) (sq_nonneg _)
    _ = _ := by ring

theorem square_sq : μ.sq s f ^ 2 ≤ μ.mass s * μ.moment 4 f := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (μ.restricted_moment_le s f 4)
    (μ.mass_nonneg s))
  apply sum_sq_le_sum_mul_sum_of_sq_eq_mul
  · exact fun i _ => μ.nonneg i
  · exact fun i _ => mul_nonneg (μ.nonneg i) (pow_nonneg (abs_nonneg _) 4)
  · intro i _
    rw [← sq_abs (f i)]
    ring

theorem norm_le_third {B : ℝ} (hB : 0 ≤ B) (hf : μ.moment 3 f ≤ B^3) :
    μ.norm s f ≤ B * (μ.mass s) ^ (1/6 : ℝ) := by
  have hp := μ.mass_nonneg s
  apply (pow_le_pow_iff_left₀ (μ.norm_nonneg s f)
    (mul_nonneg hB (Real.rpow_nonneg hp _)) (by decide : 6 ≠ 0)).mp
  calc
    _ = μ.sq s f ^ 3 := by rw [← μ.norm_sq]; ring
    _ ≤ _ := μ.cube_sq s f
    _ ≤ μ.mass s * (B^3)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (μ.moment_nonneg f 3) hf 2) hp
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hp]
      norm_num
      ring

theorem norm_le_fourth {B : ℝ} (hB : 0 ≤ B) (hf : μ.moment 4 f ≤ B^4) :
    μ.norm s f ≤ B * (μ.mass s) ^ (1/4 : ℝ) := by
  have hp := μ.mass_nonneg s
  apply (pow_le_pow_iff_left₀ (μ.norm_nonneg s f)
    (mul_nonneg hB (Real.rpow_nonneg hp _)) (by decide : 4 ≠ 0)).mp
  calc
    _ = μ.sq s f ^ 2 := by rw [← μ.norm_sq]; ring
    _ ≤ _ := μ.square_sq s f
    _ ≤ μ.mass s * B^4 := mul_le_mul_of_nonneg_left hf hp
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hp]
      norm_num
      ring

end Law
end QuadraticTwists

end
end

/-! ## Moments.lean -/
section
/-!
# Densities from weighted moments

Finite and asymptotic parts of §§10, 19, 21 and 28 of R. Takloo-Bighash,
*Quadratic twists of modular and Hilbert modular forms in a single weight*.

The index `k` enumerates an arbitrary sequence of admissible instances.
Each fiber can have a different size. Nonnegative weights can include a fixed
nonnegative test. They need not have total mass one.

The definitions `Bounds`, `Profile` and `RankProfiles` specify the analytic
inputs. No assertion about the existence of automorphic forms or estimates
for their L-functions is assumed globally.
-/

noncomputable section
open Filter
open scoped Topology Classical

namespace QuadraticTwists.Moments

/-- Eventually above every smaller number. This avoids taking the real
liminf of an unbounded sequence. -/
def Lower (f : ℕ → ℝ) (r : ℝ) : Prop :=
  ∀ p : ℝ, p < r → ∀ᶠ k in atTop, p < f k

/-- The parameter in `l` goes to its limit only after bounding the masses
along the weight sequence. -/
theorem lower_of_limit {α : Type*} {l : Filter α} [l.NeBot]
    {g : α → ℝ} {f : ℕ → ℝ} {b : ℝ}
    (lim : Tendsto g l (𝓝 b)) (h : ∀ᶠ x in l, Lower f (g x)) :
    Lower f b := by
  intro p hp
  obtain ⟨x, hx, px⟩ := (h.and (lim.eventually_const_lt hp)).exists
  exact hx p px

/-- Move a bound through convergent approximations to event masses.
The errors need only hold eventually for each fixed approximation. -/
theorem lower_transfer {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}
    {b e : ℕ → ℝ} {c : ℝ} (hb : Tendsto b atTop (𝓝 c))
    (he : Tendsto e atTop (𝓝 0)) (hg : ∀ j, Lower (g j) (b j))
    (herr : ∀ j, ∀ᶠ k in atTop, g j k ≤ f k + e j) : Lower f c := by
  have ht : Tendsto (fun j => b j - e j) atTop (𝓝 c) := by
    simpa only [sub_zero] using hb.sub he
  apply lower_of_limit ht
  refine Eventually.of_forall fun j p hp => ?_
  filter_upwards [hg j (p + e j) (by linarith), herr j] with k hk he'
  linarith

/-- Pass from masses to fractions when total mass tends to a positive
constant. No division hypothesis is needed for the first few weights. -/
theorem lower_ratio {f d : ℕ → ℝ} {b c : ℝ}
    (h : Lower f (c * b)) (hd : Tendsto d atTop (𝓝 c)) (hc : 0 < c) :
    Lower (fun k => f k / d k) b := by
  intro p hp
  obtain ⟨x, hpx, hxb⟩ := exists_between (show p * c < c * b by
    rw [mul_comm c]; exact mul_lt_mul_of_pos_right hp hc)
  have ht : Tendsto (fun k => p * d k) atTop (𝓝 (p * c)) :=
    tendsto_const_nhds.mul hd
  filter_upwards [h x hxb, hd.eventually_const_lt hc, ht.eventually_lt_const hpx]
    with k h1 h2 h3
  exact (lt_div_iff₀ h2).mpr (lt_trans h3 h1)


structure Family where
  size : ℕ → ℕ
  w : (k : ℕ) → Fin (size k) → ℝ
  nonneg : ∀ k i, 0 ≤ w k i

namespace Family

abbrev Stat (F : Family) := (k : ℕ) → Fin (F.size k) → ℝ
abbrev Event (F : Family) := (k : ℕ) → Set (Fin (F.size k))

variable (F : Family)

def mean (V : F.Stat) (k : ℕ) : ℝ := ∑ i, F.w k i * V k i
def second (V : F.Stat) : ℕ → ℝ := F.mean fun k i => (V k i)^2
def total : ℕ → ℝ := F.mean fun _ _ => 1
def mass (E : F.Event) : ℕ → ℝ := F.mean fun k i => if i ∈ E k then 1 else 0
def leakage (E : F.Event) (V : F.Stat) : ℕ → ℝ :=
  F.mean fun k i => if i ∈ E k then 0 else V k i

theorem mass_nonneg (E : F.Event) (k : ℕ) : 0 ≤ F.mass E k := by
  unfold mass mean
  exact Finset.sum_nonneg fun i _ => mul_nonneg (F.nonneg k i) (by dsimp only; split <;> norm_num)

theorem mass_le_total (E : F.Event) (k : ℕ) : F.mass E k ≤ F.total k := by
  unfold mass total mean
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (by dsimp only; split <;> norm_num) (F.nonneg k i)

theorem liminf_of_lower (E : F.Event) {b C : ℝ} (h : Lower (F.mass E) b)
    (hC : ∀ᶠ k in atTop, F.total k ≤ C) :
    b ≤ liminf (F.mass E) atTop := by
  have hu : ∀ᶠ k in atTop, F.mass E k ≤ C :=
    hC.mono fun k hk => le_trans (F.mass_le_total E k) hk
  exact (le_liminf_iff (isCoboundedUnder_ge_of_eventually_le _ hu)
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall (F.mass_nonneg E)))).mpr h

/-- The tangent form of weighted Cauchy--Schwarz. On success, use
`2*r*v - r²*v² ≤ 1`. Off the event, the linear term cancels exactly.
This version also covers zero weights and empty fibers. -/
theorem tangent (E : F.Event) (V : F.Stat) (k : ℕ) (r : ℝ) :
    2 * r * (F.mean V k - F.leakage E V k) - r^2 * F.second V k ≤ F.mass E k := by
  unfold mass leakage second mean
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ E k
  · simp only [if_pos hi, mul_zero, sub_zero, mul_one]
    nlinarith only [mul_nonneg (F.nonneg k i) (sq_nonneg (1 - r * V k i))]
  · simp only [if_neg hi, sub_self, mul_zero]
    nlinarith only [mul_nonneg (F.nonneg k i) (sq_nonneg (r * V k i))]

/-- The usual lower bound in multiplicative form. No hypothesis of
positivity of the second moment is necessary. -/
theorem cauchy (E : F.Event) (V : F.Stat) (k : ℕ) :
    (F.mean V k - F.leakage E V k)^2 ≤ F.mass E k * F.second V k := by
  let m := F.mean V k - F.leakage E V k
  let s := F.second V k
  have hs : 0 ≤ s := by
    unfold s second mean
    exact Finset.sum_nonneg fun i _ => mul_nonneg (F.nonneg k i) (sq_nonneg (V k i))
  have ht : ∀ r : ℝ, 2 * r * m - r^2 * s ≤ F.mass E k := F.tangent E V k
  change m^2 ≤ F.mass E k * s
  rcases hs.eq_or_lt with h | h
  · by_cases hm : m = 0
    · simp [hm, ← h]
    have t := ht ((F.mass E k + 1) / (2 * m))
    rw [← h, mul_zero, sub_zero, show 2 * ((F.mass E k + 1) / (2 * m)) * m =
      F.mass E k + 1 by field_simp; ring] at t
    linarith
  · apply (div_le_iff₀ h).mp
    convert ht (m / s) using 1
    field_simp; ring


/-- A signed first moment, a negligible signed contribution on failure,
and a convergent upper envelope for the second moment. A limit for the
second moment is sufficient, but not necessary. -/
def Bounds (E : F.Event) (m s : ℝ) : Prop :=
  ∃ (V : F.Stat) (Q : ℕ → ℝ),
    Tendsto (F.mean V) atTop (𝓝 m) ∧ Tendsto (F.leakage E V) atTop (𝓝 0) ∧
    Tendsto Q atTop (𝓝 s) ∧ ∀ᶠ k in atTop, F.second V k ≤ Q k

theorem from_moments (E : F.Event) {m s : ℝ}
    (h : F.Bounds E m s) (r : ℝ) : Lower (F.mass E) (2 * r * m - r^2 * s) := by
  obtain ⟨V, Q, hm, he, hs, hQ⟩ := h
  have hfirst : Tendsto (fun k => F.mean V k - F.leakage E V k) atTop (𝓝 m) := by
    simpa only [sub_zero] using hm.sub he
  have ht : Tendsto (fun k => 2 * r * (F.mean V k - F.leakage E V k) - r^2 * Q k)
      atTop (𝓝 (2 * r * m - r^2 * s)) :=
    (tendsto_const_nhds.mul hfirst).sub (tendsto_const_nhds.mul hs)
  intro p hp
  filter_upwards [ht.eventually_const_lt hp, hQ] with k hk hk'
  exact lt_of_lt_of_le hk ((sub_le_sub_left (mul_le_mul_of_nonneg_left hk' (sq_nonneg r)) _).trans
    (F.tangent E V k r))

theorem from_positive_second (E : F.Event) {m s : ℝ}
    (h : F.Bounds E m s) (hs : 0 < s) : Lower (F.mass E) (m^2 / s) := by
  rw [show m^2 / s = 2 * (m / s) * m - (m / s)^2 * s by field_simp; ring]
  exact F.from_moments E h (m / s)


/-- A family of admissible lengths. The witnesses in `Bounds` may depend
on `θ`, while the event itself stays fixed. -/
def Profile (E : F.Event) (m b d A : ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < A → F.Bounds E m (m * (b + d / θ))

/-- Optimize the tangent multiplier for each fixed length, then pass
to the open length endpoint. This also handles a vanishing test mean. -/
theorem profile_bound (E : F.Event) {m b d A : ℝ} (hb : 0 ≤ b) (hd : 0 < d)
    (hA : 0 < A) (h : F.Profile E m b d A) :
    Lower (F.mass E) (m * A / (b * A + d)) := by
  have hden : 0 < b * A + d := by positivity
  have hlim : Tendsto (fun θ : ℝ => m * θ / (b * θ + d)) (𝓝[<] A)
      (𝓝 (m * A / (b * A + d))) := by
    have hi : Tendsto (fun θ : ℝ => θ) (𝓝[<] A) (𝓝 A) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    exact (tendsto_const_nhds.mul hi).div
      ((tendsto_const_nhds.mul hi).add tendsto_const_nhds) hden.ne'
  apply lower_of_limit hlim
  filter_upwards [Ioo_mem_nhdsLT hA] with θ hθ
  obtain ⟨ht, hlt⟩ := hθ
  have hdθ : 0 < b * θ + d := by positivity
  convert F.from_moments E (h θ ht hlt) (θ / (b * θ + d)) using 1
  field_simp; ring

/-- §§1, 10, after division of the mollified value by 2H.
For `B = 1` this is the constant in Theorem 1.4. Arbitrary fixed
nonnegative local tests use their limiting mean `B`. -/
theorem single_twist (E : F.Event) {δ B : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1/2)
    (h : F.Profile E B 1 (1 + δ) ((1 - 2*δ)/3)) :
    Lower (F.mass E) (B * ((1 - 2*δ) / (4 + δ))) := by
  have hd1 : 0 < 1 + δ := by linarith
  have hd2 : 0 < 4 + δ := by linarith
  have hA : 0 < (1 - 2*δ)/3 := by linarith
  convert F.profile_bound E zero_le_one hd1 hA h using 1
  have : 0 < 1 * ((1 - 2*δ) / 3) + (1 + δ) := by positivity
  rw [← mul_div_assoc, div_eq_div_iff hd2.ne' this.ne']
  ring

theorem fixed_quarter (E : F.Event) (h : F.Profile E 1 1 1 (1/3)) :
    Lower (F.mass E) (1/4) := by
  have hh := F.single_twist E (B := 1) (δ := 0) le_rfl (by norm_num) (by norm_num; exact h)
  norm_num at hh
  exact hh

/-- §19, Theorem 19.1. Here the statistic is the sum of `t` normalized
mollified values. Its second moment tends to `t² + t/θ`. -/
theorem fixed_list (E : F.Event) (t : ℕ) (h : F.Profile E t t 1 (1/3)) :
    Lower (F.mass E) ((t : ℝ) / (t + 3)) := by
  convert F.profile_bound E (Nat.cast_nonneg t) zero_lt_one (by norm_num) h using 1
  have h₁ : 0 < (t : ℝ) + 3 := by positivity
  have h₂ : 0 < (t : ℝ) * (1/3) + 1 := by positivity
  field_simp

/-- §28. For the statistic ML_S/H the limiting first moment is B₊,
and the limiting second moment is 2 B₊ (1 + 1/θ). -/
theorem hilbert_local (E : F.Event) {Bplus : ℝ}
    (h : F.Profile E Bplus 2 2 (1/3)) :
    Lower (F.mass E) (Bplus / 8) := by
  convert F.profile_bound E (by norm_num) (by norm_num) (by norm_num) h using 1
  ring


/-- §§28–29. Passing from a family of local test approximations to the
quarter in a limiting family. Here `f` and `totalMass` are the success
and total masses in the target measure. The approximation error for `f`
may include the removal of harmonic weights. -/
theorem hilbert_quarter (G : ℕ → Family) (E : ∀ j, (G j).Event)
    {B e f totalMass : ℕ → ℝ} {C : ℝ} (hc : 0 < C)
    (hB : Tendsto B atTop (𝓝 (2 * C))) (he : Tendsto e atTop (𝓝 0))
    (hm : ∀ j, (G j).Profile (E j) (B j) 2 2 (1/3))
    (herr : ∀ j, ∀ᶠ k in atTop, (G j).mass (E j) k ≤ f k + e j)
    (hd : Tendsto totalMass atTop (𝓝 C)) :
    Lower (fun k => f k / totalMass k) (1/4) := by
  apply lower_ratio _ hd hc
  have ht : Tendsto (fun j => B j / 8) atTop (𝓝 (C * (1/4))) := by
    rw [show C * (1/4) = 2*C / 8 by ring]
    exact hB.div_const 8
  exact lower_transfer ht he (fun j => (G j).hilbert_local (E j) (hm j)) herr

/-- §21. For each interior length `a` there are cutoffs indexed by `j`,
with mean `m j` and excess second moment `e j`. The limiting quotient
`S a` is supplied by the optimization of the derivative profiles. -/
def RankProfiles (E : F.Event) (A : ℝ) (S : ℝ → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → a < A →
    ∃ (m e : ℕ → ℝ), (∀ j, 0 < e j) ∧
      (∀ j, F.Bounds E (m j) ((m j)^2 + e j)) ∧
      Tendsto (fun j => (m j)^2 / e j) atTop (𝓝 (S a))

/-- Theorem 21.1 after the moment and optimization inputs. The order is
weight, cutoff, length. No uniformity in the derivative order is used. -/
theorem rank_fraction (E : F.Event) {A : ℝ} {S : ℝ → ℝ} (hA : 0 < A)
    (hS : ContinuousAt S A) (hn : 0 ≤ S A)
    (h : F.RankProfiles E A S) : Lower (F.mass E) (S A / (1 + S A)) := by
  have hs : Tendsto S (𝓝[<] A) (𝓝 (S A)) := hS.tendsto.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun a => S a / (1 + S a)) (𝓝[<] A) (𝓝 (S A / (1 + S A))) :=
    hs.div (tendsto_const_nhds.add hs) (by positivity)
  apply lower_of_limit ht
  filter_upwards [Ioo_mem_nhdsLT hA] with a ha
  obtain ⟨m, e, he, hm, hl⟩ := h a ha.1 ha.2
  have hsa : 0 ≤ S a := ge_of_tendsto' hl fun j =>
    div_nonneg (sq_nonneg (m j)) (he j).le
  apply lower_of_limit (hl.div (tendsto_const_nhds.add hl) (by positivity))
  refine Eventually.of_forall fun j => ?_
  have hej := he j
  have hq : 0 < (m j)^2 + e j := by positivity
  convert F.from_positive_second E (hm j) hq using 1
  dsimp
  have hq' : 0 < 1 + m j ^ 2 / e j := by positivity
  rw [div_eq_div_iff hq'.ne' hq.ne']
  field_simp; ring_nf; simp


/-- Specialization to the first derivative profile. The assumptions on `E`
arise in the paper from the normalized first derivative cutoff. -/
theorem first_derivative (E : F.Event) {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1/2)
    (h : F.RankProfiles E ((1 - 2*δ)/(3+3*δ)) (fun a => (1+a)^3 - 1)) :
    Lower (F.mass E) (1 - ((3+3*δ)/(4+δ))^3) := by
  let a := (1 - 2*δ)/(3+3*δ)
  have ha : 0 < a := div_pos (by linarith) (by linarith)
  have hS : 0 ≤ (1+a)^3 - 1 := by
    nlinarith only [ha, sq_nonneg a, pow_nonneg ha.le 3]
  have hs := F.rank_fraction E ha (by fun_prop) hS h
  have h1 : 1 + a = (4+δ)/(3+3*δ) := by
    dsimp [a]
    field_simp; ring
  change Lower (F.mass E) (((1+a)^3 - 1) / (1 + ((1+a)^3 - 1))) at hs
  rw [h1, show 1 + (((4+δ)/(3+3*δ))^3 - 1) = ((4+δ)/(3+3*δ))^3 by ring] at hs
  convert hs using 1
  rw [sub_div, div_self (by positivity), one_div, ← inv_pow, inv_div]

theorem simple_zero_constant (E : F.Event)
    (h : F.RankProfiles E (1/3) (fun a => (1+a)^3 - 1)) :
    Lower (F.mass E) (37/64) := by
  have hs := F.first_derivative E (δ := 0) le_rfl (by norm_num) (by norm_num; exact h)
  norm_num at hs ⊢
  exact hs


/-- For a rank event `R` disjoint from the detected set, compute the
upper tail of its weighted mass. Applying this with the high-order
vanishing event requires the parity and vanishing implication separately. -/
theorem rank_tail (E R : F.Event) {A : ℝ} {S : ℝ → ℝ} (hA : 0 < A)
    (hS : ContinuousAt S A) (hn : 0 ≤ S A) (h : F.RankProfiles E A S)
    (htot : Tendsto F.total atTop (𝓝 1))
    (hdis : ∀ k i, i ∈ R k → i ∉ E k) :
    ∀ p : ℝ, 1 / (1 + S A) < p → ∀ᶠ k in atTop, F.mass R k < p := by
  have hmass : ∀ k, F.mass E k + F.mass R k ≤ F.total k := by
    intro k
    unfold mass total mean
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp only
    by_cases hi : i ∈ R k
    · simp [hi, hdis k i hi]
    · simp only [if_neg hi, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (by split <;> norm_num) (F.nonneg k i)
  intro p hp
  have hsplit : 1 / (1 + S A) + S A / (1 + S A) = 1 := by
    rw [← add_div, div_self (by positivity)]
  obtain ⟨q, hq, hq'⟩ := exists_between (show 1 - p < S A / (1 + S A) by linarith)
  filter_upwards [(F.rank_fraction E hA hS hn h) q hq',
    htot.eventually_lt_const (show 1 < p + q by linarith)] with k hv hw
  linarith [hmass k]


/-- In §§10, 21 and 28 the complement of the event is split into a
typical set, where the normalized statistic is uniformly small, and a bad
set of vanishing mass. Its contribution is controlled by a second moment. -/
theorem leakage_tendsto_zero (E bad : F.Event) (V : F.Stat)
    {Q d : ℕ → ℝ} {s C : ℝ} (hQ : Tendsto Q atTop (𝓝 s))
    (hs : ∀ᶠ k in atTop, F.second V k ≤ Q k)
    (ht : Tendsto F.total atTop (𝓝 C)) (hb : Tendsto (F.mass bad) atTop (𝓝 0))
    (hd : Tendsto d atTop (𝓝 0))
    (hsmall : ∀ᶠ k in atTop, ∀ i, i ∉ E k → i ∉ bad k → |V k i| ≤ d k) :
    Tendsto (F.leakage E V) atTop (𝓝 0) := by
  let W : F.Stat := fun k i => if i ∈ E k then 0 else V k i
  have hW : ∀ k, F.second W k ≤ F.second V k := by
    intro k
    unfold second mean
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (F.nonneg k i)
    dsimp [W]
    split
    · simpa using sq_nonneg (V k i)
    · exact le_rfl
  have hbad : Tendsto (fun k => F.mean W k - F.leakage bad W k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hup : Tendsto (fun k => Real.sqrt (F.mass bad k * Q k)) atTop (𝓝 0) := by
      simpa only [zero_mul, Real.sqrt_zero] using (hb.mul hQ).sqrt
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hup
    filter_upwards [hs] with k hk
    exact Real.abs_le_sqrt ((F.cauchy bad W k).trans
      (mul_le_mul_of_nonneg_left ((hW k).trans hk) (F.mass_nonneg bad k)))
  have hgood : Tendsto (F.leakage bad W) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hup : Tendsto (fun k => F.total k * |d k|) atTop (𝓝 0) := by
      simpa only [abs_zero, mul_zero] using ht.mul hd.abs
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hup
    filter_upwards [hsmall] with k hk
    unfold total leakage mean
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (F.nonneg k i), mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (F.nonneg k i)
    by_cases hi : i ∈ bad k
    · simp [hi]
    by_cases he : i ∈ E k
    · simp [hi, W, he]
    simpa [hi, W, he] using (hk i he hi).trans (le_abs_self (d k))
  change Tendsto (F.mean W) atTop (𝓝 0)
  simpa only [sub_add_cancel, add_zero] using hbad.add hgood


/-- Assemble the two moments of the sum in Theorem 19.1 from the exact
diagonal and off-diagonal limits in Proposition 12.1. Each summand may
have either sign, including on the common failure set. -/
theorem fixed_list_of_pairs (E : F.Event) (t : ℕ)
    (h : ∀ θ : ℝ, 0 < θ → θ < 1/3 → ∃ V : Fin t → F.Stat,
      (∀ i, Tendsto (F.mean (V i)) atTop (𝓝 1)) ∧
      (∀ i, Tendsto (F.leakage E (V i)) atTop (𝓝 0)) ∧
      (∀ i j, Tendsto (F.mean fun k x => V i k x * V j k x) atTop
        (𝓝 (1 + if i = j then 1 / θ else 0)))) :
    Lower (F.mass E) ((t : ℝ) / (t + 3)) := by
  apply F.fixed_list E t
  intro θ hθ ht
  obtain ⟨V, h1, h0, h2⟩ := h θ hθ ht
  let Y : F.Stat := fun k x => ∑ i, V i k x
  have sum_mean (U : Fin t → F.Stat) (k : ℕ) :
      F.mean (fun k x => ∑ i, U i k x) k = ∑ i, F.mean (U i) k := by
    simp only [mean, Finset.mul_sum]
    rw [Finset.sum_comm]
  have sum_first : F.mean Y = fun k => ∑ i, F.mean (V i) k := by
    funext k; exact sum_mean V k
  have sum_leak : F.leakage E Y = fun k => ∑ i, F.leakage E (V i) k := by
    funext k
    unfold leakage
    rw [← sum_mean (fun i k x => if x ∈ E k then 0 else V i k x)]
    congr 1
    funext n x
    by_cases hx : x ∈ E n <;> simp [hx, Y]
  have sum_second : F.second Y = fun k =>
      ∑ i, ∑ j, F.mean (fun n x => V i n x * V j n x) k := by
    funext k
    let T : Fin t → Fin t → F.Stat := fun i j n x => V i n x * V j n x
    have eq : (fun n x => (Y n x)^2 : F.Stat) =
        fun n x => ∑ i, ∑ j, T i j n x := by
      funext n x
      simp only [Y, T, sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    unfold second
    rw [eq, sum_mean (fun i n x => ∑ j, T i j n x)]
    exact Finset.sum_congr rfl fun i _ => sum_mean (T i) k
  refine ⟨Y, F.second Y, ?_, ?_, ?_, Eventually.of_forall fun _ => le_rfl⟩
  · rw [sum_first]
    simpa using tendsto_finset_sum Finset.univ (fun i _ => h1 i)
  · rw [sum_leak]
    simpa using tendsto_finset_sum Finset.univ (fun i _ => h0 i)
  · rw [sum_second]
    simpa [Finset.sum_add_distrib, mul_add] using tendsto_finset_sum Finset.univ
      (fun i _ => tendsto_finset_sum Finset.univ (fun j _ => h2 i j))


/-- A finite union bound applied to the failure events. -/
theorem failed_blocks (E : F.Event) {s : ℕ} (G : Fin s → F.Event) (k : ℕ)
    (h : ∀ x, (∀ i, x ∈ G i k) → x ∈ E k) :
    F.total k - F.mass E k ≤ ∑ i, (F.total k - F.mass (G i) k) := by
  unfold total mass mean
  simp only [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin s))]
  refine Finset.sum_le_sum fun x _ => ?_
  have hn : ∀ i, 0 ≤ F.w k x * 1 - F.w k x * (if x ∈ G i k then 1 else 0) := by
    intro i
    split
    · simp
    · simpa using F.nonneg k x
  by_cases hE : x ∈ E k
  · rw [if_pos hE, sub_self]
    exact Finset.sum_nonneg fun i _ => hn i
  obtain ⟨i, hi⟩ := not_forall.mp (mt (h x) hE)
  have hs := Finset.single_le_sum (f := fun j =>
    F.w k x * 1 - F.w k x * (if x ∈ G j k then 1 else 0))
    (fun j _ => hn j) (Finset.mem_univ i)
  simpa only [if_neg hE, if_neg hi] using hs

/-- The density-one step of Theorem 19.1. For every fixed `J` use `s`
blocks of size `J`. It suffices for the joint occurrence in all blocks
to imply the target event eventually, with no uniformity in `J`. -/
theorem growing_prefix (E : F.Event) (s : ℕ) (htot : ∀ k, F.total k = 1)
    (h : ∀ J : ℕ, 0 < J → ∃ G : Fin s → F.Event,
      (∀ i, Lower (F.mass (G i)) ((J : ℝ) / (J + 3))) ∧
      ∀ᶠ k in atTop, ∀ x, (∀ i, x ∈ G i k) → x ∈ E k) :
    Tendsto (F.mass E) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨?_, fun p hp => Eventually.of_forall fun k =>
    lt_of_le_of_lt ((F.mass_le_total E k).trans_eq (htot k)) hp⟩
  intro p hp
  have hp0 : 0 < 1 - p := by linarith
  obtain ⟨J, hJ⟩ := exists_nat_gt ((s : ℝ) * 6 / (1 - p))
  have hJ0 : 0 < J := by
    have : 0 < (J : ℝ) := lt_of_le_of_lt (by positivity) hJ
    exact_mod_cast this
  obtain ⟨G, hg, hG⟩ := h J hJ0
  have hden : 0 < (J : ℝ) + 3 := by positivity
  have hx : 1 - 6 / ((J : ℝ) + 3) < J / ((J : ℝ) + 3) := by
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hden]
    linarith
  have hy : (s : ℝ) * (6 / ((J : ℝ) + 3)) < 1 - p := by
    rw [← mul_div_assoc, div_lt_iff₀ hden]
    nlinarith only [(div_lt_iff₀ hp0).mp hJ, hp0]
  filter_upwards [hG, eventually_all.mpr (fun i => hg i _ hx)] with k hk hki
  have bound := F.failed_blocks E G k hk
  simp only [htot] at bound
  have main : 1 - F.mass E k ≤ ∑ _i : Fin s, 6 / ((J : ℝ) + 3) :=
    bound.trans (Finset.sum_le_sum fun i _ => by linarith [hki i])
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at main
  linarith


/-- Event mass with an additional test. -/
def tested (E : F.Event) (V : F.Stat) (k : ℕ) : ℝ :=
  F.mean V k - F.leakage E V k

/-- Natural count. Weight zero on some indices is permitted. -/
def count (E : F.Event) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun i => i ∈ E k).card

theorem tested_constant (E : F.Event) (V : F.Stat) (k : ℕ) {c : ℝ}
    (hc : ∀ i, F.w k i * V k i = c) : F.tested E V k = c * F.count E k := by
  unfold tested mean leakage count
  simp only [mean, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ i : Fin (F.size k), if i ∈ E k then c else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ E k <;> simp [hi, hc]
    _ = _ := by rw [← Finset.sum_filter]; simp [mul_comm]

theorem tested_sub (E : F.Event) (V W : F.Stat) (k : ℕ) :
    F.tested E V k - F.tested E W k = F.tested E (fun n i => V n i - W n i) k := by
  unfold tested leakage mean
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ E k <;> simp [hi, mul_sub]

/-- §11. For test approximants `P j` the constants in the eventual L²
estimates may only be valid after a weight depending on `j`. The same
event must be used in every estimate. -/
theorem local_to_global (E : F.Event) (W : F.Stat) (P : ℕ → F.Stat)
    {C b : ℝ} {e : ℕ → ℝ} (htot : ∀ᶠ k in atTop, F.total k ≤ C)
    (he : Tendsto e atTop (𝓝 0))
    (happrox : ∀ j, ∀ᶠ k in atTop,
      F.second (fun n i => P j n i - W n i) k ≤ e j)
    (htest : ∀ j, Lower (F.tested E (P j)) b) :
    Lower (F.tested E W) b := by
  have herr : Tendsto (fun j => Real.sqrt (C * e j)) atTop (𝓝 0) := by
    simpa only [mul_zero, Real.sqrt_zero] using (tendsto_const_nhds.mul he
      (a := C)).sqrt
  refine lower_transfer tendsto_const_nhds herr htest fun j => ?_
  filter_upwards [htot, happrox j] with k hk hw
  let U : F.Stat := fun n i => P j n i - W n i
  have hn : 0 ≤ F.second U k := by
    unfold second mean
    exact Finset.sum_nonneg fun i _ => mul_nonneg (F.nonneg k i) (sq_nonneg (U k i))
  have hmass := (F.mass_le_total E k).trans hk
  have hC := (F.mass_nonneg E k).trans hmass
  have hbound : F.tested E U k ≤ Real.sqrt (C * e j) :=
    Real.le_sqrt_of_sq_le ((F.cauchy E U k).trans (mul_le_mul hmass hw hn hC))
  exact sub_le_iff_le_add'.mp ((F.tested_sub E (P j) W k).trans_le hbound)

/-- Starting from weighted lower bounds for fixed local approximants, use
the constant identity `w_i W_i = c_k` to deduce the ordinary-counting
statement. The normalizing limit `D` allows positive local mass other than one. -/
theorem ordinary_counting (E : F.Event) (W : F.Stat) (P : ℕ → F.Stat)
    {C b D : ℝ} {e c : ℕ → ℝ} (htot : ∀ᶠ k in atTop, F.total k ≤ C)
    (he : Tendsto e atTop (𝓝 0))
    (happrox : ∀ j, ∀ᶠ k in atTop,
      F.second (fun n i => P j n i - W n i) k ≤ e j)
    (htest : ∀ j, Lower (F.tested E (P j)) (D * b))
    (hw : ∀ᶠ k in atTop, ∀ i, F.w k i * W k i = c k)
    (hc : ∀ᶠ k in atTop, 0 < c k)
    (hd : Tendsto (fun k => c k * (F.size k : ℝ)) atTop (𝓝 D)) (hD : 0 < D) :
    Lower (fun k => (F.count E k : ℝ) / F.size k) b := by
  have ht := lower_ratio (F.local_to_global E W P htot he happrox htest) hd hD
  intro p hp
  filter_upwards [ht p hp, hw, hc] with k hk hwk hck
  rw [F.tested_constant E W k hwk, mul_div_mul_left _ _ hck.ne'] at hk
  exact hk

end Family
end QuadraticTwists.Moments

end
end

/-! ## Projection.lean -/
section
/-!
# Projection constants for quadratic twists

Exact estimates used in §§14–15 of R. Takloo-Bighash, *Quadratic twists of
modular and Hilbert modular forms in a single weight*. All terminating
decimals below denote rationals in ℝ. No estimated logarithm is an input.
This module also treats the local bilinear identities in §§10–12 and
the derivative bounds for the progression in §3.
-/

noncomputable section

namespace QuadraticTwists.Projection

/-- The length exponent used in §15. -/
def θ : ℝ := 3333 / 10000

/-- The extra rectangle in the semiprime projection. -/
def c₃ : ℝ :=
  1 / 8 - 13 / 32 * Real.log (4 / 3) - 9 / 32 * Real.log 2 +
    Real.log 2 * Real.log (4 / 3)

/-- The explicit projection variance in §14. -/
def c : ℝ :=
  (1 - 1 / 10000) / 2 + Real.log (3 / 2) +
    ((Real.log 2) ^ 2 - 5 / 4 * Real.log 2 + 1 / 2) / 2 +
    (1 / 4 - 1 / 10000) / 2 * Real.log (3 / 2) + c₃

/-- The part of the bound (15.2) independent of the error term. -/
def small (p : ℝ) : ℝ :=
  2 * Real.sqrt p + 2.52 * p ^ (1 / 4 : ℝ) + 4.58 * p ^ (1 / 6 : ℝ)

theorem length_margins :
    1 / 3 - θ = 1 / 30000 ∧ 1 - 3 * θ = 1 / 10000 ∧
    2 - 6 * θ = 1 / 5000 := by
  norm_num [θ]

theorem log_two_bounds : 0.69314 < Real.log 2 ∧ Real.log 2 < 0.69315 := by
  constructor <;> linarith only [Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- Expand at x = 1/3 using the remainder in Mathlib's Taylor estimate
for log(1-x). The identity log(2/3) = -log(3/2) fixes the sign. -/
theorem log_three_halves_bounds :
    0.40546 < Real.log (3 / 2) ∧ Real.log (3 / 2) < 0.40547 := by
  have ha : |(1 : ℝ) / 3| = 1 / 3 := abs_of_pos (by norm_num)
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 3) (by rw [ha]; norm_num) 13
  rw [ha] at h
  rw [show (1 : ℝ) - 1 / 3 = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  constructor <;> linarith only [h₁, h₂]

theorem log_four_thirds_bounds :
    0.28767 < Real.log (4 / 3) ∧ Real.log (4 / 3) < 0.28769 := by
  rw [show (4 : ℝ) / 3 = 2 / (3 / 2) by norm_num,
    Real.log_div (by norm_num) (by norm_num)]
  obtain ⟨a, b⟩ := log_two_bounds
  obtain ⟨d, e⟩ := log_three_halves_bounds
  constructor <;> linarith

theorem c₃_bounds : 0.0125 < c₃ ∧ c₃ < 0.0127 := by
  obtain ⟨a, b⟩ := log_two_bounds
  obtain ⟨d, e⟩ := log_four_thirds_bounds
  have lo := mul_le_mul a.le d.le (by norm_num) (by linarith)
  have hi := mul_le_mul b.le e.le (by linarith) (by norm_num)
  unfold c₃
  constructor <;> linarith

theorem c_bounds : 1.025 < c ∧ c < 1.027 := by
  obtain ⟨a, b⟩ := log_two_bounds
  obtain ⟨d, e⟩ := log_three_halves_bounds
  obtain ⟨f, g⟩ := c₃_bounds
  have lo := pow_le_pow_left₀ (by norm_num) a.le 2
  have hi := pow_le_pow_left₀ (by linarith) b.le 2
  unfold c
  constructor <;> linarith

theorem residual_sq : 0 < 2 / θ - 2 * c ∧ 2 / θ - 2 * c < (2 - 0.012)^2 := by
  obtain ⟨a, b⟩ := c_bounds
  unfold θ
  constructor <;> linarith

theorem residual_gap : 0.012 < 2 - Real.sqrt (2 / θ - 2 * c) := by
  have h := (Real.sqrt_lt residual_sq.1.le (by norm_num : (0 : ℝ) ≤ 2 - 0.012)).2
    residual_sq.2
  linarith

theorem fourth_root_bound {p : ℝ} (hp : 0 ≤ p) (hl : p ≤ 1 / 10^16) :
    p ^ (1 / 4 : ℝ) ≤ 0.0001 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num)
    (show (4 : ℕ) ≠ 0 by decide)).mp
  rw [← Real.rpow_mul_natCast hp]
  norm_num
  linarith

theorem sixth_root_bound {p : ℝ} (hp : 0 ≤ p) (hl : p ≤ 1 / 10^16) :
    p ^ (1 / 6 : ℝ) ≤ 0.00216 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num)
    (show (6 : ℕ) ≠ 0 by decide)).mp
  rw [← Real.rpow_mul_natCast hp]
  norm_num
  linarith

theorem small_lt {p : ℝ} (hp : 0 ≤ p) (hl : p ≤ 1 / 10^16) :
    small p < 0.011 := by
  have h2 : Real.sqrt p ≤ 0.00000001 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by norm_num, hl.trans (by norm_num)⟩
  have h4 := fourth_root_bound hp hl
  have h6 := sixth_root_bound hp hl
  unfold small
  linarith

/-- The numerical contradiction in §15 with slack for the asymptotic errors. -/
theorem projection_separation {p : ℝ} (hp : 0 ≤ p)
    (he : 2 - Real.sqrt (2 / θ - 2 * c) ≤ small p + 0.001) :
    1 / 10^16 < p := by
  by_contra! hl
  linarith only [he, small_lt hp hl, residual_gap]

/-! ## Fourth and third norm estimates in the proof of Lemma 14.1 -/

/-- The constants in the norm estimates before rounding. -/
def primeCost := (3 : ℝ) ^ (1 / 4 : ℝ) *
  Real.sqrt ((1 - 1 / 10000) / 2 + Real.log (3 / 2))

def firstCost := (15 : ℝ) ^ (1 / 3 : ℝ) *
  Real.sqrt ((Real.log 2 / 4 - 1 / 8) * Real.log 2)

def diagonalCost := 2 - 2 * Real.log 2

def secondCost := (10395 : ℝ) ^ (1 / 12 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) *
  Real.sqrt ((1 / 4 - 1 / 10000) / 2 * Real.log (3 / 2))

def thirdCost := (15 : ℝ) ^ (1 / 3 : ℝ) * (1 / 2 : ℝ) *
  Real.sqrt (Real.log 2 * Real.log (4 / 3))

private theorem pow_root {a : ℝ} (ha : 0 ≤ a) (n m : ℕ) (hn : n ≠ 0) :
    (a ^ (1 / (n : ℝ))) ^ (n * m) = a ^ m := by
  rw [pow_mul, one_div, Real.rpow_inv_natCast_pow ha hn]

private theorem pow_sqrt {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    Real.sqrt a ^ (2 * n) = a ^ n := by
  rw [pow_mul, Real.sq_sqrt ha]

theorem primeCost_lt : primeCost < 1.26 := by
  obtain ⟨a, b⟩ := log_three_halves_bounds
  have nonneg : 0 ≤ (1 - 1 / 10000) / 2 + Real.log (3 / 2) := by linarith
  unfold primeCost
  apply (pow_lt_pow_iff_left₀ (by positivity) (by norm_num)
    (show (4 : ℕ) ≠ 0 by decide)).mp
  rw [mul_pow, show ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 3 ^ 1 from
         pow_root (by norm_num) 4 1 (by decide),
       show Real.sqrt _ ^ 4 = _ from pow_sqrt nonneg 2]
  have hi := pow_le_pow_left₀ nonneg (add_le_add_left b.le _) 2
  linarith

theorem firstCost_lt : firstCost < 0.46 := by
  obtain ⟨a, b⟩ := log_two_bounds
  have lo : 0 ≤ Real.log 2 / 4 - 1 / 8 := by linarith
  have hi : Real.log 2 / 4 - 1 / 8 ≤ 0.69315 / 4 - 1 / 8 := by linarith
  have nonneg := mul_nonneg lo (by linarith : 0 ≤ Real.log 2)
  have cmp := mul_le_mul hi b.le (by linarith) (by norm_num)
  unfold firstCost
  apply (pow_lt_pow_iff_left₀ (by positivity) (by norm_num)
    (show (6 : ℕ) ≠ 0 by decide)).mp
  rw [mul_pow, show ((15 : ℝ) ^ (1 / 3 : ℝ)) ^ 6 = 15 ^ 2 from
        pow_root (by norm_num) 3 2 (by decide),
      show Real.sqrt _ ^ 6 = _ from pow_sqrt nonneg 3]
  linarith only [pow_le_pow_left₀ nonneg cmp 3]

theorem diagonalCost_lt : diagonalCost < 0.62 := by
  unfold diagonalCost
  linarith only [log_two_bounds.1]

theorem secondCost_lt : secondCost < 0.65 := by
  obtain ⟨a, b⟩ := log_three_halves_bounds
  have nonneg : 0 ≤ (1 / 4 - 1 / 10000) / 2 * Real.log (3 / 2) := by linarith
  have hi := mul_le_mul_of_nonneg_left b.le
    (by norm_num : (0 : ℝ) ≤ (1 / 4 - 1 / 10000) / 2)
  unfold secondCost
  apply (pow_lt_pow_iff_left₀ (by positivity) (by norm_num)
    (show (12 : ℕ) ≠ 0 by decide)).mp
  rw [mul_pow, mul_pow, show ((10395 : ℝ) ^ (1 / 12 : ℝ)) ^ 12 = 10395 ^ 1 from
        pow_root (by norm_num) 12 1 (by decide),
      show ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 12 = 3 ^ 3 from
        pow_root (by norm_num) 4 3 (by decide),
      show Real.sqrt _ ^ 12 = _ from pow_sqrt nonneg 6]
  linarith only [pow_le_pow_left₀ nonneg hi 6]

theorem thirdCost_lt : thirdCost < 0.56 := by
  obtain ⟨a, b⟩ := log_two_bounds
  obtain ⟨d, e⟩ := log_four_thirds_bounds
  have nonneg := mul_nonneg (by linarith : 0 ≤ Real.log 2)
    (by linarith : 0 ≤ Real.log (4 / 3))
  have cmp := mul_le_mul b.le e.le (by linarith) (by norm_num)
  unfold thirdCost
  apply (pow_lt_pow_iff_left₀ (by positivity) (by norm_num)
    (show (6 : ℕ) ≠ 0 by decide)).mp
  rw [mul_pow, mul_pow, show ((15 : ℝ) ^ (1 / 3 : ℝ)) ^ 6 = 15 ^ 2 from
        pow_root (by norm_num) 3 2 (by decide),
      show Real.sqrt _ ^ 6 = _ from pow_sqrt nonneg 3]
  linarith only [pow_le_pow_left₀ nonneg cmp 3]

theorem semiprimeCost_lt : firstCost + diagonalCost + secondCost + thirdCost < 2.29 := by
  linarith only [firstCost_lt, diagonalCost_lt, secondCost_lt, thirdCost_lt]

theorem totalCost_lt :
    2 + 2 * (primeCost + firstCost + diagonalCost + secondCost + thirdCost) < 10 := by
  linarith only [primeCost_lt, semiprimeCost_lt]

/-! ## Evaluation of the four integral contributions in §14 -/

open Set intervalIntegral
open MeasureTheory (volume)

/-- Coefficient detected by a prime. -/
def b₁ (t : ℝ) : ℝ := min t 1

/-- Coefficient detected by a product of distinct primes. -/
def b₂ (t u : ℝ) : ℝ :=
  1 - max (1 - t) 0 - max (1 - u) 0 + max (1 - t - u) 0

theorem b₂_overlap {t u : ℝ} (ht : t ≤ 1) (hu : u ≤ 1) (h : 1 ≤ t + u) :
    b₂ t u = t + u - 1 := by
  unfold b₂
  rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
  ring

theorem b₂_separated {t u : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : 1 ≤ u) :
    b₂ t u = t := by
  unfold b₂
  rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

private lemma pos_of_interval {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ uIcc a b) :
    0 < x := lt_of_lt_of_le (lt_min ha hb) hx.1

private lemma integrate_linear_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B C : ℝ) :
    (∫ x in a..b, A * x + B + C * x⁻¹) =
    A * ((b^2 - a^2) / 2) + (b - a) * B + C * Real.log (b / a) := by
  have hid : IntervalIntegrable (fun x : ℝ => A * x) volume a b :=
    intervalIntegrable_id.const_mul A
  have hconst : IntervalIntegrable (fun _ : ℝ => B) volume a b :=
    intervalIntegrable_const B
  have hinv : IntervalIntegrable (fun x : ℝ => C * x⁻¹) volume a b := by
    apply IntervalIntegrable.const_mul
    exact intervalIntegrable_inv (f := fun x => x)
      (fun _ hx => (pos_of_interval ha hb hx).ne') continuousOn_id
  rw [intervalIntegral.integral_add (hid.add hconst) hinv,
    intervalIntegral.integral_add hid hconst, integral_const_mul, integral_id,
    integral_const, smul_eq_mul, integral_const_mul, integral_inv_of_pos ha hb]

private lemma inner_integral {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    (∫ u in a..b, (t + u - 1)^2 / (t*u)) =
    t⁻¹ * ((b^2 - a^2) / 2) + (b-a) * (2 - 2*t⁻¹) +
    (t - 2 + t⁻¹) * Real.log (b / a) := by
  rw [← integrate_linear_inv ha hb t⁻¹ (2 - 2*t⁻¹) (t - 2 + t⁻¹)]
  refine integral_congr ?_
  intro u hu
  have un := (pos_of_interval ha hb hu).ne'
  dsimp
  field_simp [ht.ne', un]
  ring

theorem third_region :
    (∫ t in (1/4 : ℝ)..(1/2), ∫ u in (3/4 : ℝ)..1, b₂ t u ^ 2 / (t*u)) = c₃ := by
  let L := Real.log (4/3)
  have h (t : ℝ) (ht : t ∈ uIcc (1/4 : ℝ) (1/2)) :
      (∫ u in (3/4 : ℝ)..1, b₂ t u ^ 2 / (t*u)) =
        L * t + (1/2 - 2*L) + (L - 9/32)*t⁻¹ := by
    rw [uIcc_of_le (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2)] at ht
    obtain ⟨ht₁, ht₂⟩ := ht
    have heq : (∫ u in (3/4 : ℝ)..1, b₂ t u ^ 2 / (t*u)) =
        ∫ u in (3/4 : ℝ)..1, (t + u - 1)^2 / (t*u) := by
      refine integral_congr ?_
      intro u hu
      rw [uIcc_of_le (by norm_num : (3 : ℝ) / 4 ≤ 1)] at hu
      obtain ⟨hu₁, hu₂⟩ := hu
      dsimp
      rw [b₂_overlap (by linarith) hu₂ (by linarith)]
    rw [heq, inner_integral (by norm_num) (by norm_num) (by linarith),
      show (1 : ℝ) / (3 / 4) = 4 / 3 by norm_num]
    dsimp [L]
    ring
  rw [intervalIntegral.integral_congr (show EqOn _ _ _ from h),
    integrate_linear_inv (by norm_num) (by norm_num)]
  rw [show ((1 : ℝ) / 2) / (1 / 4) = 2 by norm_num]
  unfold c₃
  dsimp [L]
  ring

theorem second_region :
    (∫ t in (1/100 : ℝ)..(1/2), ∫ u in (1 : ℝ)..(3/2), b₂ t u ^ 2 / (t*u)) =
    (1 / 4 - 1 / 10000) / 2 * Real.log (3 / 2) := by
  have h (t : ℝ) (ht : t ∈ uIcc (1/100 : ℝ) (1/2)) :
      (∫ u in (1 : ℝ)..(3/2), b₂ t u ^ 2 / (t*u)) = t * Real.log (3/2) := by
    rw [uIcc_of_le (by norm_num : (1 : ℝ) / 100 ≤ 1 / 2)] at ht
    obtain ⟨ht₁, ht₂⟩ := ht
    have heq : (∫ u in (1 : ℝ)..(3/2), b₂ t u ^ 2 / (t*u)) =
        ∫ u in (1 : ℝ)..(3/2), t * u⁻¹ := by
      refine integral_congr ?_
      intro u hu
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3 / 2)] at hu
      obtain ⟨hu₁, hu₂⟩ := hu
      dsimp
      rw [b₂_separated (by linarith) (by linarith) hu₁]
      field_simp [show t ≠ 0 by linarith, show u ≠ 0 by linarith]
      ring
    rw [heq, integral_const_mul, integral_inv_of_pos (by norm_num) (by norm_num), div_one]
  rw [integral_congr (show EqOn _ _ _ from h), integral_mul_const, integral_id]
  ring

theorem prime_region :
    (∫ t in (1/100 : ℝ)..(3/2), b₁ t ^ 2 / t) =
    (1 - 1 / 10000) / 2 + Real.log (3 / 2) := by
  have hlo : EqOn (fun x : ℝ => b₁ x ^ 2 / x) (fun x => x) (uIcc (1/100) 1) := by
    intro x hx
    rw [uIcc_of_le (by norm_num : (1 : ℝ)/100 ≤ 1)] at hx
    dsimp [b₁]
    rw [min_eq_left hx.2]
    field_simp [show x ≠ 0 by linarith [hx.1]]
    ring
  have hhi : EqOn (fun x : ℝ => b₁ x ^ 2 / x) (fun x => x⁻¹) (uIcc 1 (3/2)) := by
    intro x hx
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3/2)] at hx
    simp [b₁, min_eq_right hx.1]
  have il : IntervalIntegrable (fun x : ℝ => b₁ x ^ 2 / x) volume (1/100) 1 :=
    (continuousOn_id.congr hlo).intervalIntegrable
  have ir : IntervalIntegrable (fun x : ℝ => b₁ x ^ 2 / x) volume 1 (3/2) := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.congr ?_ hhi)
    exact continuousOn_id.inv₀ (fun _ hx =>
      (pos_of_interval (by norm_num) (by norm_num) hx).ne')
  rw [← integral_add_adjacent_intervals il ir, integral_congr hlo, integral_congr hhi,
    integral_id, integral_inv_of_pos (by norm_num) (by norm_num), div_one]
  ring

private def triangleKernel (t : ℝ) : ℝ :=
  t⁻¹ * ((1 - t^2) / 2) + (1 - t) * (2 - 2*t⁻¹) +
    (t - 2 + t⁻¹) * (-Real.log t)

private def trianglePrimitive (t : ℝ) : ℝ :=
  (1 - t^2) / 2 * Real.log t - (1-t)^2 - 2 * (1-t) * Real.log t -
    (Real.log t)^2 / 2

private theorem triangle_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt trianglePrimitive (triangleKernel t) t := by
  have hx : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  have hm := hx.const_sub 1
  have hl := Real.hasDerivAt_log ht.ne'
  have hc := (((((hx.pow 2).const_sub 1).div_const 2).mul hl).sub (hm.pow 2)).sub
    ((hm.const_mul 2).mul hl)
  convert hc.sub ((hl.pow 2).div_const 2) using 1
  dsimp [triangleKernel]
  ring

theorem first_region :
    (∫ t in (1/2 : ℝ)..1, ∫ u in t..1, b₂ t u ^ 2 / (t*u)) =
    ((Real.log 2)^2 - 5 / 4 * Real.log 2 + 1 / 2) / 2 := by
  have h (t : ℝ) (ht : t ∈ uIcc (1/2 : ℝ) 1) :
      (∫ u in t..1, b₂ t u ^ 2 / (t*u)) = triangleKernel t := by
    rw [uIcc_of_le (by norm_num : (1 : ℝ) / 2 ≤ 1)] at ht
    obtain ⟨ht₁, ht₂⟩ := ht
    have heq : (∫ u in t..1, b₂ t u ^ 2 / (t*u)) =
        ∫ u in t..1, (t + u - 1)^2 / (t*u) := by
      refine integral_congr ?_
      intro u hu
      rw [uIcc_of_le ht₂] at hu
      obtain ⟨hu₁, hu₂⟩ := hu
      dsimp
      rw [b₂_overlap ht₂ hu₂ (by linarith)]
    rw [heq, inner_integral (by linarith) (by norm_num) (by linarith), one_div,
      Real.log_inv, one_pow]
    rfl
  have hc : ContinuousOn triangleKernel (uIcc (1/2 : ℝ) 1) := by
    intro x hx
    have hx' := (pos_of_interval (by norm_num) (by norm_num) hx).ne'
    apply ContinuousAt.continuousWithinAt
    unfold triangleKernel
    fun_prop (disch := exact hx')
  rw [integral_congr (show EqOn _ _ _ from h),
    integral_eq_sub_of_hasDerivAt (fun x hx =>
      triangle_deriv (pos_of_interval (by norm_num) (by norm_num) hx)) hc.intervalIntegrable]
  unfold trianglePrimitive
  rw [Real.log_one, one_div (2 : ℝ), Real.log_inv]
  ring

/-- Eq. (14.7), with all three semiprime regions as iterated interval integrals. -/
theorem projection_integral :
    (∫ t in (1/100 : ℝ)..(3/2), b₁ t ^ 2 / t) +
    (∫ t in (1/2 : ℝ)..1, ∫ u in t..1, b₂ t u ^ 2 / (t*u)) +
    (∫ t in (1/100 : ℝ)..(1/2), ∫ u in (1 : ℝ)..(3/2), b₂ t u ^ 2 / (t*u)) +
    (∫ t in (1/4 : ℝ)..(1/2), ∫ u in (3/4 : ℝ)..1, b₂ t u ^ 2 / (t*u)) = c := by
  rw [prime_region, first_region, second_region, third_region]
  rfl

/-! ## The local squarefree change of basis in §§10 and 12 -/

/-- Apply the inverse of Vₚ to both arguments of Aₚ. The scalar bilinear
formulation also proves the mixed matrix entries by polarization. -/
theorem ordinary_change_basis (p x y u v : ℝ) (hp : 1 < p) :
    (x - 2 / p * y) * (u - 2 / p * v) +
      2 / p * ((x - 2 / p * y) * v + (u - 2 / p * v) * y) +
      (p + 3) / p ^ 2 * y * v =
    x * u + (p - 1) / p ^ 2 * y * v := by
  field_simp [show p ≠ 0 by linarith]
  ring

/-- Apply the same inverse to the logarithmic form Dₚ. -/
theorem logarithmic_change_basis (p x y u v : ℝ) (hp : 1 < p) :
    1 / p * ((x - 2 / p * y) * v + (u - 2 / p * v) * y) +
      3 / p ^ 2 * y * v =
    1 / p * (x * v + u * y) - y * v / p ^ 2 := by
  field_simp [show p ≠ 0 by linarith]
  ring

/-- The minus sign in the logarithmic main term reverses the sign of
the diagonalized logarithmic form. -/
theorem signed_log_contribution (p z : ℝ) (hp : 1 < p) :
    -(2 / p * z * (-p * z / (p-1)) - (-p * z / (p-1)) ^ 2 / p ^ 2) =
      (2 / (p-1) + 1 / (p-1)^2) * z ^ 2 := by
  field_simp [show p ≠ 0 by linarith, show p-1 ≠ 0 by linarith]
  ring

/-- Eq. (12.1) with a permitted to vanish, as required in §20.5.
Use a = 0 at a ramified place and a = ±1/√p at an unramified one. -/
theorem density_cancellation (a t : ℝ) (ha : a^2 < 1) :
    1 + (2 * a^2 - a*t) / (1-a^2) =
      (1-a^2)⁻¹ * (1-a*t+a^2) := by
  field_simp [show 1-a^2 ≠ 0 by linarith]
  ring

/-- Local comparison of mixed and ordinary densities in §20.5.
In particular the inequality holds when exactly one argument vanishes. -/
theorem density_ratio_ge_one (a b : ℝ) (ha : a ^ 2 < 1) (hb : b ^ 2 < 1) :
    1 ≤ (1 - a*b) / Real.sqrt ((1-a^2) * (1-b^2)) := by
  have hp : 0 < (1-a^2) * (1-b^2) := mul_pos (by linarith) (by linarith)
  rw [le_div_iff₀ (Real.sqrt_pos.2 hp), one_mul, Real.sqrt_le_iff]
  constructor <;> nlinarith only [ha, hb, sq_nonneg (a - b)]

/-- Evaluation of the two linear choices and their product at an unramified
prime. Here a and b are the two signed reciprocal square roots of p. -/
theorem mixed_local_values (a b p : ℝ)
    (ha : p * a^2 = 1) (hb : p * b^2 = 1) :
    (2 - a*p*(a+b)) / (p-1) = (1 - a*b*p) / (p-1) ∧
    (2 - b*p*(a+b)) / (p-1) = (1 - a*b*p) / (p-1) ∧
    (4 - 2*p*(a+b)*(a+b) + a*b*p^2*(1 + a^2 + a*b + b^2)) / (p-1)^2 =
      ((p-2)*(a*b*p) + 1) / (p-1)^2 := by
  have he : (a*b*p)^2 = 1 := by
    calc (a*b*p)^2 = (p*a^2) * (p*b^2) := by ring
         _ = 1 := by rw [ha, hb, mul_one]
  have h₁ := congrArg (fun x => a*b*p*x) ha
  have h₂ := congrArg (fun x => a*b*p*x) hb
  dsimp only at h₁ h₂
  refine ⟨?_, ?_, ?_⟩ <;> apply congrArg (fun x : ℝ => x / _) <;>
    linarith only [ha, hb, he, h₁, h₂]

/-- The Euler factor at s=w=0 from the four choices in §12. -/
theorem sum_local_values (p e : ℝ) (hp : 1 < p) :
    1 + 2 * ((1-e) / (p-1)) + ((p-2)*e+1) / (p-1)^2 =
      (1-e/p)/(1-1/p)^2 := by
  have hn : p ≠ 0 := by linarith
  rw [show (1 : ℝ)-1/p = (p-1)/p by field_simp]
  field_simp [hn, show p-1 ≠ 0 by linarith]
  ring

/-! ## The phase derivative in §3

The arctangent form allows the two derivatives to be taken separately
and the cancellation to be carried out over the reals.
-/

def phase (x y : ℝ) : ℝ :=
  Real.arctan (x ^ (1/2 : ℝ) / y ^ (1/2 : ℝ))

theorem phase_eq {x y : ℝ} (hx : 0 < x) :
    phase x y = Real.arctan (Real.sqrt (x / y)) := by
  rw [Real.sqrt_div hx.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  rfl

/-- The derivative along a line of constant sum. -/
def phaseDifference (x y : ℝ) :=
  deriv (fun z => phase z y) x - deriv (phase x) y

private theorem root_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z : ℝ => z ^ (1/2 : ℝ)) (1 / (2 * x ^ (1/2 : ℝ))) x := by
  have h := Real.hasDerivAt_rpow_const (p := (1/2 : ℝ)) (.inl hx.ne')
  rw [show (1/2 : ℝ) - 1 = -(1/2) by norm_num, Real.rpow_neg hx.le] at h
  convert h using 1
  ring

theorem phase_difference {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    phaseDifference x y = 1 / (2 * Real.sqrt (x*y)) := by
  have ax : 0 < x ^ (1/2 : ℝ) := by positivity
  have ay : 0 < y ^ (1/2 : ℝ) := by positivity
  have hd := ((root_deriv hx).div_const (y ^ (1/2 : ℝ))).arctan
  have he := ((hasDerivAt_const y (x ^ (1/2 : ℝ))).div (root_deriv hy) ay.ne').arctan
  unfold phaseDifference phase
  rw [hd.deriv, he.deriv, Real.sqrt_mul hx.le,
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  generalize x ^ (1/2 : ℝ) = a at ax ⊢
  generalize y ^ (1/2 : ℝ) = b at ay ⊢
  have hab : 0 < b ^ 2 + a ^ 2 := by positivity
  field_simp
  ring

private theorem phase_difference_pow {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    phaseDifference x y = (1/2 : ℝ) * x ^ (-(1/2) : ℝ) * y ^ (-(1/2) : ℝ) := by
  rw [phase_difference hx hy, Real.sqrt_mul hx.le, Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow, Real.rpow_neg hx.le, Real.rpow_neg hy.le]
  ring

private theorem phase_dx {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    deriv (fun z => phaseDifference z y) x =
      (-1/4 : ℝ) * x ^ (-(3/2) : ℝ) * y ^ (-(1/2) : ℝ) := by
  have hd := ((Real.hasDerivAt_rpow_const (p := (-(1/2) : ℝ))
    (.inl hx.ne')).const_mul (1/2 : ℝ)).mul_const (y ^ (-(1/2) : ℝ))
  have he := hd.congr_of_eventuallyEq (f₁ := fun z => phaseDifference z y) (by
    filter_upwards [lt_mem_nhds hx] with z hz using phase_difference_pow hz hy)
  rw [he.deriv, show (-(1/2) : ℝ) - 1 = -(3/2) by norm_num]
  ring

/-- Mixed derivative of the directional derivative, with the positive
factor 1/8 used in Lemma 3.1. -/
theorem phase_mixed {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    deriv (fun w => deriv (fun z => phaseDifference z w) x) y =
      1 / (8 * x ^ (3/2 : ℝ) * y ^ (3/2 : ℝ)) := by
  have hd := (Real.hasDerivAt_rpow_const (p := (-(1/2) : ℝ))
    (.inl hy.ne')).const_mul ((-1/4 : ℝ) * x ^ (-(3/2) : ℝ))
  have he := hd.congr_of_eventuallyEq
    (f₁ := fun w => deriv (fun z => phaseDifference z w) x) (by
    filter_upwards [lt_mem_nhds hy] with w hw using phase_dx hx hw)
  rw [he.deriv, show (-(1/2) : ℝ) - 1 = -(3/2) by norm_num,
    Real.rpow_neg hx.le, Real.rpow_neg hy.le]
  ring

/-! ## The finite-difference identity in the proof of Lemma 3.1 -/

private def gY (x y : ℝ) : ℝ := -Real.sqrt x / (2 * Real.sqrt y * (x + y))

private lemma hasDeriv_y {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (phase x) (gY x y) y := by
  have ay : 0 < y ^ (1/2 : ℝ) := by positivity
  have he := ((hasDerivAt_const y (x ^ (1/2 : ℝ))).div (root_deriv hy) ay.ne').arctan
  convert he using 1
  unfold gY
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have ea := Real.sq_sqrt hx.le
  have eb := Real.sq_sqrt hy.le
  generalize Real.sqrt x = a at ea ⊢
  generalize Real.sqrt y = b at eb ⊢
  simp only [← ea, ← eb] at hx hy ⊢
  have bn : b ≠ 0 := by intro h; simp [h] at hy
  have hn : b ^ 2 + a ^ 2 ≠ 0 := by linarith
  have hn' : a ^ 2 + b ^ 2 ≠ 0 := by linarith
  field_simp
  ring

private def shiftKernel (x y : ℝ) : ℝ :=
  (-1/4 : ℝ) * x ^ (-(1/2) : ℝ) * y ^ (-(3/2) : ℝ)

private lemma shift_int {x y h : ℝ} (hx : 0 < x) (hy : h < y) (hh : 0 ≤ h) :
    IntervalIntegrable (fun s => shiftKernel (x+s) (y-s)) volume 0 h := by
  apply ContinuousOn.intervalIntegrable
  intro s hs
  rw [uIcc_of_le hh] at hs
  have hp : 0 < x+s := by linarith [hs.1]
  have hq : 0 < y-s := by linarith [hs.2]
  apply ContinuousAt.continuousWithinAt
  unfold shiftKernel
  fun_prop (disch := first | exact hp.ne' | exact hq.ne' | left; positivity)

private lemma shift_formula {x y h : ℝ} (hx : 0 < x) (hy : h < y) (hh : 0 ≤ h) :
    (∫ s in (0:ℝ)..h, shiftKernel (x+s) (y-s)) = gY (x+h) (y-h) - gY x y := by
  let G := fun s : ℝ => -((x+s) ^ (1/2 : ℝ)) * (y-s) ^ (-(1/2) : ℝ) / (2*(x+y))
  have hG (s : ℝ) (hs : s ∈ uIcc 0 h) : HasDerivAt G (shiftKernel (x+s) (y-s)) s := by
    rw [uIcc_of_le hh] at hs
    have hp : 0 < x+s := by linarith [hs.1]
    have hq : 0 < y-s := by linarith [hs.2]
    have hc : 0 < x+y := by linarith
    have h1 := ((hasDerivAt_id' s).const_add x).rpow_const
      (p := (1/2 : ℝ)) (.inl hp.ne')
    have h2 := ((hasDerivAt_id' s).const_sub y).rpow_const
      (p := (-(1/2) : ℝ)) (.inl hq.ne')
    convert (h1.neg.mul h2).div_const (2*(x+y)) using 1
    dsimp [shiftKernel]
    rw [show (1/2 : ℝ) - 1 = -(1/2) by norm_num,
        show (-(1/2) : ℝ) - 1 = -(3/2) by norm_num,
        show (x+s) ^ (1/2 : ℝ) = (x+s) ^ (-(1/2) : ℝ) * (x+s) by
          rw [← Real.rpow_add_one hp.ne']; norm_num,
        show (y-s) ^ (-(1/2) : ℝ) = (y-s) ^ (-(3/2) : ℝ) * (y-s) by
          rw [← Real.rpow_add_one hq.ne']; norm_num]
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt hG (shift_int hx hy hh)]
  unfold G gY
  rw [add_zero, sub_zero, Real.rpow_neg (by linarith : (0:ℝ) ≤ y-h),
      Real.rpow_neg (by linarith : (0:ℝ) ≤ y)]
  simp only [Real.sqrt_eq_rpow, show x + h + (y-h) = x+y by ring, div_eq_mul_inv, mul_inv_rev]
  ring

private lemma step_formula {x y k : ℝ} (hx : 0 < x) (hy : 0 < y) (hk : 0 ≤ k) :
    (∫ t in (0:ℝ)..k,
      (1/8 : ℝ) * (1 / ((x+t) ^ (3/2 : ℝ) * y ^ (3/2 : ℝ)))) =
      shiftKernel (x+k) y - shiftKernel x y := by
  let G := fun t => shiftKernel (x+t) y
  have hd (t : ℝ) (ht : t ∈ uIcc 0 k) :
      HasDerivAt G ((1/8 : ℝ) * (1 / ((x+t) ^ (3/2 : ℝ) * y ^ (3/2 : ℝ)))) t := by
    rw [uIcc_of_le hk] at ht
    have hp : 0 < x+t := by linarith [ht.1]
    have h1 := ((hasDerivAt_id' t).const_add x).rpow_const
      (p := (-(1/2) : ℝ)) (.inl hp.ne')
    convert (h1.const_mul (-1/4 : ℝ)).mul_const (y ^ (-(3/2) : ℝ)) using 1
    dsimp
    rw [show (-(1/2) : ℝ) - 1 = -(3/2) by norm_num,
      Real.rpow_neg hp.le, Real.rpow_neg hy.le]
    ring
  have hi : IntervalIntegrable
      (fun t : ℝ => (1/8 : ℝ) * (1 / ((x+t) ^ (3/2 : ℝ) * y ^ (3/2 : ℝ)))) volume 0 k := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [uIcc_of_le hk] at ht
    have hp : 0 < x+t := by linarith [ht.1]
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := first | exact hp.ne' | positivity | left; positivity)
  rw [integral_eq_sub_of_hasDerivAt hd hi]
  simp [G]

private lemma double_shift_formula {x y h r : ℝ}
    (hx : 0 < x) (hy : h < y) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    (1/8 : ℝ) * (∫ s in (0:ℝ)..h, ∫ t in (0:ℝ)..r,
      1 / ((x+s+t) ^ (3/2 : ℝ) * (y-s) ^ (3/2 : ℝ))) =
    (gY (x+r+h) (y-h) - gY (x+r) y) - (gY (x+h) (y-h) - gY x y) := by
  have hx' : 0 < x+r := by linarith
  rw [← shift_formula hx' hy hh, ← shift_formula hx hy hh,
    ← integral_sub (shift_int hx' hy hh) (shift_int hx hy hh),
    ← integral_const_mul]
  refine integral_congr ?_
  intro s hs
  rw [uIcc_of_le hh] at hs
  dsimp
  rw [← integral_const_mul, add_right_comm x r s,
    step_formula (by linarith [hs.1]) (by linarith [hs.2]) hr]

/-- The two differences in §3. The scale A can be either sign of K−1. -/
def shifted (A x Q h k m : ℝ) : ℝ :=
  A * ((phase (x+Q*k+h) (Q*m-x-h) - phase (x+Q*k) (Q*m-x)) -
       (phase (x+h) (Q*m-x-h) - phase x (Q*m-x)))

/-- The derivative on the final progression in the proof of Lemma 3.1.
The two appearances of Q, in the prefactor and in the integration length,
are independent consequences of the chain rule and the lattice shift. -/
theorem shifted_derivative {x Q h k m : ℝ} (A : ℝ)
    (hx : 0 < x) (hy : h < Q*m-x) (hh : 0 ≤ h) (hr : 0 ≤ Q*k) :
    HasDerivAt (shifted A x Q h k)
      (Q*A/8 * (∫ s in (0:ℝ)..h, ∫ t in (0:ℝ)..Q*k,
        1 / ((x+s+t) ^ (3/2 : ℝ) * (Q*m-x-s) ^ (3/2 : ℝ)))) m := by
  have hd := ((hasDerivAt_id' m).const_mul Q).sub_const x
  have dh := hd.sub_const h
  have ha := (hasDeriv_y (show 0 < x+Q*k+h by linarith)
    (show 0 < Q*m-x-h by linarith)).comp m dh
  have hb := (hasDeriv_y (show 0 < x+Q*k by linarith)
    (show 0 < Q*m-x by linarith)).comp m hd
  have hc := (hasDeriv_y (show 0 < x+h by linarith)
    (show 0 < Q*m-x-h by linarith)).comp m dh
  have he := (hasDeriv_y hx (show 0 < Q*m-x by linarith)).comp m hd
  convert ((ha.sub hb).sub (hc.sub he)).const_mul A using 1
  rw [show Q*A/(8:ℝ) = Q*A*(1/8) by ring, mul_assoc,
    double_shift_formula hx hy hh hr]
  ring

private def curvature (x y : ℝ) := (1/8 : ℝ) *
  (1 / (x ^ (3/2 : ℝ) * y ^ (3/2 : ℝ)))

private lemma curvature_anti {x y X Y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hX : x ≤ X) (hY : y ≤ Y) :
    curvature X Y ≤ curvature x y := by
  unfold curvature
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul (Real.rpow_le_rpow hx.le hX (by norm_num))
    (Real.rpow_le_rpow hy.le hY (by norm_num)) (by positivity)
    (by have := hx.trans_le hX; positivity)

private lemma curvature_int {x y k : ℝ} (hx : 0 < x) (hy : 0 < y) (hk : 0 ≤ k) :
    IntervalIntegrable (fun t => curvature (x+t) y) volume 0 k := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  rw [uIcc_of_le hk] at ht
  have hp : 0 < x+t := by linarith [ht.1]
  apply ContinuousAt.continuousWithinAt
  unfold curvature
  fun_prop (disch := first | exact hp.ne' | positivity | left; positivity)

private def lineKernel (x y r s : ℝ) :=
    shiftKernel (x+r+s) (y-s) - shiftKernel (x+s) (y-s)

private theorem lineKernel_int {x y h r : ℝ}
    (hx : 0 < x) (hy : h < y) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    IntervalIntegrable (lineKernel x y r) volume 0 h :=
  (shift_int (show 0 < x+r by linarith) hy hh).sub (shift_int hx hy hh)

private theorem lineKernel_eq {x y h r s : ℝ}
    (hx : 0 < x) (hy : h < y) (hr : 0 ≤ r) (hs : s ∈ Icc 0 h) :
    lineKernel x y r s = ∫ t in (0:ℝ)..r, curvature (x+s+t) (y-s) := by
  unfold lineKernel curvature
  rw [add_right_comm x r s, step_formula (by linarith [hs.1]) (by linarith [hs.2]) hr]

private theorem shifted_deriv_integral {x Q h k m : ℝ} (A : ℝ)
    (hx : 0 < x) (hy : h < Q*m-x) (hh : 0 ≤ h) (hr : 0 ≤ Q*k) :
    deriv (shifted A x Q h k) m =
      Q*A * (∫ s in (0:ℝ)..h, lineKernel x (Q*m-x) (Q*k) s) := by
  rw [(shifted_derivative A hx hy hh hr).deriv, div_eq_mul_one_div, mul_assoc,
      double_shift_formula hx hy hh hr]
  unfold lineKernel
  rw [integral_sub (shift_int (show 0 < x + Q*k by linarith) hy hh)
    (shift_int hx hy hh), shift_formula (by linarith) hy hh, shift_formula hx hy hh]

/-- Monotonicity for a nonnegative phase scale on the admissible progression.
For the other sign take the negative phase. -/
theorem shifted_deriv_anti {x Q h k m n A : ℝ} (hx : 0 < x)
    (hQ : 0 < Q) (hA : 0 ≤ A) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hm : h < Q*m-x) (hmn : m ≤ n) :
    deriv (shifted A x Q h k) n ≤ deriv (shifted A x Q h k) m := by
  have hr := mul_nonneg hQ.le hk
  have hc : Q*m-x ≤ Q*n-x := by nlinarith
  have hn := hm.trans_le hc
  rw [shifted_deriv_integral A hx hm hh hr, shifted_deriv_integral A hx hn hh hr]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hQ.le hA)
  apply integral_mono_on hh (lineKernel_int hx hn hh hr) (lineKernel_int hx hm hh hr)
  intro s hs
  rw [lineKernel_eq hx hm hr hs, lineKernel_eq hx hn hr hs]
  have hxs : 0 < x+s := by linarith [hs.1]
  have hn' : 0 < Q*n-x-s := by linarith [hs.2]
  have hm' : 0 < Q*m-x-s := by linarith [hs.2]
  apply integral_mono_on hr (curvature_int hxs hn' hr) (curvature_int hxs hm' hr)
  intro t ht
  exact curvature_anti (by linarith [ht.1]) hm' le_rfl (by linarith)

private lemma curvature_scaled {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    curvature (2*u) (2*v) = curvature u v / 8 := by
  unfold curvature
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hu.le,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hv.le]
  have h2 : ((2:ℝ) ^ (3/2:ℝ)) ^ 2 = 8 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  field_simp
  have he := congrArg (fun z : ℝ => z * u ^ (3/2 : ℝ) * v ^ (3/2 : ℝ)) h2
  dsimp only at he
  linarith only [he]

private theorem lineKernel_bounds {x y h r u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hx : u ≤ x) (hy : v ≤ y-h) (hh : 0 ≤ h) (hr : 0 ≤ r)
    (hx' : x+r+h ≤ 2*u) (hy' : y ≤ 2*v) :
    (h*r) * (curvature u v / 8) ≤ (∫ s in (0:ℝ)..h, lineKernel x y r s) ∧
    (∫ s in (0:ℝ)..h, lineKernel x y r s) ≤ (h*r) * curvature u v := by
  have px := hu.trans_le hx
  have py : h < y := by linarith
  have hi := lineKernel_int px py hh hr
  have hconst (a z : ℝ) : (∫ _t in (0:ℝ)..a, z) = a * z := by
    rw [integral_const, smul_eq_mul, sub_zero]
  rw [mul_assoc h r, mul_assoc h r, ← hconst h, ← hconst h,
      ← curvature_scaled hu hv]
  constructor
  · apply integral_mono_on hh (intervalIntegrable_const _) hi
    intro s hs
    rw [lineKernel_eq px py hr hs, ← hconst r]
    have px' : 0 < x+s := by linarith [hs.1]
    have py' : 0 < y-s := by linarith [hs.2]
    apply integral_mono_on hr (intervalIntegrable_const _) (curvature_int px' py' hr)
    intro t ht
    exact curvature_anti (by linarith [ht.1]) py' (by linarith [ht.2, hs.2]) (by linarith [hs.1])
  · apply integral_mono_on hh hi (intervalIntegrable_const _)
    intro s hs
    rw [lineKernel_eq px py hr hs, ← hconst r]
    have px' : 0 < x+s := by linarith [hs.1]
    have py' : 0 < y-s := by linarith [hs.2]
    apply integral_mono_on hr (curvature_int px' py' hr) (intervalIntegrable_const _)
    intro t ht
    exact curvature_anti hu hv (by linarith [hs.1, ht.1]) (by linarith [hs.2])

/-- Pointwise inequalities preceding the last exponential-sum estimate in §3.
The hypotheses on the endpoints put the entire parallelogram in its box. -/
theorem shifted_deriv_bounds {x Q h k m K U V : ℝ}
    (hK : 2 ≤ K) (hQ : 0 < Q) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hu : 0 < U) (hv : 0 < V)
    (hx : U ≤ x) (hy : V ≤ Q*m-x-h)
    (hx' : x+Q*k+h ≤ 2*U) (hy' : Q*m-x ≤ 2*V)
    (D₀ : ℝ) (hD : D₀ = (U*V) ^ (3/2 : ℝ) / (K*Q^2))
    (hsteps : h*k ≤ D₀) :
    h*k/(128*D₀) ≤ deriv (shifted (K-1) x Q h k) m ∧
    deriv (shifted (K-1) x Q h k) m ≤ h*k/(8*D₀) ∧ h*k/(8*D₀) ≤ 1/8 := by
  have hr := mul_nonneg hQ.le hk
  have hpK : 0 < K := by linarith
  have hDpos : 0 < D₀ := by rw [hD]; positivity
  have hc : 0 ≤ curvature U V := by unfold curvature; positivity
  rw [shifted_deriv_integral (K-1) (hu.trans_le hx) (by linarith) hh hr]
  obtain ⟨hl,hr'⟩ := lineKernel_bounds hu hv hx hy hh hr hx' hy'
  have hscale : 0 ≤ Q * (K-1) := mul_nonneg hQ.le (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hscale)
    calc
      _ = Q * (K/2) * ((h*(Q*k)) * (curvature U V / 8)) := by
        rw [hD, Real.mul_rpow hu.le hv.le]
        unfold curvature
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hQ.le)
        (by positivity)
  · refine le_trans (mul_le_mul_of_nonneg_left hr' hscale) ?_
    calc
      _ ≤ Q * K * ((h*(Q*k)) * curvature U V) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hQ.le) (by positivity)
      _ = _ := by
        rw [hD, Real.mul_rpow hu.le hv.le]
        unfold curvature
        field_simp
        ring
  · rw [div_le_iff₀ (by positivity)]
    linarith

end QuadraticTwists.Projection

end
end

/-! ## Overlap.lean -/
section
/-! # Section 13, the intersection inequality for finite families
Weights may vanish, and the size of the family may change at every index.
The outer right limit and the inner lower limit are separate. -/
open Finset Filter Topology Real
noncomputable section
namespace QuadraticTwists

/-- One population, two signed variables and the approximating polynomial. -/
structure Row where
  n : ℕ
  law : Law n
  v : Fin n → ℝ
  w : Fin n → ℝ
  t : Fin n → ℝ

namespace Row
variable (r : Row)

def good (a : ℝ) := univ.filter fun i => a ≤ min |r.v i| |r.w i|
def prob (a : ℝ) := r.law.mass (r.good a)
def mixed := r.law.avg fun i => r.v i * r.w i
def sizeBound := r.law.norm univ r.v + r.law.norm univ r.w
def residual := r.law.sq univ (fun i => r.v i + r.w i - r.t i)

theorem prob_anti : Antitone r.prob := by
  intro a b hab
  apply r.law.mass_mono
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, hab.trans (mem_filter.mp hi).2⟩

theorem prob_nonneg (a : ℝ) : 0 ≤ r.prob a := r.law.mass_nonneg _
theorem prob_le (a : ℝ) : r.prob a ≤ 1 := r.law.mass_le_one _

/-- The bad complement costs at most a times the sum of the full L² norms. -/
theorem loss {a : ℝ} (ha : 0 ≤ a) :
    ∑ i ∈ (r.good a)ᶜ, r.law.w i * (r.v i * r.w i) ≤ a * r.sizeBound := by
  have point {x y : ℝ} (h : min |x| |y| < a) : x*y ≤ a * (|x| + |y|) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    rcases min_lt_iff.mp h with hx|hy
    · nlinarith only [mul_le_mul_of_nonneg_right hx.le (abs_nonneg y),
        mul_nonneg ha (abs_nonneg x)]
    · nlinarith only [mul_le_mul_of_nonneg_left hy.le (abs_nonneg x),
        mul_nonneg ha (abs_nonneg y)]
  calc
    _ ≤ ∑ i ∈ (r.good a)ᶜ, r.law.w i * (a * (|r.v i| + |r.w i|)) := by
      apply sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (r.law.nonneg i)
      apply point
      exact lt_of_not_ge fun ht => (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,ht⟩)
    _ ≤ ∑ i, r.law.w i * (a * (|r.v i| + |r.w i|)) := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      exact fun i _ _ => mul_nonneg (r.law.nonneg i)
        (mul_nonneg ha (add_nonneg (abs_nonneg _) (abs_nonneg _)))
    _ = a * ((∑ i, r.law.w i * |r.v i|) + ∑ i, r.law.w i * |r.w i|) := by
      rw [← sum_add_distrib, Finset.mul_sum]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (r.law.abs_avg_le r.v) (r.law.abs_avg_le r.w)) ha

/-- Non-asymptotic form. The statistic t may be any function on the population. -/
theorem intersection {a : ℝ} (ha : 0 ≤ a) :
    √(4 * (r.mixed - a * r.sizeBound)) ≤
      √r.residual + r.law.norm (r.good a) r.t := by
  let s := r.good a
  let f := fun i => r.v i + r.w i
  have lo : 4 * (r.mixed - a * r.sizeBound) ≤ r.law.sq s f := by
    have hsum : (∑ i ∈ sᶜ, r.law.w i * (r.v i * r.w i)) +
        (∑ i ∈ s, r.law.w i * (r.v i * r.w i)) = r.mixed :=
      sum_compl_add_sum s _
    have hl := r.loss ha
    change (∑ i ∈ sᶜ, r.law.w i * (r.v i * r.w i)) ≤ _ at hl
    calc
      _ ≤ 4 * (∑ i ∈ s, r.law.w i * (r.v i * r.w i)) := by linarith
      _ ≤ _ := by
        rw [Finset.mul_sum]
        apply sum_le_sum
        intro i _
        rw [mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ (r.law.nonneg i)
        dsimp [f]
        nlinarith only [sq_nonneg (r.v i - r.w i)]
  have tri := r.law.norm_triangle s (fun i => f i - r.t i) r.t
  simp only [sub_add_cancel] at tri
  exact (Real.sqrt_le_sqrt lo).trans (tri.trans
    (add_le_add (r.law.norm_le_full s _) le_rfl))

end Row

/-- The two estimates on the variables in §13, and the error of the projection. -/
structure OverlapData (R : ℕ → Row) (d : ℝ) : Prop where
  bounded : ∃ B : ℝ, ∀ᶠ k in atTop, (R k).sizeBound ≤ B
  mixed : Tendsto (fun k => (R k).mixed) atTop (𝓝 1)
  residual : Tendsto (fun k => (R k).residual) atTop (𝓝 d)

namespace OverlapData
variable {R : ℕ → Row} {d : ℝ}

/-- A bound on the restricted norm of the approximant for small events
forces a fixed positive threshold, uniformly in every sufficiently late row. -/
theorem force (H : OverlapData R d) {p m : ℝ} {M : ℕ → ℝ}
    (hM : Tendsto M atTop (𝓝 m)) (gap : √d + m < 2)
    (control : ∀ᶠ k in atTop, ∀ s, (R k).law.mass s ≤ p →
        (R k).law.norm s (R k).t ≤ M k) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop, p < (R k).prob a := by
  obtain ⟨B,hB⟩ := H.bounded
  have hsmall : ∀ᶠ a : ℝ in 𝓝[>] 0, √d + m < √(4 * (1 - a * B)) := by
    have hid : Tendsto (fun a : ℝ => a) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    refine tendsto_const_nhds.eventually_lt
      ((tendsto_const_nhds.mul (tendsto_const_nhds.sub (hid.mul_const B))).sqrt) ?_
    norm_num
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    exact gap
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  obtain ⟨a,ha,hgap⟩ := (hpos.and hsmall).exists
  change 0 < a at ha
  refine ⟨a,ha,?_⟩
  have ev : ∀ᶠ k in atTop, √(R k).residual + M k <
      √(4 * ((R k).mixed - a * B)) :=
    (H.residual.sqrt.add hM).eventually_lt
      ((tendsto_const_nhds.mul (H.mixed.sub_const (a * B))).sqrt) hgap
  filter_upwards [ev,control,hB] with k hk hc hb
  by_contra! h
  have lo : √(4 * ((R k).mixed - a * B)) ≤
      √(4 * ((R k).mixed - a * (R k).sizeBound)) :=
    Real.sqrt_le_sqrt (by nlinarith only [mul_le_mul_of_nonneg_left hb ha.le])
  exact not_le_of_gt hk (lo.trans (((R k).intersection ha.le).trans
    (add_le_add le_rfl (hc _ h))))

end OverlapData


/-- Any lower bound obtained at a single threshold passes to the lower limit. -/
theorem mass_liminf {x : ℕ → ℝ} (_h0 : ∀ k, 0 ≤ x k) (h1 : ∀ k, x k ≤ 1)
    {p : ℝ} (h : ∀ᶠ k in atTop, p ≤ x k) : p ≤ liminf x atTop :=
  le_liminf_of_le
    (isBoundedUnder_of_eventually_le (Eventually.of_forall h1)).isCoboundedUnder_ge h

def lowerMass (R : ℕ → Row) (a : ℝ) : ℝ :=
  liminf (fun k => (R k).prob a) atTop

lemma lowerMass_mono (R : ℕ → Row) : Antitone (lowerMass R) := by
  intro a b hab
  exact liminf_le_liminf (Eventually.of_forall fun k => (R k).prob_anti hab)
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun k => (R k).prob_nonneg b))
    (isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun k => (R k).prob_le a)).isCoboundedUnder_ge

lemma lowerMass_bdd (R : ℕ → Row) : BddAbove (lowerMass R '' Set.Ioi 0) := by
  refine ⟨1,?_⟩
  rintro _ ⟨a,_,rfl⟩
  apply liminf_le_of_le
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun k => (R k).prob_nonneg a))
  intro b hb
  obtain ⟨k,hk⟩ := hb.exists
  exact hk.trans ((R k).prob_le a)

/-- Lemma 13.1, with d denoting 2/θ - 2c. Taking the supremum over positive
thresholds is justified by the right-hand limit in the conclusion. -/
theorem lemma13_1 {R : ℕ → Row} {d : ℝ} (H : OverlapData R d)
    (hd : 0 < d) (h4 : d < 4)
    (third : ∃ C : ℕ → ℝ, Tendsto C atTop (𝓝 10) ∧
      ∀ᶠ k in atTop, (R k).law.moment 3 (R k).t ≤ (C k)^3) :
    ∃ L : ℝ, Tendsto (lowerMass R) (𝓝[>] 0) (𝓝 L) ∧
      ((2 - √d) / 10)^6 ≤ L := by
  refine ⟨_,(lowerMass_mono R).tendsto_nhdsGT 0,?_⟩
  obtain ⟨C,hC,hthird⟩ := third
  have h0 : 0 ≤ sSup (lowerMass R '' Set.Ioi 0) := by
    have hu : 0 ≤ lowerMass R 1 :=
      mass_liminf (fun k => (R k).prob_nonneg _) (fun k => (R k).prob_le _)
        (Eventually.of_forall fun k => (R k).prob_nonneg _)
    exact hu.trans (le_csSup (lowerMass_bdd R) ⟨1,Set.mem_Ioi.mpr (by norm_num),rfl⟩)
  apply le_of_not_gt
  intro hbad
  let p := sSup (lowerMass R '' Set.Ioi 0)
  have hroot : (p ^ (1/6 : ℝ)) ^ (6 : ℕ) = p := by
    rw [← Real.rpow_mul_natCast (show 0 ≤ p from h0)]
    norm_num
  have hpos : 0 < (2 - √d) / 10 := by
    have hs : √d < 2 := by nlinarith [Real.sq_sqrt hd.le]
    linarith
  have hp : p ^ (1/6 : ℝ) < (2 - √d) / 10 := by
    apply (pow_lt_pow_iff_left₀ (Real.rpow_nonneg h0 _) hpos.le (by decide : 6 ≠ 0)).mp
    rw [hroot]
    exact hbad
  obtain ⟨b,hb,hb'⟩ := exists_between hp
  have hb0 := (Real.rpow_nonneg h0 _).trans hb.le
  have pb : p < b^6 := by
    calc
      _ = (p ^ (1/6 : ℝ)) ^ (6 : ℕ) := hroot.symm
      _ < b^6 := (pow_lt_pow_iff_left₀ (Real.rpow_nonneg h0 _) hb0 (by decide : 6 ≠ 0)).mpr hb
  have gap : √d + 10 * b < 2 := by linarith
  have ctrl : ∀ᶠ k in atTop, ∀ s, (R k).law.mass s ≤ b^6 →
      (R k).law.norm s (R k).t ≤ C k * b := by
    filter_upwards [hthird, hC.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ) < 10))]
      with k hc hc0
    intro s hs
    have ht : 0 < C k := hc0
    refine ((R k).law.norm_le_third s _ ht.le hc).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ ht.le
    apply (pow_le_pow_iff_left₀
      (Real.rpow_nonneg ((R k).law.mass_nonneg s) _) hb0 (by decide : 6 ≠ 0)).mp
    rw [← Real.rpow_mul_natCast ((R k).law.mass_nonneg s)]
    norm_num
    exact hs
  obtain ⟨a,ha,he⟩ := H.force (hC.mul_const b) gap ctrl
  have he' : b^6 ≤ lowerMass R a :=
    mass_liminf (fun k => (R k).prob_nonneg a) (fun k => (R k).prob_le a)
      (he.mono fun _ h => h.le)
  exact not_le_of_gt pb (he'.trans (le_csSup (lowerMass_bdd R) ⟨a,ha,rfl⟩))

end QuadraticTwists

end
end

/-! ## General.lean -/
section
/-!
# The intersection lemma on general probability spaces

This second proof of (13.1) uses two pointwise supporting inequalities.
It allows a different underlying space in every row and any positive
third-norm bound C. No subsequence extraction or exchange of limits.
-/
open MeasureTheory Filter Topology Real
noncomputable section
namespace QuadraticTwists.General

structure Experiment where
  Ω : Type
  space : MeasurableSpace Ω
  μ : Measure Ω
  probability : IsProbabilityMeasure μ
  x : Ω → ℝ
  y : Ω → ℝ
  t : Ω → ℝ
  mx : Measurable x
  my : Measurable y
  xx : Integrable (fun i => x i ^ 2) μ
  yy : Integrable (fun i => y i ^ 2) μ
  xy : Integrable (fun i => x i * y i) μ
  err : Integrable (fun i => (x i + y i - t i)^2) μ
  third : Integrable (fun i => |t i|^3) μ

attribute [local instance] Experiment.space Experiment.probability

namespace Experiment
variable (r : Experiment)

def good (a : ℝ) : Set r.Ω := {i | a ≤ min |r.x i| |r.y i|}
def mass (a : ℝ) := r.μ.real (r.good a)
def size := 1 + (∫ i, r.x i ^ 2 ∂r.μ) + ∫ i, r.y i ^ 2 ∂r.μ
def mixed := ∫ i, r.x i * r.y i ∂r.μ
def residual := ∫ i, (r.x i + r.y i - r.t i)^2 ∂r.μ
def cube := ∫ i, |r.t i|^3 ∂r.μ

theorem mass_anti : Antitone r.mass := by
  intro a b hab
  exact measureReal_mono (fun _ hi => hab.trans hi)

theorem mass_nonneg (a : ℝ) : 0 ≤ r.mass a := measureReal_nonneg
theorem mass_le (a : ℝ) : r.mass a ≤ 1 :=
  (measureReal_mono (μ := r.μ) (Set.subset_univ (r.good a))).trans_eq
    measureReal_univ_eq_one

private theorem majorant {x y t a z u p : ℝ} (ha : 0 ≤ a) (hz : 0 < z)
    (hu : 0 < u) (hp : p = if a ≤ min |x| |y| then 1 else 0) :
    4 * (x*y) ≤ 4*a*(1 + x^2 + y^2) + (1+z)*(x+y-t)^2 +
      (1+1/z) * (2/(3*u)*|t|^3 + u^2/3*p) := by
  have all : 0 ≤ 4*a*(1+x^2+y^2) := by positivity
  rw [hp]
  split_ifs with h
  · have hu' : t^2 ≤ 2/(3*u)*|t|^3 + u^2/3*1 := by
      have h₁ := mul_nonneg (sq_nonneg (|t|-u)) (show 0 ≤ 2*|t|+u by positivity)
      rw [← sq_abs t]
      field_simp
      rw [le_div_iff₀ (by positivity), ← sq_abs t]
      linarith only [h₁]
    have hz' : (x+y)^2 ≤ (1+z)*(x+y-t)^2 + (1+1/z)*t^2 := by
      field_simp
      rw [le_div_iff₀ hz]
      linarith only [sq_nonneg (z*(x+y-t)-t)]
    linarith only [all, hz', sq_nonneg (x-y),
      mul_le_mul_of_nonneg_left hu' (show 0 ≤ 1+1/z by positivity)]
  · have small : x*y ≤ a*(1+x^2+y^2) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      rcases min_lt_iff.mp (lt_of_not_ge h) with h₁|h₂
      · refine (mul_le_mul_of_nonneg_right h₁.le (abs_nonneg _)).trans ?_
        apply mul_le_mul_of_nonneg_left _ ha
        nlinarith only [sq_abs y, sq_nonneg (|y|-1), sq_nonneg x, sq_nonneg y]
      · rw [mul_comm]
        refine (mul_le_mul_of_nonneg_right h₂.le (abs_nonneg _)).trans ?_
        apply mul_le_mul_of_nonneg_left _ ha
        nlinarith only [sq_abs x, sq_nonneg (|x|-1), sq_nonneg x, sq_nonneg y]
    have h₁ : 0 ≤ (1+z)*(x+y-t)^2 := by positivity
    have h₂ : 0 ≤ (1+1/z) * (2/(3*u)*|t|^3 + u^2/3*0) := by
      simp only [mul_zero, add_zero]
      positivity
    linarith only [h₁,h₂,small]

theorem estimate {a z u : ℝ} (ha : 0 ≤ a) (hz : 0 < z) (hu : 0 < u) :
    4*r.mixed ≤ 4*a*r.size + (1+z)*r.residual +
       (1+1/z) * (2/(3*u)*r.cube + u^2/3*r.mass a) := by
  have hs : MeasurableSet (r.good a) :=
    measurableSet_le measurable_const
      ((continuous_abs.measurable.comp r.mx).min (continuous_abs.measurable.comp r.my))
  have hi : Integrable ((r.good a).indicator (1 : r.Ω → ℝ)) r.μ :=
    (integrable_const (1 : ℝ)).indicator hs
  have h0 := (integrable_const (μ := r.μ) (1:ℝ)).add r.xx
  have h1 := (h0.add r.yy).const_mul (4*a)
  have h2 := r.err.const_mul (1+z)
  have h3 := r.third.const_mul (2/(3*u))
  have h4 := hi.const_mul (u^2/3)
  have h5 := (h3.add h4).const_mul (1+1/z)
  have h := integral_mono (r.xy.const_mul 4) ((h1.add h2).add h5) (by
    intro i
    apply majorant ha hz hu
    rfl)
  rw [integral_const_mul, integral_add' (h1.add h2) h5,
    integral_add' h1 h2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_add' h3 h4, integral_const_mul, integral_const_mul, integral_indicator_one hs,
    integral_add' h0 r.yy, integral_add' (integrable_const _) r.xx, integral_const,
    measureReal_univ_eq_one, one_smul] at h
  exact h

end Experiment

/-- Trial values of the two parameters in the pointwise majorant. -/
private theorem optimal {D C q : ℝ} (hD : 0 < D) (hC : 0 < C) (hq : 0 < q) :
    let z := C*q/D
    let u := C/q^2
    (1+z)*D^2 + (1+1/z) * (2/(3*u)*C^3 + u^2/3*q^6) = (D+C*q)^2 := by
  dsimp
  field_simp
  ring

/-- As in §13, the second moments are bounded, the mixed moment tends
to one, and the mean square error converges to d. We use the cubed
form of the L³ bound, permitting an upper envelope converging to C³. -/
structure Estimates (R : ℕ → Experiment) (d C : ℝ) : Prop where
  size : ∃ B, ∀ᶠ k in atTop, (R k).size ≤ B
  mixed : Tendsto (fun k => (R k).mixed) atTop (𝓝 1)
  residual : Tendsto (fun k => (R k).residual) atTop (𝓝 d)
  cube : ∃ U : ℕ → ℝ, Tendsto U atTop (𝓝 (C^3)) ∧
    ∀ᶠ k in atTop, (R k).cube ≤ U k

variable {R : ℕ → Experiment} {C d : ℝ}

theorem threshold (H : Estimates R d C) (hd : 0 < d) (hC : 0 < C)
    {q : ℝ} (hq : 0 < q) (h : √d + C*q < 2) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop, q^6 < (R k).mass a := by
  let z := C*q/√d
  let u := C/q^2
  have hz : 0 < z := by unfold z; positivity
  have hu : 0 < u := by unfold u; positivity
  have gap : (1+z)*d + (1+1/z) * (2/(3*u)*C^3 + u^2/3*q^6) < 4 := by
    have hs := optimal (Real.sqrt_pos_of_pos hd) hC hq
    dsimp only at hs
    rw [Real.sq_sqrt hd.le] at hs
    apply hs.trans_lt
    nlinarith only [h,show (0:ℝ) ≤ √d + C*q by positivity]
  obtain ⟨B,hB⟩ := H.size
  obtain ⟨U,hU,hU'⟩ := H.cube
  have ha' : Tendsto (fun a : ℝ => 4*a*B + (1+z)*d +
      (1+1/z) * (2/(3*u)*C^3 + u^2/3*q^6)) (𝓝[>] 0)
      (𝓝 (4*0*B + (1+z)*d + (1+1/z) * (2/(3*u)*C^3 + u^2/3*q^6))) := by
    have hi : Tendsto (fun a : ℝ => a) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    exact (((hi.const_mul 4).mul_const B).add_const _).add_const _
  have hp : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  obtain ⟨a,ha,ha₁⟩ := (hp.and (ha'.eventually_lt_const
    (show 4*0*B + (1+z)*d + (1+1/z) * (2/(3*u)*C^3 + u^2/3*q^6) < 4 by
      simpa using gap))).exists
  have ev : ∀ᶠ k in atTop, 4*a*B + (1+z)*(R k).residual +
      (1+1/z) * (2/(3*u)*U k + u^2/3*q^6) < 4*(R k).mixed := by
    apply (((H.residual.const_mul (1+z)).const_add (4*a*B)).add
      (((hU.const_mul (2/(3*u))).add_const (u^2/3*q^6)).const_mul (1+1/z))).eventually_lt
      (H.mixed.const_mul 4)
    simpa using ha₁
  refine ⟨a,ha,?_⟩
  filter_upwards [ev,hB,hU'] with k hk hbk huk
  apply lt_of_not_ge
  intro hm
  have hi := (R k).estimate ha.le hz hu
  exact not_le_of_gt hk (hi.trans (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hbk (by positivity)) le_rfl)
    (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left huk (by positivity))
        (mul_le_mul_of_nonneg_left hm (by positivity))) (by positivity))))

def lower (R : ℕ → Experiment) (a : ℝ) :=
  liminf (fun k => (R k).mass a) atTop

/-- Equation (13.1) for varying probability spaces and arbitrary C > 0.
The article sets C = 10 and d = 2/θ - 2c. -/
theorem intersection_limit (H : Estimates R d C) (hd : 0 < d) (hd' : d < 4)
    (hC : 0 < C) :
    ∃ L, Tendsto (lower R) (𝓝[>] 0) (𝓝 L) ∧ ((2 - √d)/C)^6 ≤ L := by
  have ha : Antitone (lower R) := by
    intro a b hab
    exact liminf_le_liminf (Eventually.of_forall fun k => (R k).mass_anti hab)
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun k => (R k).mass_nonneg b))
      (isBoundedUnder_of_eventually_le
        (Eventually.of_forall fun k => (R k).mass_le a)).isCoboundedUnder_ge
  refine ⟨_,ha.tendsto_nhdsGT 0,?_⟩
  have hb : BddAbove (lower R '' Set.Ioi 0) := by
    refine ⟨1,?_⟩
    rintro _ ⟨a,_,rfl⟩
    apply liminf_le_of_le
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun k => (R k).mass_nonneg a))
    intro b h
    obtain ⟨k,hk⟩ := h.exists
    exact hk.trans ((R k).mass_le a)
  let Q := (2-√d)/C
  have hQ : 0 < Q := div_pos (by nlinarith [sq_sqrt hd.le]) hC
  have hlim : Tendsto (fun q : ℝ => q^6) (𝓝[<] Q) (𝓝 (Q^6)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).pow 6
  apply le_of_tendsto hlim
  have hlt : ∀ᶠ q : ℝ in 𝓝[<] Q, q < Q := self_mem_nhdsWithin
  have hpos : ∀ᶠ q : ℝ in 𝓝[<] Q, 0 < q :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hQ)
  filter_upwards [hlt,hpos] with q hq hq'
  have h : √d + C*q < 2 := by linarith only [(lt_div_iff₀ hC).mp hq]
  obtain ⟨a,ha',he⟩ := threshold H hd hC hq' h
  have ht : q^6 ≤ lower R a :=
    mass_liminf (fun k => (R k).mass_nonneg a) (fun k => (R k).mass_le a)
      (he.mono fun _ hk => hk.le)
  exact ht.trans (le_csSup hb ⟨a,ha',rfl⟩)

end QuadraticTwists.General

end
end

/-! ## Pair.lean -/
section
/-! # From the projected moments to joint nonvanishing (§§14–17)
The number-theoretic task is to build witnesses for PairData. These are
moment bounds on actual functions, with no probability of intersection
among the assumptions. The lemmas apply to a conditioned law as well.
-/
noncomputable section
open Real Finset Filter Topology
namespace QuadraticTwists
open Projection

/-- P₁ and P₂ are the prime parts. D₁ and D₂ are the semiprime parts. -/
def Components (r : Row) (A B : ℝ) : Prop :=
  0 ≤ A ∧ 0 ≤ B ∧ ∃ P₁ P₂ D₁ D₂ : Fin r.n → ℝ,
    (∀ i, r.t i = 2 + P₁ i + P₂ i + D₁ i + D₂ i) ∧
    r.law.moment 4 P₁ ≤ A^4 ∧ r.law.moment 4 P₂ ≤ A^4 ∧
    r.law.moment 3 D₁ ≤ B^3 ∧ r.law.moment 3 D₂ ≤ B^3

def envelope (p A B : ℝ) :=
  2 * √p + (A+A) * p^(1/4 : ℝ) + (B+B) * p^(1/6 : ℝ)

/-- A finite version of (15.2), before taking a limit. -/
theorem components_bound {r : Row} {A B p : ℝ} (h : Components r A B)
    (s : Finset (Fin r.n)) (hs : r.law.mass s ≤ p) :
    r.law.norm s r.t ≤ envelope p A B := by
  obtain ⟨ha,hb,P,Q,D,E,ht,hP,hQ,hD,hE⟩ := h
  have hp := r.law.mass_nonneg s
  have h4 := Real.rpow_le_rpow hp hs (by norm_num : (0:ℝ) ≤ 1/4)
  have h6 := Real.rpow_le_rpow hp hs (by norm_num : (0:ℝ) ≤ 1/6)
  have v₁ := (r.law.norm_le_fourth s P ha hP).trans (mul_le_mul_of_nonneg_left h4 ha)
  have v₂ := (r.law.norm_le_fourth s Q ha hQ).trans (mul_le_mul_of_nonneg_left h4 ha)
  have v₃ := (r.law.norm_le_third s D hb hD).trans (mul_le_mul_of_nonneg_left h6 hb)
  have v₄ := (r.law.norm_le_third s E hb hE).trans (mul_le_mul_of_nonneg_left h6 hb)
  have h₂ := r.law.norm_triangle s (fun _ => 2) P
  rw [r.law.norm_const_two] at h₂
  have h₃ := r.law.norm_triangle s (fun i => 2 + P i) Q
  have h₄ := r.law.norm_triangle s (fun i => 2 + P i + Q i) D
  have h₅ := r.law.norm_triangle s (fun i => 2 + P i + Q i + D i) E
  rw [funext ht]
  unfold envelope
  linarith only [v₁,v₂,v₃,v₄,h₂,h₃,h₄,h₅,Real.sqrt_le_sqrt hs]

def Row.inner (r : Row) := r.law.avg fun i => r.t i * (r.v i + r.w i)

theorem Row.expand (r : Row) :
    r.residual = r.law.sq univ r.v + r.law.sq univ r.w + 2 * r.mixed -
                 2 * r.inner + r.law.sq univ r.t := by
  unfold residual Law.sq mixed inner Law.avg
  simp only [Finset.mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- Inputs from Proposition 12.1 and Lemma 14.1 after normalization.
All limits share one sequence (which may itself be a subsequence). -/
structure PairData (R : ℕ → Row) : Prop where
  v2 : Tendsto (fun k => (R k).law.sq univ (R k).v) atTop (𝓝 (1 + 1/θ))
  w2 : Tendsto (fun k => (R k).law.sq univ (R k).w) atTop (𝓝 (1 + 1/θ))
  mixed : Tendsto (fun k => (R k).mixed) atTop (𝓝 1)
  inner : Tendsto (fun k => (R k).inner) atTop (𝓝 (4 + 2*c))
  t2 : Tendsto (fun k => (R k).law.sq univ (R k).t) atTop (𝓝 (4 + 2*c))
  cells : ∃ A B : ℕ → ℝ, Tendsto A atTop (𝓝 1.26) ∧ Tendsto B atTop (𝓝 2.29) ∧
          ∀ᶠ k in atTop, Components (R k) (A k) (B k)

namespace PairData
variable {R : ℕ → Row} (H : PairData R)
include H

theorem overlap : OverlapData R (2/θ - 2*c) := by
  refine ⟨?_,H.mixed,?_⟩
  · let b := √(1 + 1 / θ)
    refine ⟨b + b + 1,?_⟩
    have h : Tendsto (fun k => (R k).sizeBound) atTop (𝓝 (b+b)) :=
      H.v2.sqrt.add H.w2.sqrt
    exact (h.eventually (Iio_mem_nhds
      (show b+b < b+b+1 by linarith))).mono fun _ hk => le_of_lt hk
  · simp_rw [Row.expand]
    have h := (((H.v2.add H.w2).add (H.mixed.const_mul 2)).sub
      (H.inner.const_mul 2)).add H.t2
    convert h using 2
    ring

/-- The numerical joint lower bound holds already with a fixed strictly
positive cutoff on both absolute mollified values. -/
theorem positive_threshold :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop, 1 / 10^16 < (R k).prob a := by
  let p : ℝ := 1/10^16
  obtain ⟨A,B,hA,hB,hcells⟩ := H.cells
  have hM : Tendsto (fun k => envelope p (A k) (B k)) atTop (𝓝 (small p)) := by
    have hc : Tendsto (fun _ : ℕ => 2 * √p) atTop (𝓝 (2 * √p)) := tendsto_const_nhds
    have h := (hc.add ((hA.add hA).mul_const (p^(1/4:ℝ)))).add
      ((hB.add hB).mul_const (p^(1/6:ℝ)))
    rw [show small p = 2 * √p + (1.26+1.26)*p^(1/4:ℝ) +
        (2.29+2.29)*p^(1/6:ℝ) by unfold small; ring]
    exact h
  apply H.overlap.force hM
  · have hsmall := small_lt (p := p) (by unfold p; positivity) le_rfl
    linarith only [hsmall,residual_gap]
  · exact hcells.mono fun _ h => components_bound h


/-- Analytic input to a conditional version of Theorem 1.1. Only the
zero implication of the relation V = LM/normalization is needed. -/
theorem joint_nonzero (X Y : ∀ k, Fin (R k).n → ℂ)
    (hx : ∀ k i, X k i = 0 → (R k).v i = 0)
    (hy : ∀ k i, Y k i = 0 → (R k).w i = 0) :
    1 / 10^16 ≤ liminf (fun k => (R k).law.mass
      (univ.filter fun i => X k i * Y k i ≠ 0)) atTop := by
  obtain ⟨a,ha,h⟩ := H.positive_threshold
  refine mass_liminf (fun k => (R k).law.mass_nonneg _)
    (fun k => (R k).law.mass_le_one _) ?_
  filter_upwards [h] with k hk
  apply hk.le.trans
  apply (R k).law.mass_mono
  intro i hi
  obtain ⟨hv,hw⟩ := le_min_iff.mp (mem_filter.mp hi).2
  refine mem_filter.mpr ⟨mem_univ _,fun he => ?_⟩
  rcases mul_eq_zero.mp he with h₁|h₂
  · rw [hx k i h₁,abs_zero] at hv
    exact not_le_of_gt ha hv
  · rw [hy k i h₂,abs_zero] at hw
    exact not_le_of_gt ha hw

/-- Passage out of a conditioning event. The law of R is the conditional
law under μ on D. The approximating event D can depend on k. The good
set inside D lies in the target event, apart from a vanishing error.
For applications to rectangles, z is the limiting mass of an inner box. -/
theorem uncondition
    (μ : ∀ k, Law (R k).n)
    (D E : ∀ k, Finset (Fin (R k).n)) {z : ℝ}
    (hz : Tendsto (fun k => (μ k).mass (D k)) atTop (𝓝 z))
    (hc : ∀ᶠ k in atTop, ∀ S,
      (μ k).mass (D k ∩ S) = (μ k).mass (D k) * (R k).law.mass S)
    (compare : ∀ a : ℝ, 0 < a →
      Tendsto (fun k => (μ k).mass ((D k ∩ (R k).good a) \ E k)) atTop (𝓝 0)) :
    z * (1/10^16) ≤ liminf (fun k => (μ k).mass (E k)) atTop := by
  obtain ⟨a,ha,hp⟩ := H.positive_threshold
  rw [le_liminf_iff (isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun k => (μ k).mass_le_one (E k))).isCoboundedUnder_ge
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun k =>
        (μ k).mass_nonneg (E k)))]
  intro p hlt
  have ev := ((hz.mul_const (1/10^16)).sub (compare a ha)).eventually_const_lt
    (show p < z * (1/10^16) - 0 by simpa using hlt)
  filter_upwards [ev,hp,hc] with k hk hkp hkc
  let S := D k ∩ (R k).good a
  have hsum : (μ k).mass (S \ E k) + (μ k).mass (S ∩ E k) = (μ k).mass S := by
    have hdis : Disjoint (S \ E k) (S ∩ E k) :=
      disjoint_left.mpr fun i hi hj => (mem_sdiff.mp hi).2 (mem_inter.mp hj).2
    have hu : (S \ E k) ∪ (S ∩ E k) = S := by
      ext i
      simp only [mem_union, mem_sdiff, mem_inter]
      tauto
    unfold Law.mass
    rw [← Finset.sum_union hdis, hu]
  have hsub : (μ k).mass (S ∩ E k) ≤ (μ k).mass (E k) :=
    (μ k).mass_mono (inter_subset_right)
  have hp' : (μ k).mass (D k) * (1/10^16) ≤ (μ k).mass S := by
    unfold S
    rw [hkc]
    exact mul_le_mul_of_nonneg_left hkp.le ((μ k).mass_nonneg _)
  change p < (μ k).mass (D k) * (1/10^16) - (μ k).mass (S \ E k) at hk
  linarith only [hsum,hsub,hp',hk]

end PairData
end QuadraticTwists

end
end

/-! ## Lists.lean -/
section
/-!
# Growing lists in §20.4

This reduction of Theorem 20.1 uses a tangent inequality instead of
introducing the exceptional set at a fixed tolerance. The bound is
valid at each finite sample size and does not assume positive signs
for individual mollified values.
-/
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace QuadraticTwists.Lists

variable {t : ℕ}

def center (v : Fin t → ℝ) : ℝ := (∑ i, v i) / t
def spread (v : Fin t → ℝ) : ℝ := (∑ i, (v i - 1)^2) / t
def failed (v : Fin t → ℝ) (s : Finset (Fin t)) : ℝ :=
  (∑ i, if i ∈ s then 0 else |v i|) / t

/-- Finite form of the lower bound on the dispersion when few twists
succeed. No division by the actual number of successes occurs. -/
theorem pointwise (ht : 0 < t) (v : Fin t → ℝ) (s : Finset (Fin t))
    {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    (if (s.card : ℝ) ≤ a * t then 1-a else 0) ≤
      a * spread v + 2 * (1-a) * |center v - 1| + 2 * failed v s := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hb : 0 < 1 - a := by linarith
  split
  next hs =>
    have h : ∑ i, (2*a*(1-a) * v i + a^2) ≤
        ∑ i, (a^2 * (v i - 1)^2 + 2*a * (if i ∈ s then 0 else |v i|) +
          (if i ∈ s then (1:ℝ) else 0)) := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ s
      · rw [if_pos hi, if_pos hi]
        nlinarith only [sq_nonneg (a * v i - 1)]
      · rw [if_neg hi, if_neg hi]
        nlinarith only [sq_nonneg (a * v i), mul_le_mul_of_nonneg_left
          (le_abs_self (v i)) ha.le]
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one] at h
    have hmain : 2*a*(1-a) * center v + a^2 ≤
        a^2 * spread v + 2*a * failed v s + a := by
      unfold center spread failed
      field_simp
      apply div_le_div_of_nonneg_right _ ht'.le
      linarith only [h, hs]
    apply le_of_mul_le_mul_left _ ha
    nlinarith only [hmain, mul_le_mul_of_nonneg_left (neg_le_abs (center v - 1))
      (mul_pos ha hb).le]
  next =>
    have hd : 0 ≤ spread v := div_nonneg (sum_nonneg fun i _ => sq_nonneg _) ht'.le
    have hf : 0 ≤ failed v s := by
      unfold failed
      exact div_nonneg (sum_nonneg fun i _ => by split <;> simp) ht'.le
    positivity

/-- A row consists of a law for the forms and a success set for each form.
The success sets do not change with the mollifier length. -/
structure Row where
  n : ℕ
  t : ℕ
  pos : 0 < t
  μ : Law n
  success : Fin n → Finset (Fin t)

namespace Row

variable (r : Row)

abbrev Values := Fin r.n → Fin r.t → ℝ
def few (a : ℝ) := univ.filter fun x => ((r.success x).card : ℝ) ≤ a * r.t
def prob (a : ℝ) := r.μ.mass (r.few a)
def concentration (v : r.Values) := r.μ.sq univ fun x => center (v x) - 1
def energy (v : r.Values) := r.μ.avg fun x => spread (v x)
def error (v : r.Values) := r.μ.avg fun x => failed (v x) (r.success x)

theorem finite_bound (v : r.Values) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    (1-a) * r.prob a ≤ a * r.energy v +
      2 * (1-a) * √(r.concentration v) + 2 * r.error v := by
  have h : (1-a) * r.prob a ≤ a * r.energy v +
      2 * (1-a) * (∑ x, r.μ.w x * |center (v x) - 1|) + 2 * r.error v := by
    unfold prob few Law.mass energy error Law.avg
    rw [sum_filter, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have h := mul_le_mul_of_nonneg_left (pointwise r.pos (v x) (r.success x) ha ha')
      (r.μ.nonneg x)
    split at h <;> rename_i hx
    · rw [if_pos hx]; linarith only [h]
    · rw [if_neg hx]; linarith only [h]
  have h1 := r.μ.abs_avg_le (fun x => center (v x) - 1)
  exact h.trans (add_le_add_right (add_le_add_left
    (mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * (1-a))) _) _)

end Row


/-- The analytic conclusions used in §20.4. The energy is the average
square about one. The mollified values may vary with the length θ. -/
def Inputs (r : ℕ → Row) (δ : ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < (1 - 2*δ)/4 →
    ∃ (v : ∀ k, (r k).Values) (q : ℕ → ℝ),
      Tendsto (fun k => (r k).concentration (v k)) atTop (𝓝 0) ∧
      Tendsto (fun k => (r k).error (v k)) atTop (𝓝 0) ∧
      Tendsto q atTop (𝓝 ((1+δ)/θ)) ∧ ∀ᶠ k in atTop, (r k).energy (v k) ≤ q k

def bound (δ a : ℝ) := 4*(1+δ)/(1-2*δ) * (a / (1-a))

/-- Theorem 20.1 in eventual upper-bound form, uniform along every
sequence satisfying the three moment estimates. -/
theorem few_eventually {r : ℕ → Row} {δ a : ℝ}
    (hd : δ < 1/2) (h : Inputs r δ) (ha : 0 < a) (ha' : a < 1) :
    ∀ p : ℝ, min 1 (bound δ a) < p → ∀ᶠ k in atTop, (r k).prob a < p := by
  intro p hp
  rcases min_lt_iff.mp hp with hp1 | hp1
  · exact Eventually.of_forall fun k => lt_of_le_of_lt ((r k).μ.mass_le_one _) hp1
  let A := (1 - 2*δ)/4
  have hA : 0 < A := by dsimp [A]; linarith
  have ha1 : 0 < 1-a := by linarith
  have limit : Tendsto (fun θ : ℝ => a * ((1+δ)/θ)) (𝓝[<] A) (𝓝 ((1-a) * bound δ a)) := by
    have eq : (1-a) * bound δ a = a * ((1+δ)/A) := by
      dsimp [bound, A]
      have hh : 0 < 1-2*δ := by linarith
      field_simp; ring
    rw [eq]
    have hi : Tendsto (fun θ : ℝ => θ) (𝓝[<] A) (𝓝 A) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    exact tendsto_const_nhds.mul (tendsto_const_nhds.div hi hA.ne')
  have hu := limit.eventually_lt_const (mul_lt_mul_of_pos_left hp1 ha1)
  obtain ⟨θ, hθ, hθ'⟩ := (hu.and (eventually_mem_set.mpr (Ioo_mem_nhdsLT hA))).exists
  obtain ⟨v, q, hv, he, hq, hle⟩ := h θ hθ'.1 hθ'.2
  have hl : Tendsto (fun k => a * q k + 2*(1-a)*√((r k).concentration (v k)) +
      2*(r k).error (v k)) atTop (𝓝 (a * ((1+δ)/θ))) := by
    have h1 : Tendsto (fun k => a*q k) atTop (𝓝 (a*((1+δ)/θ))) := tendsto_const_nhds.mul hq
    have h2 := hv.sqrt.const_mul (2*(1-a))
    have h3 := he.const_mul 2
    simpa only [Real.sqrt_zero, mul_zero, add_zero] using (h1.add h2).add h3
  filter_upwards [hl.eventually_lt_const hθ, hle] with k hk hle'
  apply lt_of_mul_lt_mul_left _ ha1.le
  linarith only [hk, (r k).finite_bound (v k) ha ha', mul_le_mul_of_nonneg_left hle' ha.le]


/-- The limsup as written in Theorem 20.1. -/
theorem few_limsup {r : ℕ → Row} {δ a : ℝ}
    (hd : δ < 1/2) (h : Inputs r δ) (ha : 0 < a) (ha' : a < 1) :
    limsup (fun k => (r k).prob a) atTop ≤ min 1 (bound δ a) := by
  have h₀ : ∀ k, 0 ≤ (r k).prob a := fun k => (r k).μ.mass_nonneg _
  have h₁ : ∀ k, (r k).prob a ≤ 1 := fun k => (r k).μ.mass_le_one _
  exact (limsup_le_iff (isCoboundedUnder_le_of_eventually_le _ (Eventually.of_forall h₀))
    (isBoundedUnder_of_eventually_le (Eventually.of_forall h₁))).mpr (few_eventually hd h ha ha')

/-- The probability of at least s successes. -/
def Row.enough (r : Row) (s : ℕ) : ℝ :=
  r.μ.mass (univ.filter fun x => s ≤ (r.success x).card)

/-- The final assertion of Theorem 20.1. The assumption on `s` means
`s = o(t)`. The argument lets α tend to zero after the weight limit. -/
theorem density_one {r : ℕ → Row} {δ : ℝ} (hd : δ < 1/2) (h : Inputs r δ)
    {s : ℕ → ℕ} (hs : Tendsto (fun k => (s k : ℝ) / (r k).t) atTop (𝓝 0)) :
    Tendsto (fun k => (r k).enough (s k)) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨?_, fun p hp => Eventually.of_forall fun k =>
    lt_of_le_of_lt ((r k).μ.mass_le_one _) hp⟩
  intro p hp
  have hb : Tendsto (bound δ) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun a : ℝ => 1-a) (𝓝[>] 0) (𝓝 (1-0)) :=
      tendsto_const_nhds.sub hi
    simpa only [bound, zero_div, mul_zero] using
      (hi.div h1 (by norm_num)).const_mul (4*(1+δ)/(1-2*δ))
  obtain ⟨a, hsmall, ha⟩ := ((hb.eventually_lt_const (sub_pos.mpr hp)).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)))).exists
  have hlim := few_eventually hd h ha.1 ha.2 (1-p) (lt_of_le_of_lt (min_le_right _ _) hsmall)
  filter_upwards [hlim, hs.eventually_lt_const ha.1] with k hk hsk
  let u := r k
  have hst : (s k : ℝ) < a * u.t :=
    (div_lt_iff₀ (by exact_mod_cast u.pos : (0:ℝ)<u.t)).mp hsk
  let small := univ.filter fun x => ¬ s k ≤ (u.success x).card
  have hsub : small ⊆ u.few a := by
    intro x hx
    have hcard : (u.success x).card < s k := lt_of_not_ge (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    exact le_trans (by exact_mod_cast hcard.le : ((u.success x).card : ℝ) ≤ s k) hst.le
  have hle : u.μ.mass small < 1-p := lt_of_le_of_lt (u.μ.mass_mono hsub) hk
  have he : u.enough (s k) + u.μ.mass small = 1 := by
    unfold Row.enough Law.mass small
    rw [sum_filter_add_sum_filter_not]
    exact u.μ.total
  change p < u.enough (s k)
  linarith only [he, hle]


/-- Corollary 20.2. The uniform moment hypothesis may be given for any
fixed polynomial range. It's enough to use δ = 1/4. -/
theorem polylog_density_one {r : ℕ → Row} {A : ℝ} {K : ℕ → ℝ}
    (q : ∀ k, Fin (r k).t → ℝ) (hK : Tendsto K atTop atTop)
    (hq : ∀ᶠ k in atTop, ∀ i, q k i ≤ (Real.log (K k))^A)
    (hm : (∀ᶠ k in atTop, ∀ i, q k i ≤ (K k)^(1/4 : ℝ)) → Inputs r (1/4))
    {s : ℕ → ℕ} (hs : Tendsto (fun k => (s k : ℝ) / (r k).t) atTop (𝓝 0)) :
    Tendsto (fun k => (r k).enough (s k)) atTop (𝓝 1) := by
  apply density_one (δ := 1/4) (by norm_num) _ hs
  apply hm
  have ho := isLittleO_log_rpow_rpow_atTop A (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [hK.eventually (ho.bound (by norm_num : (0:ℝ) < 1)),
    hK.eventually (eventually_ge_atTop 0), hq] with k hk hk0 hkq
  intro i
  simp only [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hk0 (1/4))] at hk
  exact (hkq i).trans ((le_abs_self _).trans hk)


namespace Row
variable (r : Row)

/-- Pair contribution to the mean square of the average. -/
def pair (v : r.Values) (i j : Fin r.t) : ℝ :=
  r.μ.avg fun x => (v x i - 1) * (v x j - 1)

/-- Relate the centered pair contribution to the inserted mixed moment. -/
theorem pair_eq (v : r.Values) (i j : Fin r.t) :
    r.pair v i j = r.μ.avg (fun x => v x i * v x j) -
      r.μ.avg (fun x => v x i) - r.μ.avg (fun x => v x j) + 1 := by
  unfold pair Law.avg
  conv_rhs => rhs; rw [← r.μ.total]
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

theorem concentration_eq (v : r.Values) :
    r.concentration v = (∑ i, ∑ j, r.pair v i j) / (r.t : ℝ)^2 := by
  have ht : (r.t : ℝ) ≠ 0 := by exact_mod_cast r.pos.ne'
  have h (x : Fin r.n) : (center (v x) - 1)^2 =
      (∑ i, ∑ j, (v x i - 1) * (v x j - 1)) / (r.t : ℝ)^2 := by
    have he : center (v x) - 1 = (∑ i, (v x i - 1)) / r.t := by
      unfold center
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        sub_div, div_self ht]
    rw [he, div_pow, sq (∑ i, (v x i - 1)), sum_mul]
    simp only [mul_sum]
  unfold concentration Law.sq pair Law.avg
  simp only [h, ← mul_div_assoc, mul_sum]
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm (s := univ (α := Fin r.n))]
  congr 1
  exact sum_congr rfl fun i _ => sum_comm

/-- The diagonal can be included among the exceptional pairs. -/
theorem concentration_le (v : r.Values) (bad : Fin r.t → Finset (Fin r.t))
    {ε C : ℝ} (he : 0 ≤ ε) (hbad : ∀ i j, j ∈ bad i → r.pair v i j ≤ C)
    (hgood : ∀ i j, j ∉ bad i → r.pair v i j ≤ ε) :
    r.concentration v ≤ ε + C * ((∑ i, ((bad i).card : ℝ)) / (r.t : ℝ)^2) := by
  rw [r.concentration_eq]
  have ht : 0 < (r.t : ℝ) := by exact_mod_cast r.pos
  have hsum : ∑ i, ∑ j, r.pair v i j ≤
      ∑ i, ∑ j, (ε + if j ∈ bad i then C else 0) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    split
    next h => linarith only [he, hbad i j h]
    next h => simpa using hgood i j h
  refine (div_le_div_of_nonneg_right hsum (by positivity : 0 ≤ (r.t : ℝ)^2)).trans_eq ?_
  simp only [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul]
  field_simp
  ring

end Row


/-- The concentration input follows from uniformly small centered
moments outside a negligible proportion of (ordered) exceptional pairs. -/
theorem concentration_of_pairs {r : ℕ → Row}
    (v : ∀ k, (r k).Values)
    (bad : ∀ k, Fin (r k).t → Finset (Fin (r k).t))
    {ε : ℕ → ℝ} {C : ℝ} (he : Tendsto ε atTop (𝓝 0))
    (hbad : Tendsto (fun k => (∑ i, ((bad k i).card : ℝ)) / ((r k).t : ℝ)^2)
      atTop (𝓝 0))
    (hu : ∀ᶠ k in atTop, ∀ i j, j ∈ bad k i → (r k).pair (v k) i j ≤ C)
    (hg : ∀ᶠ k in atTop, ∀ i j, j ∉ bad k i → (r k).pair (v k) i j ≤ ε k) :
    Tendsto (fun k => (r k).concentration (v k)) atTop (𝓝 0) := by
  have hl := he.abs.add (hbad.const_mul C)
  rw [abs_zero, mul_zero, add_zero] at hl
  refine squeeze_zero' (Eventually.of_forall fun k =>
    (r k).μ.sq_nonneg' univ (fun x => center (v k x) - 1)) ?_ hl
  filter_upwards [hu, hg] with k h₁ h₂
  exact (r k).concentration_le (v k) (bad k) (abs_nonneg (ε k)) h₁
    (fun i j hj => (h₂ i j hj).trans (le_abs_self _))


/-- Sufficient uniform row estimates at length θ. The exceptional set
includes the diagonal and may depend on k. Only averaged failure costs
are needed by the proof. -/
def PairInputs (r : ℕ → Row) (δ : ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < (1-2*δ)/4 →
    ∃ (v : ∀ k, (r k).Values)
      (bad : ∀ k, Fin (r k).t → Finset (Fin (r k).t)) (ε : ℕ → ℝ),
      Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun k => (∑ i, ((bad k i).card : ℝ)) / ((r k).t : ℝ)^2)
        atTop (𝓝 0) ∧
      (∀ᶠ k in atTop, ∀ i, 1 - ε k ≤ (r k).μ.avg (fun x => v k x i)) ∧
      (∀ᶠ k in atTop, ∀ i,
        (r k).μ.avg (fun x => (v k x i)^2) ≤ 1 + (1+δ)/θ + ε k) ∧
      (∀ᶠ k in atTop, ∀ i j, j ∉ bad k i →
        (r k).μ.avg (fun x => v k x i * v k x j) ≤ 1 + ε k) ∧
      Tendsto (fun k => (r k).error (v k)) atTop (𝓝 0)

theorem inputs_of_pairs {r : ℕ → Row} {δ : ℝ} (h : PairInputs r δ) : Inputs r δ := by
  intro θ hθ hθ'
  obtain ⟨v, bad, ε, he, hbad, h₁, h₂, hm, herr⟩ := h θ hθ hθ'
  have hd : ∀ᶠ k in atTop, ∀ i, (r k).pair (v k) i i ≤ (1+δ)/θ + 3 * ε k := by
    filter_upwards [h₁,h₂] with k hk hk'
    intro i
    rw [Row.pair_eq]
    have hs := hk' i
    simp only [sq] at hs
    linarith only [hs, hk i]
  have hgood : ∀ᶠ k in atTop, ∀ i j, j ∉ bad k i → (r k).pair (v k) i j ≤ 3 * ε k := by
    filter_upwards [h₁,hm] with k hk hk'
    intro i j hj
    rw [Row.pair_eq]
    linarith only [hk i, hk j, hk' i j hj]
  have h3 : Tendsto (fun k => 3 * ε k) atTop (𝓝 0) := by
    simpa only [mul_zero] using he.const_mul 3
  have hu : ∀ᶠ k in atTop, ∀ i j, j ∈ bad k i →
      (r k).pair (v k) i j ≤ (1+δ)/θ + 1 := by
    filter_upwards [hd, h3.eventually_lt_const zero_lt_one] with k hk hi
    intro i j _
    have hcross : 2 * (r k).pair (v k) i j ≤
        (r k).pair (v k) i i + (r k).pair (v k) j j := by
      unfold Row.pair Law.avg
      rw [mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun x _ => by
        dsimp only
        nlinarith only [mul_nonneg ((r k).μ.nonneg x) (sq_nonneg (v k x i - v k x j))]
    linarith only [hcross, hk i, hk j, hi]
  refine ⟨v, fun k => (1+δ)/θ + 3*ε k,
    concentration_of_pairs v bad h3 hbad hu hgood, herr, ?_, ?_⟩
  · simpa only [add_zero] using h3.const_add ((1+δ)/θ)
  filter_upwards [hd] with k hk
  let u := r k
  have ht : 0 < (u.t : ℝ) := by exact_mod_cast u.pos
  have heq : u.energy (v k) = (∑ i, u.pair (v k) i i) / u.t := by
    unfold Row.energy Row.pair Law.avg spread
    simp only [sq, ← mul_div_assoc, mul_sum]
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [sum_comm]
  rw [heq, div_le_iff₀ ht]
  have aux := sum_le_sum (s := univ) (fun i _ => hk i)
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_comm ((r k).t : ℝ)] using aux

/-- Joint form of the conclusions of Theorem 20.1, starting from the
uniform single and mixed moment estimates in `PairInputs`. -/
theorem growing_lists {r : ℕ → Row} {δ : ℝ} (hd : δ < 1/2)
    (h : PairInputs r δ) :
    (∀ a : ℝ, 0 < a → a < 1 →
      limsup (fun k => (r k).prob a) atTop ≤
        min 1 (4*(1+δ)/(1-2*δ) * (a/(1-a)))) ∧
    (∀ s : ℕ → ℕ, Tendsto (fun k => (s k : ℝ) / (r k).t) atTop (𝓝 0) →
      Tendsto (fun k => (r k).enough (s k)) atTop (𝓝 1)) := by
  have hi := inputs_of_pairs h
  exact ⟨fun _ ha ha' => few_limsup hd hi ha ha', fun _ hs => density_one hd hi hs⟩

end QuadraticTwists.Lists

end
end

/-! ## LargeValues.lean -/
section
/-! # The finite counting arguments of Theorems 20.4 and 20.5

The proofs are homogeneous, so the thresholds, conductors and maximum
Petersson weight need not be fixed. Using powers throughout handles
zero measures and vanishing cubic moments without cancellation.
-/
noncomputable section
open Finset
namespace QuadraticTwists.Law
variable {n : ℕ} (μ : Law n) (s : Finset (Fin n))

def part (f : Fin n → ℝ) : ℝ := ∑ i ∈ s, μ.w i * f i

theorem part_nn {f : Fin n → ℝ} (h : ∀ i, 0 ≤ f i) :
    0 ≤ μ.part s f :=
  sum_nonneg fun i _ => mul_nonneg (μ.nonneg i) (h i)

theorem part_mono {f : Fin n → ℝ} (h : ∀ i, 0 ≤ f i) :
    μ.part s f ≤ μ.avg f :=
  sum_le_sum_of_subset_of_nonneg (subset_univ s)
    fun i _ _ => mul_nonneg (μ.nonneg i) (h i)

theorem cs {r f g : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (e : ∀ i, r i ^ 2 = f i * g i) :
    μ.part s r ^ 2 ≤ μ.part s f * μ.part s g := by
  apply sum_sq_le_sum_mul_sum_of_sq_eq_mul
  · exact fun i _ => mul_nonneg (μ.nonneg i) (hf i)
  · exact fun i _ => mul_nonneg (μ.nonneg i) (hg i)
  · intro i _
    rw [mul_pow, e i]
    ring

/-- Division-free elimination of two coupled Cauchy inequalities. -/
private theorem couple {u v a b : ℝ}
    (hb : 0 ≤ b) (hu : 0 ≤ u) (h : u^2 ≤ a*v) (k : v^2 ≤ b*u) :
    u^3 ≤ a^2*b := by
  rcases hu.eq_or_lt with hz|hp
  · subst u
    simpa using (mul_nonneg (sq_nonneg a) hb)
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = (u^2)^2 := by ring
    _ ≤ (a*v)^2 := pow_le_pow_left₀ (sq_nonneg _) h 2
    _ = a^2 * v^2 := mul_pow _ _ _
    _ ≤ a^2 * (b*u) := mul_le_mul_of_nonneg_left k (sq_nonneg _)
    _ = _ := by ring

private theorem split_cubic {x y : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    μ.part s (fun i => x i ^ 2 * y i) ^ 3 ≤
    μ.part s (fun i => x i ^ 3) ^ 2 * μ.part s (fun i => y i ^ 3) := by
  have hu := μ.part_nn s (f := fun i => x i^2 * y i)
    (fun i => mul_nonneg (sq_nonneg _) (hy i))
  have hv : ∀ i, 0 ≤ y i^2 * x i := fun i => mul_nonneg (sq_nonneg _) (hx i)
  have hx' : ∀ i, 0 ≤ x i ^ 3 := fun i => pow_nonneg (hx i) _
  have hy' : ∀ i, 0 ≤ y i ^ 3 := fun i => pow_nonneg (hy i) _
  apply couple (v := μ.part s (fun i => y i ^ 2 * x i)) (μ.part_nn s hy') hu
  · exact μ.cs s hx' hv fun i => by ring
  · exact μ.cs s hy' (fun i => mul_nonneg (sq_nonneg _) (hy i)) fun i => by ring


theorem holder3 {x y z : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hz : ∀ i, 0 ≤ z i) :
    μ.part s (fun i => x i * y i * z i) ^ 3 ≤
    μ.part s (fun i => x i ^ 3) * μ.part s (fun i => y i ^ 3) *
      μ.part s (fun i => z i ^ 3) := by
  let a := μ.part s (fun i => x i^3)
  let b := μ.part s (fun i => y i^3)
  let c := μ.part s (fun i => z i^3)
  have ha : 0 ≤ a := μ.part_nn s fun i => pow_nonneg (hx i) 3
  have hb : 0 ≤ b := μ.part_nn s fun i => pow_nonneg (hy i) 3
  have hc : 0 ≤ c := μ.part_nn s fun i => pow_nonneg (hz i) 3
  let u := μ.part s (fun i => x i^2 * z i)
  let v := μ.part s (fun i => y i^2 * z i)
  let w := μ.part s (fun i => x i * y i * z i)
  have hw : 0 ≤ w := μ.part_nn s fun i => mul_nonneg (mul_nonneg (hx i) (hy i)) (hz i)
  have hv : 0 ≤ v := μ.part_nn s fun i => mul_nonneg (sq_nonneg _) (hz i)
  have h : w^2 ≤ u*v := by
    exact μ.cs s (fun i => mul_nonneg (sq_nonneg _) (hz i))
      (fun i => mul_nonneg (sq_nonneg _) (hz i)) fun i => by ring
  change w^3 ≤ a*b*c
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  calc
    _ = (w^2)^3 := by ring
    _ ≤ (u*v)^3 := pow_le_pow_left₀ (sq_nonneg _) h 3
    _ = u^3*v^3 := mul_pow _ _ _
    _ ≤ (a^2*c)*(b^2*c) :=
      mul_le_mul (μ.split_cubic s hx hz) (μ.split_cubic s hy hz)
        (pow_nonneg hv _) (by positivity)
    _ = _ := by ring

theorem sixth_eighth (r : Fin n → ℝ) :
    μ.part s (fun i => (r i^2)^3) ^ 4 ≤ μ.mass s * μ.avg (fun i => r i^8)^3 := by
  let H := μ.avg (fun i => r i^8)
  have h8 : ∀ i, 0 ≤ r i ^ 8 := fun i => by positivity
  have h4 : ∀ i, 0 ≤ r i ^ 4 := fun i => by positivity
  let u := μ.part s (fun i => r i ^ 4)
  have hu := μ.part_nn s h4
  have hh := (μ.cs s (r := fun i => (r i^2)^3) h4 h8 (fun i => by ring)).trans
    (mul_le_mul_of_nonneg_left (μ.part_mono s h8) hu)
  have hu' : u^2 ≤ μ.mass s * H := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (μ.part_mono s h8) (μ.mass_nonneg s))
    apply sum_sq_le_sum_mul_sum_of_sq_eq_mul
    · exact fun i _ => μ.nonneg i
    · exact fun i _ => mul_nonneg (μ.nonneg i) (h8 i)
    · intro i _
      ring
  calc
    _ = (μ.part s (fun i => (r i^2)^3)^2)^2 := by ring
    _ ≤ (u*H)^2 := pow_le_pow_left₀ (sq_nonneg _) hh 2
    _ = u^2 * H^2 := mul_pow _ _ _
    _ ≤ (μ.mass s * H) * H^2 := mul_le_mul_of_nonneg_right hu' (sq_nonneg _)
    _ = μ.mass s * H^3 := by ring

theorem mass_card {ω : ℝ} (hw : ∀ i, μ.w i ≤ ω) : μ.mass s ≤ s.card * ω := by
  calc
    _ ≤ ∑ _i ∈ s, ω := sum_le_sum fun i _ => hw i
    _ = _ := by simp

def hits (x y : Fin n → ℝ) (u v : ℝ) :=
  univ.filter fun i => u ≤ x i ∧ v ≤ y i


/-- Outside the target event one of the two thresholds fails. -/
theorem detected {x y : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (z : Fin n → ℝ) (hz : ∀ i, 0 ≤ z i)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    μ.avg (fun i => x i * y i * z i) -
      u * μ.avg (fun i => y i * z i) - v * μ.avg (fun i => x i * z i)
        ≤ μ.part (hits x y u v) (fun i => x i * y i * z i) := by
  unfold avg part hits
  rw [sum_filter, Finset.mul_sum, Finset.mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  dsimp only
  have a := mul_nonneg hu (mul_nonneg (μ.nonneg i) (mul_nonneg (hy i) (hz i)))
  have b := mul_nonneg hv (mul_nonneg (μ.nonneg i) (mul_nonneg (hx i) (hz i)))
  split_ifs with h
  · linarith only [a,b]
  · by_cases he : u ≤ x i
    · have f := le_of_not_ge (show ¬v ≤ y i from fun k => h ⟨he,k⟩)
      have g := mul_le_mul_of_nonneg_left f
        (mul_nonneg (μ.nonneg i) (mul_nonneg (hx i) (hz i)))
      linarith only [g,a]
    · have g := mul_le_mul_of_nonneg_left (le_of_not_ge he)
        (mul_nonneg (μ.nonneg i) (mul_nonneg (hy i) (hz i)))
      linarith only [g,b]

private theorem cubic_step {x y z : Fin n → ℝ} {u v b : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 ≤ b)
    (h : b ≤ μ.avg (fun i => x i * y i * z i) -
      u * μ.avg (fun i => y i * z i) - v * μ.avg (fun i => x i * z i)) :
    b^3 ≤ μ.avg (fun i => x i ^ 3) * μ.avg (fun i => y i ^ 3) *
      μ.part (hits x y u v) (fun i => z i ^ 3) := by
  let E := hits x y u v
  have hx3 : ∀ i, 0 ≤ x i^3 := fun i => pow_nonneg (hx i) _
  have hy3 : ∀ i, 0 ≤ y i^3 := fun i => pow_nonneg (hy i) _
  have hz3 : ∀ i, 0 ≤ z i^3 := fun i => pow_nonneg (hz i) _
  have hdet := h.trans (μ.detected hx hy z hz hu hv)
  apply le_trans ((pow_le_pow_left₀ hb hdet 3).trans (μ.holder3 E hx hy hz))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (μ.part_mono E hx3) (μ.part_mono E hy3) (μ.part_nn E hy3)
      ((μ.part_nn E hx3).trans (μ.part_mono E hx3))) (μ.part_nn E hz3)

/-- §20.6, first count. For a positive mixed surplus b this gives a
cardinality bound after division by the two cubic moments and ω. -/
theorem count_large {x y : Fin n → ℝ} {u v b ω : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 ≤ b) (hw : ∀ i, μ.w i ≤ ω)
    (h : b ≤ μ.avg (fun i => x i * y i) - u * μ.avg y - v * μ.avg x) :
    b^3 ≤ μ.avg (fun i => x i^3) * μ.avg (fun i => y i^3) *
      ((hits x y u v).card * ω) := by
  have h' := μ.cubic_step hx hy (z := fun _ => 1) (fun _ => zero_le_one)
    hu hv hb (by simpa using h)
  have hm : μ.part (hits x y u v) (fun _ => (1:ℝ)^3) = μ.mass (hits x y u v) := by
    simp [part, mass]
  rw [hm] at h'
  exact h'.trans (mul_le_mul_of_nonneg_left (μ.mass_card _ hw)
    (mul_nonneg (μ.part_nn univ fun i => pow_nonneg (hx i) 3)
      (μ.part_nn univ fun i => pow_nonneg (hy i) 3)))

/-- §20.6, resonance. The exponents correspond to Hölder (3,3,4,12).
No denominator is cancelled, so this is valid even at a zero moment. -/
theorem count_resonance {x y : Fin n → ℝ} (r : Fin n → ℝ) {u v b ω : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 ≤ b) (hw : ∀ i, μ.w i ≤ ω)
    (h : b ≤ μ.avg (fun i => x i * y i * (r i)^2) -
      u * μ.avg (fun i => y i * (r i)^2) - v * μ.avg (fun i => x i * (r i)^2)) :
    b^12 ≤ (μ.avg (fun i => x i^3) * μ.avg (fun i => y i^3))^4 *
      ((hits x y u v).card * ω * μ.avg (fun i => r i^8)^3) := by
  let E := hits x y u v
  have h' := μ.cubic_step hx hy (z := fun i => r i^2) (fun i => sq_nonneg _) hu hv hb h
  have hh := pow_le_pow_left₀ (pow_nonneg hb _) h' 4
  rw [← pow_mul, mul_pow] at hh
  apply hh.trans
  have h8 : 0 ≤ μ.avg (fun i => r i^8) := μ.part_nn univ (fun i => by positivity)
  exact mul_le_mul_of_nonneg_left
    ((μ.sixth_eighth E r).trans (mul_le_mul_of_nonneg_right (μ.mass_card _ hw)
       (pow_nonneg h8 _))) (by positivity)

end QuadraticTwists.Law

namespace QuadraticTwists.Law
variable {n : ℕ} (μ : Law n)

/-- Quantitative threshold test. The parameter η controls relative error in
the mixed moment and absolute error in each first moment. -/
theorem surplus {x y : Fin n → ℝ} {L u v κ η : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hη : 0 ≤ η) (hκ : 3*η ≤ κ)
    (hL : 0 ≤ L) (uv : u + v ≤ (2-κ)*L)
    (hx : μ.avg x ≤ 2+η) (hy : μ.avg y ≤ 2+η)
    (hxy : (4-η)*L ≤ μ.avg (fun i => x i*y i)) :
    κ*L ≤ μ.avg (fun i => x i*y i) - u*μ.avg y - v*μ.avg x := by
  have h₁ := mul_le_mul_of_nonneg_left hy hu
  have h₂ := mul_le_mul_of_nonneg_left hx hv
  have h₃ := mul_le_mul_of_nonneg_right uv (show 0 ≤ 2+η by positivity)
  have h₄ := mul_le_mul_of_nonneg_right hκ hL
  have h₅ := mul_nonneg (show 0 ≤ κ by linarith) (mul_nonneg hη hL)
  linarith only [h₁,h₂,h₃,h₄,h₅,hxy]

open Real
/-- Theorem 20.4, finite reduction. All losses are charged to U = K^(ε/6).
The weight and moment bounds must be proved on the arithmetic family. -/
theorem product_count {K ε q₁ q₂ u v : ℝ} (hK : 0 < K)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hu : 0 ≤ u) (hv : 0 ≤ v)
    {x y : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hw : ∀ i, μ.w i ≤ K^(ε/6) / K)
    (h₁ : μ.avg (fun i => x i^3) ≤ q₁ * K^(ε/6))
    (h₂ : μ.avg (fun i => y i^3) ≤ q₂ * K^(ε/6))
    (hxy : 1 / K^(ε/6) ≤ μ.avg (fun i => x i*y i) - u*μ.avg y - v*μ.avg x) :
    K^(1-ε) / (q₁*q₂) ≤ ((hits x y u v).card : ℝ) := by
  let U := K^(ε/6)
  have hU : 0 < U := Real.rpow_pos_of_pos hK _
  let C : ℝ := (hits x y u v).card
  have hc : 0 ≤ C := Nat.cast_nonneg _
  have e : K^ε = U^6 := by
    unfold U
    rw [← Real.rpow_mul_natCast hK.le]
    push_cast
    ring_nf
  have low := μ.count_large hx hy hu hv (by positivity) hw hxy
  have hprod := mul_le_mul h₁ h₂ (show 0 ≤ μ.avg (fun i => y i^3) from
    μ.part_nn univ (fun i => pow_nonneg (hy i) _)) (by positivity)
  have up : (1/U)^3 ≤ (q₁ * U) * (q₂ * U) * (C * (U / K)) :=
    low.trans (mul_le_mul_of_nonneg_right hprod (by positivity))
  rw [Real.rpow_sub hK, Real.rpow_one, e]
  change K / U^6 / (q₁*q₂) ≤ C
  field_simp at up ⊢
  rw [div_le_div_iff₀ (by positivity) hK] at up
  rw [div_le_iff₀ (by positivity)]
  linarith only [up]

/-- Theorem 20.5, finite reduction. The parameter H can be exponential.
The input includes a lower bound for a difference of three full moments,
never a moment on the desired subset. -/
theorem exponential_count {K ε H : ℝ} (hK : 0 < K) (hH : 0 ≤ H)
    {x y : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (r : Fin n → ℝ) (hw : ∀ i, μ.w i ≤ K^(ε/24) / K)
    (h₁ : μ.avg (fun i => x i^3) ≤ K^(ε/24))
    (h₂ : μ.avg (fun i => y i^3) ≤ K^(ε/24))
    (h₈ : μ.avg (fun i => r i^8) ≤ K^(ε/24))
    (hxy : 1 / K^(ε/24) ≤ μ.avg (fun i => x i*y i*r i^2)
      - H * μ.avg (fun i => y i*r i^2) - H * μ.avg (fun i => x i*r i^2)) :
    K^(1-ε) ≤ ((hits x y H H).card : ℝ) := by
  let U := K^(ε/24)
  have hU : 0 < U := Real.rpow_pos_of_pos hK _
  let C : ℝ := (hits x y H H).card
  have hc : 0 ≤ C := Nat.cast_nonneg _
  have e : K^ε = U^24 := by
    unfold U
    rw [← Real.rpow_mul_natCast hK.le]
    push_cast
    ring_nf
  have a : 0 ≤ μ.avg (fun i => x i^3) := μ.part_nn univ fun i => pow_nonneg (hx i) _
  have b : 0 ≤ μ.avg (fun i => y i^3) := μ.part_nn univ fun i => pow_nonneg (hy i) _
  have d : 0 ≤ μ.avg (fun i => r i^8) := μ.part_nn univ fun i => by positivity
  have hprod := pow_le_pow_left₀ (mul_nonneg a b) (mul_le_mul h₁ h₂ b hU.le) 4
  have up : (1/U)^12 ≤ (U*U)^4 * (C * (U/K) * U^3) := by
    apply (μ.count_resonance r hx hy hH hH (by positivity) hw hxy).trans
    exact mul_le_mul hprod
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d h₈ 3) (by positivity))
      (by positivity) (by positivity)
  rw [Real.rpow_sub hK, Real.rpow_one, e]
  change K / U^24 ≤ C
  field_simp at up ⊢
  rw [div_le_div_iff₀ (by positivity) hK] at up
  rw [div_le_iff₀ (by positivity)]
  linarith only [up]

end QuadraticTwists.Law

end
end

/-! ## Arithmetic.lean -/
section
/-! # A conditional theorem for actual cusp forms

The input is a full normalized Hecke basis, two primitive quadratic
characters and their continued twists. The continuations must agree with
convergent Dirichlet series in a right half-plane. We avoid evaluating a
possibly divergent series at the center.

Construction of the analytic continuations and the estimates in PairData
remains open in this project. They are explicit hypotheses.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic
open Filter Finset Topology CongruenceSubgroup

abbrev Space (ℓ : ℕ) := CuspForm Γ(1) (2 * (ℓ : ℤ))

/-- Classical q-expansion coefficients. -/
def coeff {ℓ : ℕ} (f : Space ℓ) (n : ℕ) : ℂ :=
  (ModularFormClass.qExpansion 1 f).coeff ℂ n

/-- Eigenvector equation expressed on Fourier coefficients for each T_p. -/
def Normalized {ℓ : ℕ} (f : Space ℓ) : Prop :=
  coeff f 1 = 1 ∧ ∀ p : ℕ, Nat.Prime p → ∀ m : ℕ, 0 < m →
    coeff f (p*m) + (if p ∣ m then (p : ℂ)^(2*ℓ-1) * coeff f (m/p) else 0)
      = coeff f p * coeff f m

structure Population where
  halfWeight : ℕ
  weight_pos : 0 < halfWeight
  d : ℕ
  positive : 0 < d
  forms : Basis (Fin d) ℂ (Space halfWeight)
  normalized : ∀ i, Normalized (forms i)

/-- Order dividing two includes the trivial character of conductor one. -/
structure Twist where
  q : ℕ
  positive : 0 < q
  χ : DirichletCharacter ℂ q
  primitive : DirichletCharacter.IsPrimitive χ
  quadratic : χ ^ 2 = 1

def Twist.value (D : Twist) (n : ℕ) := D.χ (n : ZMod D.q)
def sign (F : Population) (D : Twist) : ℂ :=
  (-1 : ℂ) ^ F.halfWeight * D.χ (-1)

def coefficients (F : Population) (D : Twist) (i : Fin F.d) (m : ℕ) :=
  D.value m * coeff (F.forms i) m

structure Continued (F : Population) (D : Twist) where
  L : Fin F.d → ℂ → ℂ
  entire : ∀ i, AnalyticOnNhd ℂ (L i) Set.univ
  series : ∀ i (s : ℂ), (F.halfWeight : ℝ) + 1 < s.re →
    LSeriesHasSum (coefficients F D i) s (L i s)

namespace Continued
variable {F : Population} {D : Twist}

def central (X : Continued F D) (i : Fin F.d) := X.L i F.halfWeight

/-- The continuation data do not permit an arbitrary choice of central value. -/
theorem unique (X Y : Continued F D) (i : Fin F.d) : X.L i = Y.L i := by
  apply (X.entire i).eq_of_eventuallyEq (Y.entire i) (z₀ := (F.halfWeight : ℂ) + 2)
  have h : (F.halfWeight : ℝ) + 1 < ((F.halfWeight : ℂ) + 2).re := by simp
  filter_upwards [Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds h)] with s hs
  exact (X.series i s hs).LSeries_eq.symm.trans (Y.series i s hs).LSeries_eq

/-- Evaluate the centrally normalized functional equation at zero. -/
theorem forced_zero (X : Continued F D) (hs : sign F D = -1)
    (fe : ∀ i, X.central i = sign F D * X.central i) (i : Fin F.d) :
    X.central i = 0 := by
  have h := fe i
  rw [hs, neg_one_mul] at h
  have hh : (2:ℂ) * X.central i = 0 := by
    rw [two_mul, ← sub_neg_eq_add, ← h, sub_self]
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

end Continued

structure Pair where
  F : Population
  D₁ : Twist
  D₂ : Twist
  distinct : D₁.value ≠ D₂.value
  admissible₁ : sign F D₁ = 1
  admissible₂ : sign F D₂ = 1
  X : Continued F D₁
  Y : Continued F D₂


namespace Pair

def simultaneous (P : Pair) : Finset (Fin P.F.d) :=
  univ.filter fun i => P.X.central i * P.Y.central i ≠ 0

/-- The two mollifiers include their scalar normalizations. -/
def row (P : Pair) (μ : Law P.F.d) (M N T : Fin P.F.d → ℝ) : Row where
  n := P.F.d
  law := μ
  v i := (P.X.central i).re * M i
  w i := (P.Y.central i).re * N i
  t := T

abbrev Weights (P : ℕ → Pair) := ∀ k, Law (P k).F.d
abbrev Stat (P : ℕ → Pair) := ∀ k, Fin (P k).F.d → ℝ

def HasMoments (P : ℕ → Pair) (μ : Weights P) : Prop :=
  ∃ M N T : Stat P, PairData (fun k => (P k).row (μ k) (M k) (N k) (T k))

/-- Conditional weighted joint nonvanishing. The same argument works
for any sequence for which these moment limits hold. -/
theorem weighted {P : ℕ → Pair} {μ : Weights P} (h : HasMoments P μ) :
    1 / 10^16 ≤ liminf (fun k => (μ k).mass (P k).simultaneous) atTop := by
  obtain ⟨M,N,T,H⟩ := h
  apply H.joint_nonzero (fun k => (P k).X.central) (fun k => (P k).Y.central)
  · intro k i hi
    change ((P k).X.central i).re * M k i = 0
    rw [hi,Complex.zero_re,zero_mul]
  · intro k i hi
    change ((P k).Y.central i).re * N k i = 0
    rw [hi,Complex.zero_re,zero_mul]


/-- Pass to ordinary counting via finite test laws as in §11.
The transfer hypothesis concerns all events, uniformly. -/
theorem ordinary {P : ℕ → Pair} {μ : ℕ → Weights P} {e : ℕ → ℝ}
    (hm : ∀ j, HasMoments P (μ j)) (he : Tendsto e atTop (𝓝 0))
    (transfer : ∀ j, ∀ᶠ k in atTop, ∀ s : Finset (Fin (P k).F.d),
      (μ j k).mass s ≤ (s.card : ℝ) / (P k).F.d + e j) :
    1 / 10^16 ≤ liminf (fun k => ((P k).simultaneous.card : ℝ) / (P k).F.d) atTop := by
  let u := fun k => ((P k).simultaneous.card : ℝ) / (P k).F.d
  have upper (k : ℕ) : u k ≤ 1 := by
    have h : (P k).simultaneous.card ≤ (P k).F.d := by
      simpa using (card_le_univ (P k).simultaneous)
    have hd : (0 : ℝ) < (P k).F.d := by exact_mod_cast (P k).F.positive
    exact (div_le_one hd).mpr (by exact_mod_cast h)
  have lower (k : ℕ) : 0 ≤ u k := by unfold u; positivity
  change 1 / 10^16 ≤ liminf u atTop
  apply (le_liminf_iff (isBoundedUnder_of_eventually_le
    (Eventually.of_forall upper)).isCoboundedUnder_ge
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall lower))).mpr
  intro p hp
  obtain ⟨j,hj⟩ := (he.eventually_lt_const (show 0 < 1/10^16 - p by linarith)).exists
  have h' : ∀ᶠ k in atTop, p + e j < (μ j k).mass (P k).simultaneous :=
    (le_liminf_iff (isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun k => (μ j k).mass_le_one (P k).simultaneous)).isCoboundedUnder_ge
      (isBoundedUnder_of_eventually_ge
        (Eventually.of_forall fun k => (μ j k).mass_nonneg (P k).simultaneous))).mp
      (weighted (hm j)) _ (by linarith)
  filter_upwards [h', transfer j] with k hk htransfer
  exact lt_of_add_lt_add_right (hk.trans_le (htransfer (P k).simultaneous))

end Pair
end QuadraticTwists.Arithmetic

end
end

/-! ## Applications.lean -/
section
/-! # Conditional applications to central values and derivatives
The events use the continued twists themselves. Moment estimates,
including control of failure sets, remain hypotheses.
-/

noncomputable section
open Filter Finset Topology
namespace QuadraticTwists.Arithmetic

structure Instance where
  F : Population
  D : Twist
  X : Continued F D

namespace Instance

/-- The completion in §21, in a coordinate centered at zero. -/
def completed (J : Instance) (i : Fin J.F.d) (s : ℂ) : ℂ :=
  ((J.D.q : ℂ) / (2 * Real.pi)) ^ s *
    Complex.Gamma ((J.F.halfWeight : ℂ) + s) / Complex.Gamma J.F.halfWeight *
      J.X.L i ((J.F.halfWeight : ℂ) + s)

theorem completed_zero (J : Instance) (i : Fin J.F.d) :
    J.completed i 0 = J.X.central i := by
  have h : Complex.Gamma (J.F.halfWeight : ℂ) ≠ 0 := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero J.F.weight_pos.ne'
    rw [hm,Nat.cast_succ,Complex.Gamma_nat_eq_factorial]
    exact_mod_cast Nat.factorial_ne_zero m
  simp [completed,Continued.central,h]

def FE (J : Instance) : Prop :=
  ∀ i s, J.completed i s = sign J.F J.D * J.completed i (-s)

theorem vanishes (J : Instance) (fe : J.FE) (neg : sign J.F J.D = -1)
    (i : Fin J.F.d) : J.X.central i = 0 := by
  apply J.X.forced_zero neg _ i
  intro j
  simpa only [neg_zero,J.completed_zero] using fe j 0

def SimpleZero (J : Instance) (i : Fin J.F.d) : Prop :=
  J.X.central i = 0 ∧ deriv (J.X.L i) (J.F.halfWeight : ℂ) ≠ 0

/-- The scale b_h in the article. -/
def scale (J : Instance) (h : ℝ) : ℝ :=
  let L := Real.log (2 * (J.F.halfWeight : ℝ))
  L ^ (-(1/2) : ℝ) * Real.exp (-h * Real.sqrt (Real.log L))

variable (J : ℕ → Instance) (μ : ∀ k, Law (J k).F.d)

def family : Moments.Family where
  size k := (J k).F.d
  w k := (μ k).w
  nonneg k := (μ k).nonneg

theorem total_one (k : ℕ) : (family J μ).total k = 1 := by
  simpa [Moments.Family.total, Moments.Family.mean,family] using (μ k).total

def centralEvent (h : ℕ → ℝ) : (family J μ).Event :=
  fun k => {i | (J k).scale (h k) ≤ ‖(J k).X.central i‖}

def derivativeEvent (b : ℕ → ℝ) : (family J μ).Event :=
  fun k => {i | b k ≤ ‖deriv ((J k).X.L i) ((J k).F.halfWeight : ℂ)‖}

def simpleEvent : (family J μ).Event := fun k => {i | (J k).SimpleZero i}

/-- Apply the profile bounds to the actual central-value event. In the
paper h tends to infinity and the data have positive root number.
Those restrictions belong to the construction of the profiles. -/
theorem central_lower (h : ℕ → ℝ) {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1/2)
    (hm : (family J μ).Profile (centralEvent J μ h) 1 1 (1+δ) ((1-2*δ)/3)) :
    (1-2*δ)/(4+δ) ≤ liminf ((family J μ).mass (centralEvent J μ h)) atTop := by
  have hh := (family J μ).single_twist (centralEvent J μ h) hd hd' hm
  rw [one_mul] at hh
  exact (family J μ).liminf_of_lower _ hh
    (Eventually.of_forall fun k => (total_one J μ k).le)

/-- A large first derivative forces a simple zero on negative-sign rows.
This proves the conditional 37/64 claim from §21 for positive thresholds
with the indicated moment and optimization inputs. -/
theorem simple_lower (b : ℕ → ℝ) (hb : ∀ᶠ k in atTop, 0 < b k)
    (hfe : ∀ k, (J k).FE) (hneg : ∀ k, sign (J k).F (J k).D = -1)
    (hm : (family J μ).RankProfiles (derivativeEvent J μ b)
      (1/3) (fun a => (1+a)^3 - 1)) :
    37/64 ≤ liminf ((family J μ).mass (simpleEvent J μ)) atTop := by
  refine (family J μ).liminf_of_lower (simpleEvent J μ) ?_
    (Eventually.of_forall fun k => (total_one J μ k).le)
  intro p hp
  filter_upwards [(family J μ).simple_zero_constant (derivativeEvent J μ b) hm p hp, hb]
    with k hk hbk
  refine hk.trans_le ?_
  unfold Moments.Family.mass Moments.Family.mean
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ ((family J μ).nonneg k i)
  dsimp only
  by_cases hi : i ∈ derivativeEvent J μ b k
  · have hd : b k ≤ ‖deriv ((J k).X.L i) ((J k).F.halfWeight : ℂ)‖ := hi
    have hs : i ∈ simpleEvent J μ k :=
      ⟨(J k).vanishes (hfe k) (hneg k) i, norm_pos_iff.mp (hbk.trans_le hd)⟩
    rw [if_pos hi,if_pos hs]
  · rw [if_neg hi]
    split <;> norm_num

end Instance
end QuadraticTwists.Arithmetic

end
end

/-! ## Derivative.lean -/
section
/-!
# The first-derivative optimization in §21.2
For R(y) = y the moment functional and excess second moment reduce to
∫ (1+x)g(x) dx and ∫ g(x)^2/3 dx. We construct smooth profiles with
support bounded away from the right endpoint and prove the lower fraction
directly. The moment asymptotics and failure-set estimate are inputs.
-/
noncomputable section
open Filter Topology MeasureTheory Real
namespace QuadraticTwists.Derivative
open Moments
open scoped ContDiff

def first (a : ℝ) (g : ℝ → ℝ) := ∫ x in (0:ℝ)..a, (1+x)*g x
def excess (a : ℝ) (g : ℝ → ℝ) := ∫ x in (0:ℝ)..a, (g x)^2/3

def profile (a b x : ℝ) := 3*(1+x)*smoothTransition ((a+b-2*x)/(a-b))

theorem smooth (a b : ℝ) : ContDiff ℝ ∞ (profile a b) := by
  unfold profile
  exact (contDiff_const.mul (contDiff_const.add contDiff_id) : ContDiff ℝ ∞ (fun x : ℝ => 3*(1+x))).mul
    (smoothTransition.contDiff.comp (g := smoothTransition)
      (f := fun x => (a+b-2*x)/(a-b))
      ((contDiff_const.sub (contDiff_const.mul contDiff_id)).div_const _))

theorem right {a b x : ℝ} (h : b < a) (hx : (a+b)/2 ≤ x) : profile a b x = 0 := by
  have hz : (a+b-2*x)/(a-b) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [profile,smoothTransition.zero_of_nonpos hz,mul_zero]

theorem left {a b x : ℝ} (h : b < a) (hx : x ≤ b) : profile a b x = 3*(1+x) := by
  have ho : 1 ≤ (a+b-2*x)/(a-b) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  rw [profile,smoothTransition.one_of_one_le ho,mul_one]

theorem cubic (b : ℝ) :
    (∫ x in (0:ℝ)..b, (1+x)*(3*(1+x))) = (1+b)^3-1 := by
  have hd (x : ℝ) (_ : x ∈ Set.uIcc 0 b) :
      HasDerivAt (fun t => (1+t)^3) ((1+x)*(3*(1+x))) x := by
    convert (((hasDerivAt_id' x).const_add 1).pow 3) using 1
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous (fun x : ℝ => (1+x)*(3*(1+x)))).intervalIntegrable _ _)]
  norm_num

theorem estimates {a b : ℝ} (hb : 0 < b) (h : b < a) :
    (1+b)^3-1 ≤ first a (profile a b) ∧ 0 ≤ excess a (profile a b) ∧
    excess a (profile a b) ≤ first a (profile a b) := by
  have ha := hb.trans h
  have hc := (smooth a b).continuous
  have hi : Continuous (fun x => (1+x)*profile a b x) := by fun_prop
  have he : Continuous (fun x => (profile a b x)^2/3) := by fun_prop
  have hn (x : ℝ) : 0 ≤ (1+x)*profile a b x := by
    unfold profile
    rw [show ∀ t : ℝ, (1+x)*(3*(1+x)*t) = 3*(1+x)^2*t by intro t; ring]
    exact mul_nonneg (by positivity) (smoothTransition.nonneg _)
  unfold first excess
  refine ⟨?_,intervalIntegral.integral_nonneg_of_forall ha.le (fun x => by positivity),?_⟩
  · rw [← cubic, ← intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable 0 b) (hi.intervalIntegrable b a)]
    have hh : (∫ x in (0:ℝ)..b, (1+x)*(3*(1+x))) =
        ∫ x in (0:ℝ)..b, (1+x)*profile a b x := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hb.le]
      intro x hx
      simp only [left h hx.2]
    rw [hh]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall h.le hn)
  · apply intervalIntegral.integral_mono_on ha.le (he.intervalIntegrable _ _) (hi.intervalIntegrable _ _)
    intro x hx
    have hp : 0 ≤ profile a b x :=
      mul_nonneg (by linarith [hx.1]) (smoothTransition.nonneg _)
    have hl : profile a b x ≤ 3*(1+x) :=
      mul_le_of_le_one_right (by linarith [hx.1]) (smoothTransition.le_one _)
    nlinarith only [mul_le_mul_of_nonneg_right hl hp]


variable {F : Family} {E : F.Event} {A : ℝ}

/-- The n=1 moments of Proposition 21.2 after normalization, with the
negligible contribution on the complement of the event, for fixed profiles. -/
def Inputs (F : Family) (E : F.Event) (A : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → a < A → ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g →
    (∃ c : ℝ, c < a ∧ ∀ x, c ≤ x → g x = 0) →
    F.Bounds E (first a g) ((first a g)^2 + excess a g)

theorem optimize (hA : 0 < A) (h : Inputs F E A) :
    Lower (F.mass E) (1 - 1/(1+A)^3) := by
  have hh : Tendsto (fun b : ℝ => 1 - 1/(1+b)^3) (𝓝[<] A) (𝓝 (1 - 1/(1+A)^3)) := by
    have hi : Tendsto (fun b : ℝ => b) (𝓝[<] A) (𝓝 A) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    exact tendsto_const_nhds.sub (tendsto_const_nhds.div ((hi.const_add 1).pow 3) (by positivity))
  apply lower_of_limit hh
  filter_upwards [Ioo_mem_nhdsLT hA] with b hb
  obtain ⟨hb0,hbA⟩ := hb
  let a := (A+b)/2
  have hba : b < a := by unfold a; linarith
  have hdata := h a (hb0.trans hba) (by unfold a; linarith) (profile a b)
    (smooth a b) ⟨(a+b)/2,by linarith,fun _ => right hba⟩
  obtain ⟨hm,he,hem⟩ := estimates hb0 hba
  let m := first a (profile a b)
  let e := excess a (profile a b)
  have hm0 : 0 < m := by
    apply lt_of_lt_of_le _ hm
    nlinarith only [hb0,sq_nonneg b,pow_nonneg hb0.le 3]
  have hs : 0 < m^2 + e := add_pos_of_pos_of_nonneg (by positivity) he
  have hq : 1 - 1/(1+b)^3 ≤ m^2/(m^2+e) := by
    calc
      _ = ((1+b)^3-1)/(1+b)^3 := by rw [sub_div,div_self (by positivity)]
      _ ≤ m/(1+m) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        change (1+b)^3-1 ≤ m at hm
        linarith only [hm]
      _ ≤ m^2/(m^2+e) := by
        rw [div_le_div_iff₀ (by positivity) hs]
        change e ≤ m at hem
        linarith only [mul_le_mul_of_nonneg_left hem hm0.le]
  exact fun p hp => F.from_positive_second E hdata hs p (hp.trans_le hq)

theorem proportion {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1/2)
    (h : Inputs F E ((1-2*δ)/(3+3*δ))) :
    Lower (F.mass E) (1 - ((3+3*δ)/(4+δ))^3) := by
  have he := optimize (by exact div_pos (by linarith) (by linarith)) h
  rw [show 1+(1-2*δ)/(3+3*δ) = (4+δ)/(3+3*δ) by field_simp; ring,
    one_div,← inv_pow,inv_div] at he
  exact he

end QuadraticTwists.Derivative

namespace QuadraticTwists.Derivative

/-- Reduction of Jg(0) + J²g(0) by integration by parts. -/
theorem first_eq (a : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    first a g = (∫ x in (0:ℝ)..a, g x) + ∫ x in (0:ℝ)..a, ∫ t in x..a, g t := by
  let J := fun x : ℝ => ∫ t in x..a, g t
  have hd (x : ℝ) : HasDerivAt J (-g x) x :=
    intervalIntegral.integral_hasDerivAt_left (hg.intervalIntegrable _ _)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hc : Continuous J := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have ht : Continuous (fun x => (1+x)*g x) := by fun_prop
  have hh (x : ℝ) (_ : x ∈ Set.uIcc 0 a) :
      HasDerivAt (fun t => (1+t)*J t) (J x - (1+x)*g x) x := by
    convert ((hasDerivAt_id' x).const_add 1).mul (hd x) using 1
    ring
  have hp := intervalIntegral.integral_eq_sub_of_hasDerivAt hh
    ((hc.sub ht).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable 0 a) (ht.intervalIntegrable 0 a),
    show J a = 0 by simp [J]] at hp
  change first a g = J 0 + ∫ x in (0:ℝ)..a, J x
  unfold first
  linarith only [hp]

theorem excess_eq (a : ℝ) (g : ℝ → ℝ) :
    excess a g = ∫ x in (0:ℝ)..a, ∫ y in (0:ℝ)..1, (g x*y)^2 := by
  apply intervalIntegral.integral_congr
  intro x _
  simp only [mul_pow,intervalIntegral.integral_const_mul,integral_pow]
  norm_num
  ring

end QuadraticTwists.Derivative

namespace QuadraticTwists.Arithmetic.Instance
open Moments

/-- The completion factor equals one at the center. Its derivative
drops out because the center is a zero. -/
theorem completed_deriv (J : Instance) (i : Fin J.F.d) (hz : J.X.central i = 0) :
    deriv (J.completed i) 0 = deriv (J.X.L i) (J.F.halfWeight : ℂ) := by
  let l := (J.F.halfWeight : ℂ)
  let c := (J.D.q : ℂ)/(2*Real.pi)
  have hl : 0 < l.re := by simpa [l] using J.F.weight_pos
  have hc : c ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr J.D.positive.ne')
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hg : Complex.Gamma l ≠ 0 := by
    unfold l
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero J.F.weight_pos.ne'
    rw [hm,Nat.cast_succ,Complex.Gamma_nat_eq_factorial]
    exact_mod_cast Nat.factorial_ne_zero m
  have hgd := Complex.differentiableAt_Gamma (l + 0) (by
    intro m hm
    have e := congrArg Complex.re hm
    simp only [add_zero,Complex.neg_re,Complex.natCast_re] at e
    linarith [Nat.cast_nonneg (α := ℝ) m])
  have hld := ((J.X.entire i) (l+0) (Set.mem_univ _)).differentiableAt
  have hid := (hasDerivAt_id' (0 : ℂ)).const_add l
  have hd := ((((hasDerivAt_id' (0 : ℂ)).const_cpow (Or.inl hc)).mul
    (hgd.hasDerivAt.comp 0 hid)).div_const (Complex.Gamma l)).mul
      (hld.hasDerivAt.comp 0 hid)
  change J.X.L i l = 0 at hz
  exact hd.deriv.trans (by simp [hz,hg]; rfl)

/-- Direct route from fixed smooth profile estimates for n=1 to the
simple-zero proportion, without an optimization hypothesis. -/
theorem simple_lower_smooth (J : ℕ → Instance) (μ : ∀ k, Law (J k).F.d)
    (b : ℕ → ℝ) (hb : ∀ᶠ k in atTop, 0 < b k)
    (hfe : ∀ k, (J k).FE) (hneg : ∀ k, sign (J k).F (J k).D = -1)
    (hm : Derivative.Inputs (family J μ) (derivativeEvent J μ b) (1/3)) :
    37/64 ≤ liminf ((family J μ).mass (simpleEvent J μ)) atTop := by
  have hh : Lower ((family J μ).mass (derivativeEvent J μ b)) (37/64) := by
    have hd := Derivative.optimize (by norm_num : (0:ℝ) < 1/3) hm
    norm_num at hd ⊢
    exact hd
  refine (family J μ).liminf_of_lower (simpleEvent J μ) ?_
    (Eventually.of_forall fun k => (total_one J μ k).le)
  intro p hp
  filter_upwards [hh p hp, hb] with k hk hbk
  refine hk.trans_le ?_
  unfold Moments.Family.mass Moments.Family.mean
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ ((family J μ).nonneg k i)
  dsimp only
  by_cases hi : i ∈ derivativeEvent J μ b k
  · have hd : b k ≤ ‖deriv ((J k).X.L i) ((J k).F.halfWeight : ℂ)‖ := hi
    have hs : i ∈ simpleEvent J μ k :=
      ⟨(J k).vanishes (hfe k) (hneg k) i, norm_pos_iff.mp (hbk.trans_le hd)⟩
    rw [if_pos hi,if_pos hs]
  · rw [if_neg hi]
    split <;> norm_num

end QuadraticTwists.Arithmetic.Instance

namespace QuadraticTwists.Derivative

/-- No smooth first-derivative profile can improve the squared ratio
in §21.2 at a given length, even without the cutoff requirement. -/
theorem sharp {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ} (hg : Continuous g) :
    (first a g)^2 ≤ ((1+a)^3-1)*excess a g := by
  let S := (1+a)^3-1
  let m := first a g
  have hs : 0 < S := by
    unfold S
    nlinarith only [ha,sq_nonneg a,pow_nonneg ha.le 3]
  have hf : Continuous (fun x => (1+x)*g x) := by fun_prop
  have he : Continuous (fun x => (g x)^2/3) := by fun_prop
  have hp : Continuous (fun x : ℝ => (1+x)*(3*(1+x))) := by fun_prop
  have hn : 0 ≤ ∫ x in (0:ℝ)..a,
      S^2*((g x)^2/3) - (2*S*m)*((1+x)*g x) + m^2*((1+x)*(3*(1+x))) := by
    apply intervalIntegral.integral_nonneg_of_forall ha.le
    intro x
    calc
      0 ≤ (S*g x - 3*m*(1+x))^2/3 := by positivity
      _ = _ := by ring
  have h₁ := (continuous_const.mul he : Continuous (fun x => S^2*((g x)^2/3))).intervalIntegrable (μ := volume) 0 a
  have h₂ := (continuous_const.mul hf : Continuous (fun x => 2*S*m*((1+x)*g x))).intervalIntegrable (μ := volume) 0 a
  have h₃ := (continuous_const.mul hp : Continuous (fun x => m^2*((1+x)*(3*(1+x))))).intervalIntegrable (μ := volume) 0 a
  rw [intervalIntegral.integral_add (h₁.sub h₂) h₃, intervalIntegral.integral_sub h₁ h₂,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,cubic] at hn
  change 0 ≤ S^2*excess a g - (2*S*m)*m + m^2*S at hn
  change m^2 ≤ S*excess a g
  apply le_of_mul_le_mul_left _ hs
  apply sub_nonneg.mp
  convert hn using 1
  ring

end QuadraticTwists.Derivative

end
end
