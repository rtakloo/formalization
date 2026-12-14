import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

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

