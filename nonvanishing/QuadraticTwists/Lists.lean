import QuadraticTwists.Finite
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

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

