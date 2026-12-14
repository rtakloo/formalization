import QuadraticTwists.Finite
import Mathlib.Order.LiminfLimsup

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
