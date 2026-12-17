import QuadraticTwists.SimpleZeroGenerating
import QuadraticTwists.RankQuadratureApprox

/-! §21.1, the splitting before (21.4) and (21.5).

Each local factor of the shifted mollifier product is
`(2-b_p)/(p-1) = 1/(p-1) + (1-b_p)/(p-1)`, the second part having no
constant term in the shift.  Expanding the product over the chosen
divisor records the primes taking the second part in a second divisor.
The identities here are exact for every shift and every profile. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve Filter Topology Finset Real Squarefree Typical HarmonicBox
open scoped Classical ContDiff

/-- Local choice between the constant part `f` and the shifted part `g`
at a prime that the outer divisor does not contain, contains and
assigns to the constant part, or contains and assigns to the shifted
part. -/
def pick (b c : Bool) (f g : ℝ) : ℝ :=
  if b then (if c then g else f) else (if c then 0 else 1)

theorem pick_sum (b : Bool) (f g : ℝ) :
    (∑ c : Bool, pick b c f g) = if b then f + g else 1 := by
  cases b <;> simp [pick, Fintype.sum_bool]
  exact add_comm _ _

variable {ι : Type} [Fintype ι]

/-- Expansion of a product of two-term local factors over the primes of
`d`.  The summation index records which of them take the second term. -/
theorem prod_split [DecidableEq ι] (d : Divisor ι) (f g : ι → ℝ) :
    (∏ i, if d i then f i + g i else 1) =
      ∑ e : Divisor ι, ∏ i, pick (d i) (e i) (f i) (g i) := by
  simp_rw [← pick_sum]
  rw [Fintype.prod_sum]

/-- Factorization of a local choice product into the shifted primes and
the remaining chosen primes.  The first factor vanishes unless every
shifted prime is a chosen one. -/
theorem pick_prod (d e : Divisor ι) (f g : ι → ℝ) :
    (∏ i, pick (d i) (e i) (f i) (g i)) =
      (∏ i, if e i then (if d i then g i else 0) else 1) *
        ∏ i, if d i && !e i then f i else 1 := by
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases d i <;> cases e i <;> simp [pick]

/-- The first factor of `pick_prod` is a gate: it is the plain product
over the shifted primes when they are all chosen, and zero otherwise. -/
theorem gate (d e : Divisor ι) (g : ι → ℝ) :
    (∏ i, if e i then (if d i then g i else 0) else 1) =
      if ∀ i, e i = true → d i = true then ∏ i, if e i then g i else 1 else 0 := by
  by_cases h : ∀ i, e i = true → d i = true
  · rw [if_pos h]
    refine prod_congr rfl fun i _ => ?_
    cases he : e i
    · simp
    · rw [if_pos rfl, if_pos (h i he), if_pos rfl]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨i, he, hd⟩ := h
    exact prod_eq_zero (mem_univ i) (by rw [if_pos he, if_neg hd])

variable (B : Box)

/-- The constant part of a local factor. -/
def flat (j : B.Place) : ℝ := 1/(B.p j - 1)

/-- The part of a local factor with no constant term in the shift. -/
def shifted (s : ℝ) (j : B.Place) : ℝ := (1 - z B.J s j.val)/(B.p j - 1)

theorem local_split (s : ℝ) (j : B.Place) :
    (2 - z B.J s j.val)/(B.p j - 1) = flat B j + shifted B s j := by
  rw [flat, shifted, div_add_div_same]
  ring_nf

/-- The exact subset expansion of the first generating function. -/
theorem single_expansion (w : ℝ → ℝ) (s : ℝ) :
    singleGenerating B w s =
      (∑ e : Divisor B.Place, ∑ d : Divisor B.Place, profileOf B w d *
          ∏ j, pick (d j) (e j) (flat B j) (shifted B s j))
        / (factor B.J B.P * T B.J) := by
  rw [single_tensor]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  simp_rw [local_split, prod_split, mul_sum]

theorem flat_prod (c : Divisor B.Place) :
    (∏ j, if c j then flat B j else 1) = Squarefree.weight B.p c := by
  refine prod_congr rfl fun j _ => ?_
  cases c j <;> simp [flat, Squarefree.mass]

/-- The regrouped first generating function.  The outer index carries the
primes of positive order in the shift; the inner index is the common
squarefree integer, weighted by `1/φ`. -/
theorem single_regroup (w : ℝ → ℝ) (s : ℝ) :
    singleGenerating B w s =
      (∑ e : Divisor B.Place, (∏ j, if e j then shifted B s j else 1) *
          ∑ d : Divisor B.Place, (if ∀ j, e j = true → d j = true then
              Squarefree.weight B.p (fun j => d j && !e j) * profileOf B w d else 0))
        / (factor B.J B.P * T B.J) := by
  rw [single_expansion]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [pick_prod, gate, flat_prod]
  by_cases h : ∀ j, e j = true → d j = true
  · rw [if_pos h, if_pos h]; ring
  · rw [if_neg h, if_neg h]; ring

/-- At zero shift every local factor is `1/(p-1)`, so the mass of the
first coefficient test is the common squarefree sum. -/
theorem single_mass (w : ℝ → ℝ) :
    singleMoment B w 0 =
      (∑ d : Divisor B.Place, Squarefree.weight B.p d * profileOf B w d)
        / (factor B.J B.P * T B.J) := by
  have h := single_coeff B w 0
  rw [iteratedDeriv_zero, pow_zero, one_mul] at h
  rw [← h, single_tensor]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  rw [mul_comm]
  congr 1
  rw [← flat_prod]
  refine prod_congr rfl fun j _ => ?_
  cases hd : d j
  · simp
  · have hp := B.prime_gt j
    simp only [if_pos rfl, z, neg_zero, zero_mul, exp_zero, flat]
    norm_num

/-- The mass of the first coefficient test is the atomic evaluation of
the profile against the common squarefree measure. -/
theorem mass_eval (I : Instance) (P : Finset ℕ) {a : ℝ} (ha : 0 < a) (g : ℝ → ℝ) :
    singleMoment (boxAt I P a) (extension a g) 0 =
      (commonAtoms (boxAt I P a)).eval g := by
  rw [single_mass, Atoms.eval, Finset.sum_div]
  refine sum_congr rfl fun d _ => ?_
  simp only [commonAtoms, Box.c]
  rw [profileOf, argument I P g ha (ix_one (boxAt I P a) d)]
  simp only [boxAt]
  ring

variable (J : ℕ → Instance) (P : Finset ℕ) {a δ M : ℝ}
    (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (hd : 0 ≤ δ) (hm : 0 < M) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)

include E hp hd hm hw hq in
/-- (21.4) at the zero Taylor coefficient: the mass of the first
coefficient test converges to the integral of the profile. -/
theorem first_coefficient_zero (ha : 0 < a) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    Tendsto (fun k => singleMoment (boxAt (J k) P a) (extension a g) 0) atTop
      (𝓝 (DiffTrace.sourceTest a g 0)) := by
  have he : DiffTrace.sourceTest a g 0 = ∫ x in (0:ℝ)..a, g x := by
    rw [DiffTrace.sourceTest]
    norm_num
  rw [he]
  refine Tendsto.congr (fun k => (mass_eval (J k) P ha g).symm) ?_
  exact ((common_regular J P a E hp hd hm hw hq).fixed ha hg)

theorem shifted_deriv (j : B.Place) (s : ℝ) :
    HasDerivAt (fun t => shifted B t j)
      (coordLog B.J j.val * z B.J s j.val / (B.p j - 1)) s := by
  have h : HasDerivAt (fun t => 1 - exp (-t * coordLog B.J j.val))
      (coordLog B.J j.val * exp (-s * coordLog B.J j.val)) s := by
    simpa using (exp_step (coordLog B.J j.val) s).const_sub 1
  simpa only [shifted, z] using h.div_const (B.p j - 1)

theorem z_zero (I : Instance) (r : ℕ) : z I 0 r = 1 := by
  rw [z, neg_zero, zero_mul, exp_zero]

theorem shifted_zero (j : B.Place) : shifted B 0 j = 0 := by
  rw [shifted, z, neg_zero, zero_mul, exp_zero, sub_self, zero_div]

/-- Derivative in the shift of the product over the shifted primes. -/
theorem gateProd_deriv (e : Divisor B.Place) (s : ℝ) :
    HasDerivAt (fun t => ∏ j, if e j then shifted B t j else 1)
      (∑ j, (∏ i ∈ univ.erase j, if e i then shifted B s i else 1) *
        (if e j then coordLog B.J j.val * z B.J s j.val / (B.p j - 1) else 0)) s := by
  have h := HasDerivAt.finset_prod (𝕜 := ℝ) (u := (univ : Finset B.Place))
    (f := fun j t => if e j then shifted B t j else 1)
    (f' := fun j => if e j then coordLog B.J j.val * z B.J s j.val / (B.p j - 1) else 0)
    (x := s) (fun j _ => by
      by_cases he : e j
      · simpa [he] using shifted_deriv B j s
      · simpa [he] using hasDerivAt_const s (1:ℝ))
  simpa only [smul_eq_mul] using h

/-- Only a single shifted prime survives the first derivative at zero. -/
theorem gate_zero (c : ℝ) (e : Divisor B.Place) (j : B.Place) :
    (∏ i ∈ univ.erase j, if e i then shifted B 0 i else 1) * (if e j then c else 0) =
      if e = fun i => decide (i = j) then c else 0 := by
  simp only [shifted_zero]
  by_cases hj : e j
  · rw [if_pos hj]
    by_cases hall : ∀ i, i ≠ j → e i = false
    · have he : e = fun i => decide (i = j) := by
        funext i
        by_cases hi : i = j
        · subst hi; simpa using hj
        · simpa [hi] using hall i hi
      rw [if_pos he, Finset.prod_eq_one, one_mul]
      intro i hi
      rw [hall i (Finset.ne_of_mem_erase hi)]
      rfl
    · push_neg at hall
      obtain ⟨i, hij, hi⟩ := hall
      have hit : e i = true := by
        cases h : e i
        · exact absurd h hi
        · rfl
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, mem_univ i⟩)
        (by rw [if_pos hit]), zero_mul, eq_comm, if_neg]
      intro h
      rw [h] at hit
      simp [hij] at hit
  · rw [if_neg hj, mul_zero, eq_comm, if_neg]
    intro h
    rw [h] at hj
    simp at hj

/-- Collapse of the outer sum after one differentiation: only the
divisor of the single shifted prime contributes. -/
theorem gate_collapse (c : ℝ) (F : Divisor B.Place → ℝ) (j : B.Place) :
    (∑ e : Divisor B.Place,
        (∏ i ∈ univ.erase j, if e i then shifted B 0 i else 1) *
          (if e j then c else 0) * F e) = c * F (fun i => decide (i = j)) := by
  have hstep : ∀ e : Divisor B.Place,
      (∏ i ∈ univ.erase j, if e i then shifted B 0 i else 1) *
          (if e j then c else 0) * F e =
        if e = (fun i => decide (i = j)) then c * F e else 0 := by
    intro e
    rw [gate_zero B c e j]
    by_cases he : e = (fun i => decide (i = j))
    · rw [if_pos he, if_pos he]
    · rw [if_neg he, if_neg he, zero_mul]
  rw [sum_congr rfl fun e _ => hstep e]
  simp

/-- The inner gate of `single_regroup` at a single shifted prime. -/
theorem single_gate_cond (d : Divisor B.Place) (j : B.Place) :
    (∀ i, (decide (i = j)) = true → d i = true) ↔ d j = true :=
  ⟨fun h => h j (by simp), fun h i hi => by rw [of_decide_eq_true hi]; exact h⟩

theorem single_generating_deriv (w : ℝ → ℝ) :
    HasDerivAt (singleGenerating B w)
      ((∑ e : Divisor B.Place,
          (∑ j, (∏ i ∈ univ.erase j, if e i then shifted B 0 i else 1) *
            (if e j then coordLog B.J j.val * z B.J 0 j.val / (B.p j - 1) else 0)) *
          ∑ d : Divisor B.Place, (if ∀ j, e j = true → d j = true then
              Squarefree.weight B.p (fun j => d j && !e j) * profileOf B w d else 0))
        / (factor B.J B.P * T B.J)) 0 := by
  have he : singleGenerating B w = fun s =>
      (∑ e : Divisor B.Place, (∏ j, if e j then shifted B s j else 1) *
          ∑ d : Divisor B.Place, (if ∀ j, e j = true → d j = true then
              Squarefree.weight B.p (fun j => d j && !e j) * profileOf B w d else 0))
        / (factor B.J B.P * T B.J) := funext (single_regroup B w)
  rw [he]
  exact (HasDerivAt.sum fun e _ => (gateProd_deriv B e 0).mul_const _).div_const _

/-- The numerator identity behind the first Taylor coefficient. -/
theorem first_numerator (w : ℝ → ℝ) :
    (∑ e : Divisor B.Place,
        (∑ j, (∏ i ∈ univ.erase j, if e i then shifted B 0 i else 1) *
          (if e j then coordLog B.J j.val * z B.J 0 j.val / (B.p j - 1) else 0)) *
        ∑ d : Divisor B.Place, (if ∀ j, e j = true → d j = true then
            Squarefree.weight B.p (fun j => d j && !e j) * profileOf B w d else 0)) =
      ∑ j : B.Place, coordLog B.J j.val / (B.p j - 1) *
        ∑ d : Divisor B.Place, (if d j then
            Squarefree.weight B.p (fun i => d i && !decide (i = j)) * profileOf B w d else 0) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  refine (gate_collapse B _ _ j).trans ?_
  rw [z_zero, mul_one]
  simp only [single_gate_cond]

/-- (21.4) at the first Taylor coefficient, exactly: only one shifted
prime survives, and the common squarefree index must contain it. -/
theorem single_first (w : ℝ → ℝ) :
    singleMoment B w 1 =
      -((∑ j : B.Place, coordLog B.J j.val / (B.p j - 1) *
          ∑ d : Divisor B.Place, (if d j then
              Squarefree.weight B.p (fun i => d i && !decide (i = j)) * profileOf B w d else 0))
        / (factor B.J B.P * T B.J)) := by
  have h0 : singleMoment B w 1 = -(deriv (singleGenerating B w) 0) := by
    have h := single_coeff B w 1
    rw [iteratedDeriv_one, pow_one] at h
    linarith
  rw [h0, (single_generating_deriv B w).deriv, first_numerator]

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
