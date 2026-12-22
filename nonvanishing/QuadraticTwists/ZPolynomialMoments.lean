import QuadraticTwists.RankTheoremFree
import QuadraticTwists.BothMeasures

/-! # Polynomial moments and rank bounds (§21)
All degrees and local modes are fixed before passing to the limit.
The cutoff condition in Rank.Test is explicit. In particular this file
does not assert the sharp endpoint case for a general smooth profile.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve TraceError Filter Topology Finset
open scoped ContDiff

/-- Expansion of a fixed test in the local Hecke basis. Its Sato--Tate
integral is the coefficient of the unit mode, with missing terms zero. -/
theorem Modes.polynomial {X : ℕ → Instance} {P : Finset ℕ} {V : Stat X} {d : ℝ}
    (hv : Modes X P V d) (S : Finset ℕ) (u : ℕ → ℝ) (hs : ∀ s ∈ S, LocalIndex P s) :
    Tendsto (fun k => mean (X k).F (fun l =>
      (∑ s ∈ S, u s * eigen (X k).F l s) * V k l)) atTop
      (𝓝 ((if 1 ∈ S then u 1 else 0) * d)) := by
  have ht := tendsto_finset_sum S fun s h => (hv s (hs s h)).const_mul (u s)
  simp only [mul_ite,mul_zero,sum_ite_eq',ite_mul,zero_mul] at ht ⊢
  apply ht.congr
  intro k
  simp only [mean,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem modes_sum {X : ℕ → Instance} {P : Finset ℕ} (s : Finset ℕ) (r : ℕ → ℝ)
    (V : ℕ → Stat X) (d : ℕ → ℝ) (h : ∀ j ∈ s, Modes X P (V j) (d j)) :
    Modes X P (fun k l => ∑ j ∈ s, r j * V j k l) (∑ j ∈ s, r j * d j) := by
  intro b hb
  have ht := tendsto_finset_sum s fun j hj => (h j hj b hb).const_mul (r j)
  by_cases he : b = 1 <;> simp only [he,if_pos,if_false,if_neg,mul_zero,sum_const_zero] at ht ⊢
  all_goals
    apply ht.congr
    intro k
    simp only [mean,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- A coefficient vector on an arbitrary parity degree range. Padding
with zero coefficients allows the two polynomials to have different degrees. -/
def polyY (X : ℕ → Instance) (P : Finset ℕ) (a : ℝ) (s : Finset ℕ)
    (r : ℕ → ℝ) (g : ℝ → ℝ) : Stat X :=
  fun k l => ∑ j ∈ s, r j * Y X P a j g k l

def polyE (a : ℝ) (s : Finset ℕ) (r : ℕ → ℝ) (g : ℝ → ℝ) : Rank.Kernel :=
  fun x y => ∑ j ∈ s, r j * Rank.Form a g j x y

def polyM (a : ℝ) (s : Finset ℕ) (r : ℕ → ℝ) (g : ℝ → ℝ) :=
  (∑ j ∈ s, r j) * Rank.J a g 0 + (∑ j ∈ s, r j * j) * Rank.J a (Rank.J a g) 0

theorem polyY_formula (X : ℕ → Instance) (P : Finset ℕ) (a : ℝ)
    (s : Finset ℕ) (r g) (k : ℕ) (l : Fin (X k).F.d) :
    polyY X P a s r g k l = (∑ j ∈ s, r j * (Rank.Twists.normalized X k l j).re) *
      mollifier X P a g k l := by
  simp only [polyY,Y,sum_mul,mul_assoc]

theorem polyE_formula (a : ℝ) (s : Finset ℕ) (r g) (x y : ℝ) :
    polyE a s r g x y = g x * (∑ j ∈ s, r j * y^j) -
      Rank.J a (Rank.J a g) x * (∑ j ∈ s, r j * j * ((j-1 : ℕ) : ℝ) * y^(j-2)) := by
  simp only [polyE,Rank.Form,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem smooth_form_cont {a : ℝ} {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (j : ℕ) :
    Continuous (Rank.Form a g j).uncurry := by
  have hg' := hg.continuous
  have hJ := (Rank.j_smooth (Rank.j_smooth hg a) a).continuous
  unfold Function.uncurry Rank.Form
  fun_prop

theorem polyE_cont {a : ℝ} (s : Finset ℕ) (r : ℕ → ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    Continuous (polyE a s r g).uncurry := by
  unfold Function.uncurry polyE
  refine continuous_finset_sum _ fun j _ => continuous_const.mul ?_
  exact smooth_form_cont hg j

theorem polyE_mean {a : ℝ} (s : Finset ℕ) (r : ℕ → ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    Rank.Mean a (polyE a s r g) = polyM a s r g := by
  induction s using Finset.induction_on with
  | empty => simp [Rank.Mean,polyM,polyE]
  | @insert j s hj ih =>
    have hc : Continuous (Rank.Form a g j).uncurry :=
      smooth_form_cont hg j
    rw [show polyE a (insert j s) r g =
        fun x y => r j * Rank.Form a g j x y + polyE a s r g x y by
          funext x y; simp [polyE,hj],
      Rank.mean_add (F := fun x y => r j * Rank.Form a g j x y)
        (continuous_const.mul hc) (polyE_cont s r hg),ih,
      show Rank.Mean a (fun x y => r j * Rank.Form a g j x y) =
        r j * Rank.Mean a (Rank.Form a g j) from intervalIntegral.integral_const_mul _ _,
      Rank.boundary a hg j]
    simp only [polyM,sum_insert hj]
    ring

theorem polyE_cov {a : ℝ} (s : Finset ℕ) (r : ℕ → ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {F : Rank.Kernel} (hf : Continuous F.uncurry) :
    Rank.Cov a (polyE a s r g) F = ∑ j ∈ s, r j * Rank.Cov a (Rank.Form a g j) F := by
  induction s using Finset.induction_on with
  | empty => simp [Rank.Cov,Rank.Mean,Rank.inner,polyE]
  | @insert j s hj ih =>
    have hc : Continuous (Rank.Form a g j).uncurry :=
      smooth_form_cont hg j
    rw [show polyE a (insert j s) r g =
        fun x y => r j * Rank.Form a g j x y + polyE a s r g x y by
          funext x y; simp [polyE,hj],
      Rank.cov_add (F := fun x y => r j * Rank.Form a g j x y)
        (continuous_const.mul hc) (polyE_cont s r hg) hf,ih,sum_insert hj]
    congr 1
    simp only [Rank.Cov,Rank.Mean,Rank.inner,mul_assoc,intervalIntegral.integral_const_mul,mul_add]

theorem poly_first {X : ℕ → Instance} {P : Finset ℕ} {a : ℝ}
    (n : ℕ) (r : ℕ → ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (h : ∀ j ∈ Rank.indices n, Modes X P (Y X P a j g)
      (∫ x in (0:ℝ)..a, g x + j * Rank.J a g x)) :
    Modes X P (polyY X P a (Rank.indices n) r g) (polyM a (Rank.indices n) r g) := by
  have hm : polyM a (Rank.indices n) r g =
      ∑ j ∈ Rank.indices n, r j * (Rank.J a g 0 + j * Rank.J a (Rank.J a g) 0) := by
    simp only [polyM,sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hm]
  apply modes_sum _ r (fun j => Y X P a j g)
  intro j hj
  have he := Residue.first (Residue.mono j) a hg
  simp only [Residue.source,Residue.weight,Residue.mono,one_pow,mul_one,one_mul] at he
  rw [← he]
  exact h j hj

theorem poly_mixed {X : ℕ → Instance} {P : Finset ℕ} {a : ℝ} {n : ℕ}
    (rule : Residue.Leibniz) (r t : ℕ → ℝ)
    {g f : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (h : ∀ j ∈ Rank.indices n, ∀ i ∈ Rank.indices n,
      Modes X P (fun k l => Y X P a j g k l * Y X P a i f k l) (Residue.action a j i g f)) :
    Modes X P (fun k l => polyY X P a (Rank.indices n) r g k l *
        polyY X P a (Rank.indices n) t f k l)
      (polyM a (Rank.indices n) r g * polyM a (Rank.indices n) t f +
        Rank.inner a (polyE a (Rank.indices n) r g) (polyE a (Rank.indices n) t f)) := by
  let s := Rank.indices n
  have sym (U V : Rank.Kernel) : Rank.Cov a U V = Rank.Cov a V U := by
    simp only [Rank.Cov,Rank.inner,mul_comm]
  have he : polyM a s r g * polyM a s t f + Rank.inner a (polyE a s r g) (polyE a s t f) =
      ∑ j ∈ s, r j * ∑ i ∈ s, t i * Residue.action a j i g f := by
    rw [← polyE_mean s r hg,← polyE_mean s t hf,← Rank.Cov,polyE_cov s r hg (polyE_cont s t hf)]
    refine sum_congr rfl fun j hj => congrArg (r j * ·) ?_
    rw [sym,polyE_cov s t hf (smooth_form_cont hg j)]
    refine sum_congr rfl fun i hi => congrArg (t i * ·) ?_
    rw [sym,Rank.Cov,Rank.boundary a hg,Rank.boundary a hf,
      Residue.identify rule hj hi hg hf]
  rw [he]
  have ht := modes_sum s r (fun j k l => ∑ i ∈ s, t i * (Y X P a j g k l * Y X P a i f k l))
    (fun j => ∑ i ∈ s, t i * Residue.action a j i g f)
    (fun j hj => modes_sum s t (fun i k l => Y X P a j g k l * Y X P a i f k l)
      (fun i => Residue.action a j i g f) (fun i hi => h j hj i hi))
  convert ht using 1
  funext k l
  simp only [polyY,s,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable (J : ℕ → Instance) (E : PrimeEstimates) (Hs : RankReduction.SplitInputs)
    (Hi : Arithmetic.StationaryPhase.Rank.Inputs) {δ m : ℝ} (hd : 0 ≤ δ) (hm : 0 < m)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ m*K (J k)^δ)
    (rule : Residue.Leibniz)
include E Hs Hi hd hm hw hq rule

/-- Both limits of Proposition 21.2 in the class Rank.Test. The common
degree n is arbitrary. The sum over S is the local test, in Hecke modes. -/
theorem polynomial_moments (n : ℕ)
    (hsgn : ∀ᶠ k in atTop, sign (J k).F (J k).D = (-1:ℂ)^n)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) {a : ℝ}
    (ha : 0 < a) (ha' : a < Residue.length δ)
    (S : Finset ℕ) (u : ℕ → ℝ) (hs : ∀ s ∈ S, LocalIndex P s)
    (r t : ℕ → ℝ) {g f} (hg : Rank.Test a g) (hf : Rank.Test a f) :
    Tendsto (fun k => mean (J k).F (fun l =>
      (∑ s ∈ S, u s * eigen (J k).F l s) * polyY J P a (Rank.indices n) r g k l))
      atTop (𝓝 ((if 1 ∈ S then u 1 else 0) * polyM a (Rank.indices n) r g)) ∧
    Tendsto (fun k => mean (J k).F (fun l =>
      (∑ s ∈ S, u s * eigen (J k).F l s) * (polyY J P a (Rank.indices n) r g k l *
        polyY J P a (Rank.indices n) t f k l)))
      atTop (𝓝 ((if 1 ∈ S then u 1 else 0) *
        (polyM a (Rank.indices n) r g * polyM a (Rank.indices n) t f +
        Rank.inner a (polyE a (Rank.indices n) r g) (polyE a (Rank.indices n) t f)))) := by
  have h : TestData J P a n := harmonic_modes J E Hs.hecke Hs.stirling hd hm hw hq n
    (first_all J Hs.petersson Hs.lau DiffTrace.shift_holds Hs.coeff hw n hsgn)
    (mixed_all_free J Hs Hi hw n hsgn)
    (first_coefficients_hold J E hd hm hw hq)
    (mixed_coefficients_hold J E hd hm hw hq) P hp ha ha'
  refine ⟨(poly_first n r hg.1 (X := J) (P := P) (a := a)
    (fun j hj => h.first j hj g hg)).polynomial S u hs, ?_⟩
  exact (poly_mixed rule r t hg.1 hf.1 (X := J) (P := P) (a := a) (n := n)
    (fun j hj i hi => h.mixed j hj g hg i hi f hf)).polynomial S u hs

variable (D : Transfer.Ramanujan) (G : Rank.Legendre) (hd' : δ < 1/2)
    {L : ∀ k, Fin (J k).F.d → ℝ} {C : ℤ → ℝ}
    (hwgt : ∀ k i, 0 < weight (J k).F i)
    (es : Transfer.EichlerSelberg (fun k => (J k).F) C)
    (sq : Transfer.SymmetricSquare (fun k => (J k).F) L)
include D G hd' hwgt es sq

/-- Theorem 21.1, supplying the transfer bundle from its source formulas. -/
theorem rank_from_formulas (n : ℕ) (b : ℕ → ℝ) (hb : Tendsto b atTop atTop)
    (hsgn : ∀ᶠ k in atTop, sign (J k).F (J k).D = (-1:ℂ)^n) :
    bothLower J (rankSet J n b)
        (G.S n (Residue.length δ)/(1+G.S n (Residue.length δ))) ∧
      limsup (upperMass J (highOrder J n)) atTop ≤ 1/(1+G.S n (Residue.length δ)) :=
  rank_theorem_free J (Transfer.from_formulas J Hs.petersson hw hwgt es sq)
    E Hs.petersson Hs.hecke D Hs.stirling Hs.lau Hs.coeff Hs Hi hd hm hw hq G rule hd'
    n b hb hsgn

/-- The rank-one specialization with the same transfer construction. -/
theorem derivative_from_formulas (he : RankTail.Bonnet G)
    (neg : ∀ k, sign (J k).F (J k).D = -1) :
    (∀ b : ℕ → ℝ, Tendsto b atTop atTop →
      bothLower J (derivativeSet J b) (1 - ((3+3*δ)/(4+δ))^3)) ∧
    (∀ ε : ℝ, 0 < ε → bothLower J (powerSet J ε) (1 - ((3+3*δ)/(4+δ))^3)) :=
  derivative_theorem_free J (Transfer.from_formulas J Hs.petersson hw hwgt es sq)
    E Hs.petersson Hs.hecke D Hs.stirling Hs.lau Hs.coeff Hs Hi hd hm hw hq G rule hd' he neg

/-- The exponential estimate following Theorem 21.1 for each fixed n. -/
theorem exponential_from_formulas (he : RankTail.Bonnet G) (n : ℕ)
    (hsgn : ∀ᶠ k in atTop, sign (J k).F (J k).D = (-1:ℂ)^n) :
    limsup (upperMass J (highOrder J n)) atTop ≤
      32*((n:ℝ)+1)/(Residue.length δ * RankTail.Λ (Residue.length δ)^(2*n)) := by
  have h := rank_theorem_free J (Transfer.from_formulas J Hs.petersson hw hwgt es sq)
    E Hs.petersson Hs.hecke D Hs.stirling Hs.lau Hs.coeff Hs Hi hd hm hw hq G rule hd'
    n _ hw hsgn
  exact h.2.trans (RankTail.tail_bound G (RankTail.expansion he) n
    (by unfold Residue.length; apply div_pos <;> linarith))

omit hd hq hd' in
/-- The fixed-conductor consequence with all derivative trace and coefficient
estimates supplied. The statement also allows bounded conductors. -/
theorem simple_from_formulas (he : RankTail.Bonnet G)
    (hfix : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ m) (neg : ∀ k, sign (J k).F (J k).D = -1) :
    bothLower J (simpleSet J) (37/64) := by
  have hq₀ : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ m*K (J k)^(0:ℝ) := by simpa using hfix
  exact simple_lower J (Transfer.from_formulas J Hs.petersson hw hwgt es sq)
    E Hs.petersson Hs.hecke D Hs.stirling Hs.lau DiffTrace.shift_holds Hs.coeff hm hw G he rule
    hfix neg (mixed_all_free J Hs Hi hw 1 (Eventually.of_forall fun k => by rw [pow_one,neg]))
    (first_coefficients_hold J E (le_refl 0) hm hw hq₀)
    (mixed_coefficients_hold J E (le_refl 0) hm hw hq₀)

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
