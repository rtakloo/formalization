import QuadraticTwists.CrossSeriesEq

/-! Equation (20.4) for each local Hecke mode. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve.CrossPad
open Filter Topology MeasureTheory Real TraceError Squarefree MixedTransport
open QuadraticTwists.Exceptions DirichletCharacter
open scoped ContDiff

def main (R : Pair) (P : Finset ℕ) (a : ℝ) (h : ℝ → ℝ) :=
  let X := box (Joint.first R) P a
  let Y := box (Joint.second R) P a
  4*Lproduct R*(∏ p ∈ P, (1-alpha R.D₁ p*alpha R.D₂ p)) *
    CrossTransport.paired X Y (smooth X h) (smooth Y h) (kernel R) / (4*X.normalizer*Y.normalizer)

theorem main_eq (R : Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (ho : OrderedAtOne) {a : ℝ} (ha : 0 < a) {h : ℝ → ℝ} (hs : ∀ u, 1 ≤ u → h u = 0) :
    (analyticPair R P hp).mainTerm (a * log (K (left R))) h 1
      (box (Joint.first R) P a).normalizer (box (Joint.second R) P a).normalizer =
      (main R P a h : ℂ) := by
  have he := diagonal R P hp ha hs
  dsimp only at he
  rw [PairEuler.MovingPair.mainTerm,removed_eq,ordered_eq ho,show (analyticPair R P hp).P = P from rfl,he]
  unfold main
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem scale (X : Box) (h : ℝ → ℝ) (b : ℝ) (i : Fin X.J.F.d) :
    X.profileValue (smooth X (fun x => b*h x)) i = b * X.profileValue (smooth X h) i := by
  unfold Box.profileValue mix Squarefree.coeff applyTo smooth
  rw [← mul_div_assoc, Finset.mul_sum]
  refine congrArg (fun x : ℝ => x / (2 * X.normalizer)) ?_
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← mul_assoc,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

variable (R : ℕ → Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (A : DoublePoisson.Formula) (H : FirstMoment.External) (hh : SecondStart.Hecke)
    (F : QuadraticTwists.Active.Fourier)
    (E : PrimeEstimates) (ho : OrderedAtOne) {C : ℝ} (hH : Ratio.Hadamard C)
    {δ M a : ℝ} (hd : 0 ≤ δ) (hm : 0 < M) (ha : 0 < a) (ha' : a < (1-2*δ)/4)
    (hk : Tendsto (fun k => K (left (R k))) atTop atTop)
    (hi : ∀ᶠ k in atTop, ((R k).D₁.q:ℝ) ≤ M*K (left (R k))^δ)
    (hj : ∀ᶠ k in atTop, ((R k).D₂.q:ℝ) ≤ M*K (left (R k))^δ)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (htK : ∀ᶠ k in atTop, t k ≤ K (left (R k)))
    (hz : ∀ᶠ k in atTop, ∀ s : ℂ, ‖s-1‖ ≤ radius a (K (left (R k))) (t k) →
      LFunction (analyticPair (R k) P hp).ψ.primitiveCharacter s ≠ 0)
    {h : ℝ → ℝ} (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (hsup : ∀ u, 1 ≤ u → h u = 0)

include hp E ho hH hd hm ha ha' hk hi hj ht htK hz hs hc hsup

theorem diagonal_limit : Tendsto (fun k => main (R k) P a h) atTop
    (𝓝 ((∫ y in Set.Ioc (0:ℝ) 1, h y : ℝ)^2)) := by
  have he := twist_main_limit (fun k => Joint.first (R k)) (fun k => Joint.second (R k))
    (fun _ => rfl) P hp E hH hd (by linarith : δ < 1/2) hm ha hk hi hj ht htK
    (Eventually.of_forall fun k => (R k).distinct) hz hs hc hsup 1
  rw [one_mul] at he
  have hl := (Complex.continuous_re.tendsto _).comp he
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at hl
  apply hl.congr
  intro k
  exact (congrArg Complex.re (main_eq (R k) P hp ho ha hsup)).trans (Complex.ofReal_re _)

def value (R : Pair) (P : Finset ℕ) (a : ℝ) (h : ℝ → ℝ) (i : Fin R.F.d) :=
  let X := box (Joint.first R) P a
  let Y := box (Joint.second R) P a
  X.profileValue (smooth X h) i * Y.profileValue (smooth Y h) i

include A H hh F

theorem mode_limit (hb : ∀ u, |h u| ≤ 1) {r : ℕ} (hr : LocalIndex P r) :
    Tendsto (fun k => mean (R k).F (fun i => eigen (R k).F i r * value (R k) P a h i))
      atTop (𝓝 (if r = 1 then (∫ y in Set.Ioc (0:ℝ) 1, h y : ℝ)^2 else 0)) := by
  have hb' (J : Instance) := smooth_box (box J P a)
    (show 1 < K J ^ a from one_lt_rpow (weight_gt J) ha) hsup hb
  by_cases hr' : r = 1
  · subst r
    rw [if_pos rfl]
    have hl := CrossTransport.local_remainder R P hp hr A H hh F hd hm ha ha' hk hi hj
      _ _ (fun k => hb' (Joint.first (R k))) (fun k => hb' (Joint.second (R k)))
    have hm' := diagonal_limit R P hp E ho hH hd hm ha ha' hk hi hj ht htK hz hs hc hsup
    simpa only [if_true,main,sub_add_cancel,zero_add,value] using hl.add hm'
  · rw [if_neg hr']
    exact CrossTransport.nonconstant R P hp hr A H hh F hd hm ha ha' hk hi hj
      _ _ (fun k => hb' (Joint.first (R k))) (fun k => hb' (Joint.second (R k))) hr'

theorem unrestricted {r : ℕ} (hr : LocalIndex P r) :
    Tendsto (fun k => mean (R k).F (fun i => eigen (R k).F i r * value (R k) P a h i))
      atTop (𝓝 (if r = 1 then (∫ y in Set.Ioc (0:ℝ) 1, h y : ℝ)^2 else 0)) := by
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuous hs.continuous
  let b := (|D|+1)⁻¹
  have hb : 0 < b := by unfold b; positivity
  let g := fun x => b*h x
  have hgc : HasCompactSupport g := hc.mul_left (f := fun _ => b)
  have hgs : ∀ u, 1 ≤ u → g u = 0 := fun u he => by simp [g,hsup u he]
  have hgb (u : ℝ) : |g u| ≤ 1 := by
    rw [show g u = b*h u from rfl,abs_mul,abs_of_pos hb,show b = (|D|+1)⁻¹ from rfl,
      inv_mul_le_iff₀ (by positivity),mul_one]
    simpa only [Real.norm_eq_abs] using (hD u).trans (by linarith [le_abs_self D] : D ≤ |D|+1)
  have hl := mode_limit (h := g) R P hp A H hh F E ho hH hd hm ha ha' hk hi hj ht htK hz
    (contDiff_const.mul hs) hgc hgs hgb hr
  have hval (T : Pair) (i : Fin T.F.d) : value T P a g i = b^2 * value T P a h i := by
    simp only [value,g,scale]
    ring
  have he (k : ℕ) : mean (R k).F (fun i => eigen (R k).F i r * value (R k) P a g i) =
      b^2 * mean (R k).F (fun i => eigen (R k).F i r * value (R k) P a h i) := by
    rw [mean,mean,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hval]; ring
  have hint : (∫ y in Set.Ioc (0:ℝ) 1, g y) = b * ∫ y in Set.Ioc (0:ℝ) 1, h y :=
    integral_const_mul _ _
  simp only [he,hint,mul_pow] at hl
  have hv := hl.div_const (b^2)
  simpa only [mul_ite,ite_div,zero_div,mul_div_cancel_left₀ _ (pow_ne_zero 2 hb.ne')] using hv

theorem polynomial_limit (S : Finset ℕ) (hS : ∀ r ∈ S, LocalIndex P r) (c : ℕ → ℝ) :
    Tendsto (fun k => mean (R k).F (fun i =>
      (∑ r ∈ S, c r * eigen (R k).F i r) * value (R k) P a h i)) atTop
      (𝓝 ((if 1 ∈ S then c 1 else 0) * (∫ y in Set.Ioc (0:ℝ) 1, h y : ℝ)^2)) := by
  have hl := tendsto_finset_sum S (fun r hr => (unrestricted R P hp A H hh F E ho hH
    hd hm ha ha' hk hi hj ht htK hz hs hc hsup (hS r hr)).const_mul (c r))
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq'] at hl
  rw [ite_mul,zero_mul]
  apply hl.congr
  intro k
  unfold mean
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring

end QuadraticTwists.Arithmetic.Sieve.CrossPad
