import QuadraticTwists.FirstWalk

/-! # Comparing the tilted central value with its product integral -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Filter Topology
open Sieve TraceError Transfer MeasureTheory Finset Real ShortGaussian
open scoped Classical

variable (I : Instance) (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p) (D : Ramanujan)

def discrepancy : C(Cube S,ℝ) →ₗ[ℝ] ℝ where
  toFun f := mean I.F (fun i => f (coords S hp D I.F i) * central I i) -
    2 * ∫ x, f x * tiltLaw I.D S x ∂baseLaw S
  map_add' f g := by
    letI := finite_base S
    have hi (v : C(Cube S,ℝ)) : Integrable (fun x => v x * tiltLaw I.D S x) (baseLaw S) :=
      (v.continuous.mul (tilt_cont I.D S hp)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp only [ContinuousMap.add_apply,add_mul,mean,mul_add,sum_add_distrib,integral_add (hi f) (hi g)]
    ring
  map_smul' c f := by
    simp only [ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply,mean,mul_assoc,
      mul_left_comm _ c,← mul_sum,integral_const_mul,mul_sub]

theorem short_eq (i : Fin I.F.d) :
    short I.D S (coords S hp D I.F i) = ∑ p ∈ S, alpha I.D p * eigen I.F i p := by
  unfold short
  exact sum_coe_sort S (fun p => alpha I.D p * eigen I.F i p)

include hp D in
theorem compare (hh : SecondStart.Hecke)
    (ha : ∀ p ∈ S, alpha I.D p ^ 2 = 1/(p:ℝ)) {Y R E : ℝ}
    (hy : 2 ≤ Y) (hs : ∀ p ∈ S, (p:ℝ) ≤ Y) (hc : (S.card:ℝ) ≤ Y)
    {j : ℕ} (hj : 0 < j) (hl : Y^j ≤ R) (he : 0 ≤ E)
    (ht : ∀ r : ℕ, 0 < r → (r:ℝ) ≤ R →
      |mean I.F (fun i => eigen I.F i r * central I i) - 2*alpha I.D r| ≤ E) :
    |mean I.F (fun i => Gaussian.F j (-(∑ p ∈ S, alpha I.D p * eigen I.F i p)) * central I i) -
      2 * ∫ x, Gaussian.F j (-short I.D S x) * tiltLaw I.D S x ∂baseLaw S| ≤ (Y^3)^j * E := by
  let L := discrepancy I S hp D
  have h (r : ℕ) (hr : LocalIndex S r) (hR : (r:ℝ) ≤ R) :
      |L (term I.D S j r 0)| ≤ E := by
    simp only [L,discrepancy,LinearMap.coe_mk,AddHom.coe_mk,term,ContinuousMap.coe_mk,pow_zero,
      mul_one,basis_coords S hp D hh hr,tilt_basis I.D S hp ha hr]
    exact ht r hr.1 hR
  have h₁ : LocalIndex S 1 := ⟨one_pos,fun _ hq hd => (hq.not_dvd_one hd).elim⟩
  have h' := walk_bound I.D S j hp hy hs hc hj he L h j 1 h₁ (by simpa using hl)
  simpa only [L,discrepancy,LinearMap.coe_mk,AddHom.coe_mk,term,ContinuousMap.coe_mk,
    basis_one,one_mul,short_eq,Gaussian.F] using h'

theorem degree_margin :
    ∀ᶠ k in atTop, Y k ^ degree k ≤ k ^ (1/4:ℝ) := by
  filter_upwards [degree_small.eventually_lt_const (by norm_num : (0:ℝ)<1/4),
    eventually_ge_atTop (1:ℝ)] with k hd hk
  rw [Y,← rpow_mul_natCast (zero_le_one.trans hk),mul_comm]
  exact rpow_le_rpow_of_exponent_le hk hd.le

theorem saving {k C : ℝ} (hk : 1 < k) (hc : 0 ≤ C) (hk' : C ≤ k)
    (hd : Y k ^ degree k ≤ k ^ (1/4:ℝ)) :
    (Y k ^ 3)^degree k * (C * k ^ (-(5:ℝ))) ≤ 1/k := by
  have h := zero_lt_one.trans hk
  have hy : 0 ≤ Y k := rpow_nonneg h.le _
  rw [pow_right_comm]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) (hd.trans
    (rpow_le_self_of_one_le hk.le (by norm_num))) 3)
    (mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ k ^ (-(5:ℝ))))
    (by positivity) (by positivity)).trans_eq ?_
  rw [rpow_neg h.le,show k ^ (5:ℝ) = k ^ (5:ℕ) by norm_cast]
  field_simp
  ring

end QuadraticTwists.Arithmetic.Joint.LogTilt
