import QuadraticTwists.TypicalBase
import QuadraticTwists.LocalTilt

/-! # The product estimate and short prime variance in Lemma 10.1 -/
noncomputable section
namespace QuadraticTwists.Typical
open Arithmetic Arithmetic.Sieve Finset Real

theorem Model.factor {k : ℝ} (M : Model k) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ (p:ℝ) ≤ k) (f : ℕ → ℝ → ℝ) :
    M.μ.avg (fun i => ∏ p ∈ S, f p (M.l i p)) =
      ∏ p ∈ S, M.μ.avg (fun i => f p (M.l i p)) := by
  simp_rw [← prod_coe_sort S]
  exact M.independent S hs (fun p => f p.val)

/-- Distinct primes have zero covariance without any size condition
on their product. -/
theorem Model.cross {k : ℝ} (M : Model k) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp' : (p:ℝ) ≤ k) (hq' : (q:ℝ) ≤ k) (hne : p ≠ q) :
    M.μ.avg (fun i => M.l i p * M.l i q) = 0 := by
  have hs : ∀ r ∈ ({p,q} : Finset ℕ), Nat.Prime r ∧ (r:ℝ) ≤ k := by
    simp [hp,hq,hp',hq']
  have he := M.factor {p,q} hs (fun _ x => x)
  simpa only [prod_insert (show p ∉ ({q} : Finset ℕ) by simp [hne]),prod_singleton,
    M.mean p hp.pos hp',if_neg hp.ne_one,zero_mul] using he

theorem support_model (B : Box) (hx : B.X ≤ K B.J) (p : ℕ) (hp : p ∈ B.support) :
    Nat.Prime p ∧ (p:ℝ) ≤ K B.J := by
  obtain ⟨hr,hpr⟩ := mem_filter.mp (mem_sdiff.mp hp).1
  have hd : p ≤ ⌊B.X⌋₊ := Nat.le_of_lt_succ (mem_range.mp hr)
  have hn := Nat.floor_pos.mp (hpr.pos.trans_le hd)
  exact ⟨hpr, ((Nat.cast_le.mpr hd).trans (Nat.floor_le (zero_le_one.trans hn))).trans hx⟩

theorem support_alpha (B : Box) {p : ℕ} (hp : p ∈ B.support) :
    alpha B.J.D p ^ 2 = 1 / (p:ℝ) := by
  have hpr := HarmonicBox.in_support B p hp
  have hcp : p.Coprime B.J.D.q := by
    apply hpr.coprime_iff_not_dvd.mpr
    intro hd
    apply (mem_sdiff.mp hp).2
    rw [forbidden_eq]
    exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpr,hd,B.J.D.positive.ne'⟩)
  rw [SecondStart.square_character,if_pos ((ZMod.isUnit_iff_coprime _ _).mpr hcp)]

theorem prime_variance_eq (B : Box) (hx : B.X ≤ K B.J) (M : Model (K B.J)) (Y : ℝ) :
    M.μ.avg (fun i => (primeSum B Y (M.l i))^2) = ∑ p ∈ small B Y, 1/(p:ℝ) := by
  have he : M.μ.avg (fun i => (primeSum B Y (M.l i))^2) =
      ∑ p ∈ small B Y, ∑ q ∈ small B Y, alpha B.J.D p * alpha B.J.D q *
      M.μ.avg (fun i => M.l i p * M.l i q) := by
    unfold Law.avg primeSum
    simp only [sq,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he]
  refine sum_congr rfl fun p hp => ?_
  have hps := (mem_filter.mp hp).1
  obtain ⟨hp₁,hp₂⟩ := support_model B hx p hps
  rw [sum_eq_single_of_mem p hp]
  · simp_rw [← sq,support_alpha B hps,M.variance p hp₁ hp₂,mul_one]
  · intro q hq hne
    obtain ⟨hq₁,hq₂⟩ := support_model B hx q (mem_filter.mp hq).1
    rw [M.cross hp₁ hq₁ hp₂ hq₂ hne.symm,mul_zero]

theorem prime_variance (B : Box) (hx : B.X ≤ K B.J) (M : Model (K B.J)) (Y : ℝ) :
    M.μ.avg (fun i => (primeSum B Y (M.l i))^2) ≤ ∑ p ∈ B.support, 1/(p:ℝ) := by
  rw [prime_variance_eq B hx M Y]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

def tilt (h Y : ℝ) (p : ℕ) : ℝ := if (p:ℝ) ≤ Y then h else 0

def primeFactor (B : Box) (u Y h : ℝ) (p : ℕ) (x : ℝ) :=
  exp (tilt h Y p * (alpha B.J.D p * x)) *
    localSquare p (alpha B.J.D p) (rotation B.X u p) x

theorem product_factor (B : Box) (u Y h : ℝ) (l : ℕ → ℝ) :
    exp (h*primeSum B Y l) * ‖euler B u l‖^2 =
      ∏ p ∈ B.support, primeFactor B u Y h p (l p) := by
  have he : h * primeSum B Y l =
      ∑ p ∈ B.support, tilt h Y p * (alpha B.J.D p * l p) := by
    simp only [primeSum,small,sum_filter,mul_sum,tilt,mul_ite,ite_mul,mul_zero,zero_mul]
  rw [he,Real.exp_sum,euler,norm_prod,← prod_pow]
  unfold primeFactor
  rw [prod_mul_distrib]
  congr 1
  exact prod_coe_sort B.support
    (fun p => localSquare p (alpha B.J.D p) (rotation B.X u p) (l p))


/-- Worst possible coefficient of 1/p on the unit circle. In particular
the phase drops out at h = 2 and this coefficient is exactly three. -/
def peak (h : ℝ) := 5 + h^2/2 - 2*h

theorem local_peak {h : ℝ} {z : ℂ} (hh : |h| ≤ 2) (hz : ‖z‖ = 1) :
    1+h^2/2+(4-2*h)*z.re ≤ peak h := by
  have he := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans_eq hz)
  have hn : 0 ≤ 4 - 2*h := by linarith [(abs_le.mp hh).2]
  unfold peak
  linarith [mul_le_mul_of_nonneg_left he hn]

theorem peak_le {h : ℝ} (hh : |h| ≤ 2) :
    peak h ≤ if h = 2 then 3 else 11 := by
  unfold peak
  split
  · subst h
    norm_num
  · have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at hs
    linarith [(abs_le.mp hh).1]

theorem factor_bound (B : Box) (hx : B.X ≤ K B.J) (M : Model (K B.J))
    (u Y h : ℝ) (hh : |h| ≤ 2) {p : ℕ} (hp : p ∈ B.support) :
    M.μ.avg (fun i => primeFactor B u Y h p (M.l i p)) ≤
      exp (peak (tilt h Y p) * (1/(p:ℝ)) + tiltConstant * (1/(p:ℝ)^(3/2:ℝ))) := by
  obtain ⟨h₁,h₂⟩ := support_model B hx p hp
  have hm : M.μ.avg (fun i => M.l i p) = 0 := by
    rw [M.mean p h₁.pos h₂,if_neg h₁.ne_one]
  have ht : |tilt h Y p| ≤ 2 := by unfold tilt; split <;> simp [hh]
  have hz : ‖rotation B.X u p‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have he := (abs_le.mp (local_estimate M.μ (fun i => M.l i p) (M.bound p h₁) hm
    (M.variance p h₁ h₂) p _ _ _ (by exact_mod_cast h₁.two_le) (support_alpha B hp) hz ht)).2
  have hb := div_le_div_of_nonneg_right (local_peak ht hz) (Nat.cast_nonneg p : 0 ≤ (p:ℝ))
  unfold primeFactor
  apply le_trans _ (Real.add_one_le_exp _)
  rw [mul_one_div]
  linarith only [he,hb]


theorem split_peak (B : Box) (Y h : ℝ) :
    (∑ p ∈ B.support, peak (tilt h Y p) * (1/(p:ℝ))) =
      peak h * (∑ p ∈ small B Y, 1/(p:ℝ)) +
      5 * (∑ p ∈ B.support \ small B Y, 1/(p:ℝ)) := by
  rw [← sum_sdiff (show small B Y ⊆ B.support from filter_subset _ _),add_comm,
    mul_sum,mul_sum]
  congr 1
  · refine sum_congr rfl fun p hp => ?_
    rw [tilt,if_pos (mem_filter.mp hp).2]
  · refine sum_congr rfl fun p hp => ?_
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
    have hn : ¬(p:ℝ) ≤ Y := fun he => h₂ (mem_filter.mpr ⟨h₁,he⟩)
    simp [tilt,hn,peak]

/-- The constant is independent of the frequency, the prime cutoff,
the model law and the conductor. At h = 0 the full product has rate 5. -/
theorem product_bound_precise (B : Box) (hx : B.X ≤ K B.J)
    (M : Model (K B.J)) (u Y h : ℝ) (hh : |h| ≤ 2) :
    M.μ.avg (fun i => exp (h*primeSum B Y (M.l i)) * ‖euler B u (M.l i)‖^2) ≤
      exp (tiltConstant * Cost.zetaBound (1/2)) *
        exp (peak h * (∑ p ∈ small B Y, 1/(p:ℝ)) +
          5 * (∑ p ∈ B.support \ small B Y, 1/(p:ℝ))) := by
  simp_rw [product_factor B u Y h]
  rw [M.factor B.support (support_model B hx) (primeFactor B u Y h)]
  have hnn (p : ℕ) (_ : p ∈ B.support) :
      0 ≤ M.μ.avg (fun i => primeFactor B u Y h p (M.l i p)) := by
    unfold Law.avg primeFactor localSquare
    exact sum_nonneg fun i _ => mul_nonneg (M.μ.nonneg i) (by positivity)
  apply (prod_le_prod hnn (fun _ hp => factor_bound B hx M u Y h hh hp)).trans
  rw [← Real.exp_sum,← Real.exp_add,Real.exp_le_exp,sum_add_distrib,
    split_peak,← Finset.mul_sum,add_comm]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ tiltConstant_pos.le
  unfold Cost.zetaBound
  rw [show (1:ℝ)+1/2 = 3/2 by norm_num]
  exact (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2)).sum_le_tsum _
    (fun _ _ => by positivity)


theorem product_bound : ∃ C : ℝ, 0 < C ∧ ∀ (B : Box), B.X ≤ K B.J →
    ∀ (M : Model (K B.J)) (u Y h : ℝ), |h| ≤ 2 →
    M.μ.avg (fun i => exp (h*primeSum B Y (M.l i)) * ‖euler B u (M.l i)‖^2) ≤
      C * exp ((if h = 2 then (3:ℝ) else 11) * (∑ p ∈ B.support, 1/(p:ℝ)) +
        2 * (∑ p ∈ B.support \ small B Y, 1/(p:ℝ))) := by
  refine ⟨_,exp_pos (tiltConstant * Cost.zetaBound (1/2)),?_⟩
  intro B hx M u Y h hh
  apply (product_bound_precise B hx M u Y h hh).trans
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply Real.exp_le_exp.mpr
  have hs : 0 ≤ ∑ p ∈ small B Y, 1/(p:ℝ) := sum_nonneg fun _ _ => by positivity
  have ht : 0 ≤ ∑ p ∈ B.support \ small B Y, 1/(p:ℝ) := sum_nonneg fun _ _ => by positivity
  have hm := mul_le_mul_of_nonneg_right (peak_le hh) hs
  rw [← sum_sdiff (show small B Y ⊆ B.support from filter_subset _ _)]
  split_ifs at hm ⊢ <;> linarith only [hm,ht]

end QuadraticTwists.Typical
