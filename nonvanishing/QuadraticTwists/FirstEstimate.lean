import QuadraticTwists.FirstCompare

/-! # A uniform upper bound for the signed first moment in §17.1 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve TraceError Transfer MeasureTheory Finset Real ShortGaussian Filter Topology Typical

variable (J : ℕ → Instance) (P : Finset ℕ) {a : ℝ}

theorem small_eq (I : Instance) (hP : forbidden I P = P) (hy : Y (K I) ≤ K I^a) :
    small (box I P a) (Y (K I)) = supportSet P (K I) := by
  change ((primes (K I^a) \ forbidden I P).filter
    fun p : ℕ => (p:ℝ) ≤ Y (K I)) = primes (Y (K I)) \ P
  rw [hP]
  ext p
  constructor
  · intro h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    obtain ⟨hp,ho⟩ := mem_sdiff.mp h₁
    exact mem_sdiff.mpr ⟨ProductRule.prime_mem (mem_filter.mp hp).2 h₂,ho⟩
  · intro h
    obtain ⟨hp,ho⟩ := mem_sdiff.mp h
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨primes_subset hy hp,ho⟩,(PrimeSum.prime_bounds hp).2⟩

theorem prime_cost (E : PrimeEstimates) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop,
      B k - root k - C ≤ ∑ p ∈ supportSet P k, 1/(p:ℝ) ∧
      (∑ p ∈ supportSet P k, 1/(p:ℝ)) ≤ B k+C := by
  obtain ⟨C,hC,h⟩ := reciprocals E
  let u := ∑ p ∈ P, 1/(p:ℝ)
  have hu : 0 ≤ u := sum_nonneg fun _ _ => by positivity
  refine ⟨C+u,by positivity,?_⟩
  filter_upwards [Y_top.eventually (eventually_ge_atTop 2),eventually_gt_atTop (1:ℝ),
    B_top.eventually (eventually_ge_atTop 0)] with k hy hk hb
  have ht := abs_le.mp (h (Y k) hy)
  have he : log (log (Y k)) = -root k + B k := by
    rw [Y,log_rpow (zero_lt_one.trans hk),log_mul (show rate k ≠ 0 from (exp_pos _).ne')
      (log_pos hk).ne',rate,log_exp]; rfl
  rw [he] at ht
  have h₁ : (∑ p ∈ supportSet P k, 1/(p:ℝ)) + ∑ p ∈ primes (Y k) ∩ P, 1/(p:ℝ) =
      ∑ p ∈ primes (Y k), 1/(p:ℝ) := by
    unfold supportSet
    rw [← Finset.sum_union (disjoint_left.mpr fun p h₁ h₂ =>
      (mem_sdiff.mp h₁).2 (mem_inter.mp h₂).2)]
    congr 1
    ext p; simp only [mem_union,mem_sdiff,mem_inter]; tauto
  have h₂ : (∑ p ∈ primes (Y k) ∩ P, 1/(p:ℝ)) ≤ u :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => by positivity
  have h₃ : (∑ p ∈ supportSet P k, 1/(p:ℝ)) ≤ ∑ p ∈ primes (Y k), 1/(p:ℝ) :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => by positivity
  have hr : 0 ≤ root k := rpow_nonneg hb _
  constructor <;> linarith

theorem first_error_range (H : FirstMoment.External) (hh : SecondStart.Hecke) (D : Ramanujan)
    (ha : 0 < a) (ha' : a < 1/3) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ K (J k) ^ (1/2:ℝ)) (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1) :
    ∀ᶠ k in atTop, let I := J k
      let S := small (box I P a) (Y (K I))
      |mean I.F (fun i => Gaussian.F (degree (K I)) (-sumAt I P a i) * central I i) -
        2 * ∫ x, Gaussian.F (degree (K I)) (-short I.D S x) * tiltLaw I.D S x ∂baseLaw S| ≤ 1/K I := by
  obtain ⟨C,K₀,hc,h⟩ := FirstMoment.uniform (by norm_num : (0:ℝ)<1/4)
    (by norm_num : (0:ℝ)<5) H
  filter_upwards [hw.eventually (eventually_ge_atTop C),hw.eventually (eventually_ge_atTop K₀),
    hw.eventually (lengths ha ha'),hw.eventually degree_margin,hs,
    hq] with k hk hk' hl hm hsig hq
  intro I S
  have hy := hl.2.2.1
  have hj := (degree_bounds (K I) hl.2.1).1
  have hp (p : ℕ) (h : p ∈ S) : Nat.Prime p := (Compare.small_mem h).1
  have hα (p : ℕ) (h : p ∈ S) : alpha I.D p ^ 2 = 1/(p:ℝ) :=
    support_alpha (box I P a) (mem_filter.mp h).1
  have hK := weight_gt I
  have hK' := zero_lt_one.trans hK
  refine le_trans (compare I S hp D hh hα hy (fun _ h => (Compare.small_mem h).2)
    (Compare.count _ (by linarith)) hj hm (by positivity : 0 ≤ C * K I ^ (-(5:ℝ))) ?_)
    (saving hK hc.le hk hm)
  intro r hr hR
  have he : (I.D.q:ℝ)*r ≤ K I ^ (1-1/4:ℝ) := by
    refine (mul_le_mul hq hR (by positivity) (by positivity)).trans_eq ?_
    rw [← rpow_add hK']; norm_num
  simpa only [alpha,← mul_div_assoc] using h I hk' r ⟨hsig,hr,he⟩

theorem first_error (H : FirstMoment.External) (hh : SecondStart.Hecke) (D : Ramanujan)
    (ha : 0 < a) (ha' : a < 1/3) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hd : ∀ k, (J k).D = (J 0).D) (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1) :
    ∀ᶠ k in atTop, let I := J k
      let S := small (box I P a) (Y (K I))
      |mean I.F (fun i => Gaussian.F (degree (K I)) (-sumAt I P a i) * central I i) -
        2 * ∫ x, Gaussian.F (degree (K I)) (-short I.D S x) * tiltLaw I.D S x ∂baseLaw S| ≤ 1/K I := by
  refine first_error_range J P H hh D ha ha' hw ?_ hs
  filter_upwards [((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp hw).eventually
    (eventually_ge_atTop ((J 0).D.q:ℝ))] with k hk
  rw [hd k]
  exact hk

end QuadraticTwists.Arithmetic.Joint.LogTilt
