import HilbertAdjointIdealSeries
import HilbertAdjointWeightCutoff
import HilbertMixedPrimeSet

/-! §29, lines 6960–6965. Finite Euler expansion at the boundary s = 1. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter Topology IsDedekindDomain
open scoped Classical
set_option maxHeartbeats 1800000

theorem adjoint_rect_series {ι : Type} [Fintype ι] (f : ι → ℕ → ℂ) (b : ι → ℂ)
    (h : ∀ i, HasSum (f i) (b i)) :
    HasSum (fun k : ι → ℕ => ∏ i, f i (k i)) (∏ i, b i) := by
  let t := fun n => Fintype.piFinset (fun _ : ι => range n)
  have ht : Tendsto t atTop atTop := by
    apply tendsto_atTop.2
    intro u
    refine (eventually_all_finset u (p:=fun k n => k ∈ t n)).mpr ?_
    intro k _
    filter_upwards [eventually_gt_atTop (univ.sup k)] with n hn
    exact Fintype.mem_piFinset.mpr fun i => mem_range.mpr ((le_sup (f:=k) (mem_univ i)).trans_lt hn)
  let g := fun k : ι → ℕ => ∏ i, f i (k i)
  have hg : Summable g := by
    apply Summable.of_norm
    apply summable_of_sum_le (fun _ => norm_nonneg _) (c:=∏ i, ∑' j, ‖f i j‖)
    intro u
    obtain ⟨n,hn⟩ := (ht.eventually (eventually_ge_atTop u)).exists
    refine le_trans (sum_le_sum_of_subset_of_nonneg (show u ⊆ t n from hn)
      (fun _ _ _ => norm_nonneg _)) ?_
    simp only [g,t,norm_prod]
    rw [sum_prod_piFinset (range n) (fun i j => ‖f i j‖)]
    exact prod_le_prod (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
      fun i _ => (h i).summable.norm.sum_le_tsum _ (fun _ _ => norm_nonneg _)
  have hlim : Tendsto (fun n => ∑ k ∈ t n, g k) atTop (𝓝 (∏ i, b i)) := by
    simp_rw [t,g,sum_prod_piFinset]
    exact tendsto_finset_prod _ fun i _ => (h i).tendsto_sum_nat
  have eq : (∑' k, g k) = ∏ i, b i := tendsto_nhds_unique (hg.hasSum.comp ht) hlim
  rw [← eq]
  exact hg.hasSum

variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F

theorem adjoint_at_one (w : P) (a : ℂˣ) (ha : ‖(a:ℂ)‖ = 1) :
    HasSum (adjointEulerSeries w a 1) (adjointWeight (adjointQ w) (2*(a:ℂ).re) : ℂ) := by
  let r := adjointPrimePower w 1
  have e : r = (↑(adjointQ w):ℂ)⁻¹ := by simp [r,adjointPrimePower,adjointQ,Complex.cpow_neg]
  have hp : 1 < adjointQ w := by
    unfold adjointQ
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hr : ‖r‖ < 1 := by
    rw [e,norm_inv,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
    exact inv_lt_one_of_one_lt₀ hp
  have hn : 1-r ≠ 0 := sub_ne_zero.mpr (by
    intro he
    rw [← he,norm_one] at hr
    exact lt_irrefl _ hr)
  have hm := mul_inv_cancel₀ a.ne_zero
  have hd : (1+r)^2-r*((↑(2*(a:ℂ).re:ℝ):ℂ))^2 = (1-(a:ℂ)^2*r)*(1-((a:ℂ)⁻¹)^2*r) := by
    rw [← ww_unitary_trace a ha]
    linear_combination (-2*r - r^2*((a:ℂ)*(a:ℂ)⁻¹+1))*hm
  simp only [adjointWeight,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one,
    Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow] at *
  rw [← e,hd,div_eq_mul_inv,mul_inv]
  have h := adjoint_complex_even a ha r hr
  rw [show 1-r^2 = (1-r)*(1+r) by ring,← mul_assoc, mul_assoc _ (1-r)⁻¹,
    inv_mul_cancel₀ hn,mul_one,mul_comm _ (1+r)] at h
  exact h

variable (E : Finset (FinitePlace F)) (R : ℝ) (a : FinitePlace F → ℂˣ)
theorem adjoint_base_primes : ∀ p ∈ mixedPrimeSet E, p ≠ ⊥ ∧ p.IsPrime := by
  rintro _ ⟨w,_,rfl⟩
  exact ⟨w.maximalIdeal.ne_bot,w.maximalIdeal.isPrime⟩

abbrev adjointSupported := Set.range (adjointIndex (X:=R) (adjoint_base_primes E))

theorem adjoint_cutoff_image :
    univ.image (goodPlace (S:=mixedPrimeSet E) (K:=R)) = adjointCutoff E R \ E := by
  ext w
  rw [mem_image,(adjoint_cutoff_mem E R w).2]
  constructor
  · rintro ⟨q,_,rfl⟩
    refine ⟨(adjointPlace E (fun w => (mixed_prime_mem E w).symm) q).property,?_⟩
    unfold adjointQ goodPlace
    rw [FinitePlace.maximalIdeal_mk]
    exact q.property.2.2.2
  · rintro ⟨hw,hr⟩
    let q : Places (mixedPrimeSet E) R := ⟨_,w.maximalIdeal.ne_bot,w.maximalIdeal.isPrime,
      fun h => hw ((mixed_prime_mem E w).mp h),hr⟩
    exact ⟨q,mem_univ _,FinitePlace.mk_maximalIdeal w⟩

theorem adjoint_finite_series (ha : ∀ w ∉ E, ‖(a w:ℂ)‖ = 1) :
    HasSum (fun b : adjointSupported E R => adjointTerm E a 1 b.val)
      (↑(∏ w ∈ adjointCutoff E R \ E, adjointWeight (adjointQ w) (2*(a w:ℂ).re) : ℝ) : ℂ) := by
  let e := Equiv.ofInjective _ (adjoint_index_inj (X:=R) (adjoint_base_primes E))
  rw [← e.hasSum_iff,Complex.ofReal_prod,← adjoint_cutoff_image,prod_image good_inj.injOn]
  change HasSum (fun k => adjointTerm E a 1 (adjointIndex (X:=R) (adjoint_base_primes E) k)) _
  simp_rw [adjoint_term_prod E (fun w => (mixed_prime_mem E w).symm) (adjoint_base_primes E)]
  exact adjoint_rect_series (fun q j => adjointEulerSeries (goodPlace q) (a (goodPlace q)) 1 j) _
    (fun q => adjoint_at_one _ _ (ha _ (adjointPlace E (fun w => (mixed_prime_mem E w).symm) q).property))

set_option maxHeartbeats 300000

theorem adjoint_finite_dom (ha : ∀ w ∉ E, ‖(a w:ℂ)‖ = 1) (b : adjointSupported E R) :
    ‖adjointTerm E a 1 b.val‖ ≤ ‖adjointTerm E (fun _ => 1) 1 b.val‖ := by
  obtain ⟨k,hk⟩ := b.property
  rw [← hk]
  simp_rw [adjoint_term_prod E (fun w => (mixed_prime_mem E w).symm) (adjoint_base_primes E),norm_prod]
  refine prod_le_prod (fun _ _ => norm_nonneg _) ?_
  intro q _
  have h := ha _ (adjointPlace E (fun w => (mixed_prime_mem E w).symm) q).property
  rw [adjointEulerSeries,adjointEulerSeries,norm_mul,norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  unfold satakeSum
  refine le_trans (norm_sum_le _ _) ?_
  change ‖(a (goodPlace q) : ℂ)‖ = 1 at h
  simp only [norm_mul,norm_pow,norm_inv,h,Units.val_one,inv_one,one_pow,one_mul,sum_const,card_range,nsmul_eq_mul,mul_one,Complex.norm_natCast,le_refl]

def adjointTrunc (Y : ℝ) : Finset (adjointSupported E R) :=
  ((Ideal.finite_setOf_absNorm_le ⌊Y⌋₊).preimage
    (show Function.Injective (fun b : adjointSupported E R => b.val.val) from
      fun _ _ e => Subtype.ext (Subtype.ext e)).injOn).toFinset

theorem adjoint_uniform_tail (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ a : FinitePlace F → ℂˣ, (∀ w ∉ E, ‖(a w:ℂ)‖ = 1) →
      ‖(↑(∏ w ∈ adjointCutoff E R \ E, adjointWeight (adjointQ w) (2*(a w:ℂ).re) : ℝ) : ℂ) -
        ∑ b ∈ adjointTrunc E R Y, adjointTerm E a 1 b.val‖ < ε := by
  let g := fun b : adjointSupported E R => ‖adjointTerm E (fun _ => 1) 1 b.val‖
  have hg : Summable g := (adjoint_finite_series E R (fun _ => 1) (by simp)).summable.norm
  have ht : Tendsto (adjointTrunc E R) atTop atTop := by
    apply tendsto_atTop.2
    intro u
    refine (eventually_all_finset u (p:=fun b Y => b ∈ adjointTrunc E R Y)).mpr ?_
    intro b _
    filter_upwards [eventually_ge_atTop (Ideal.absNorm b.val.val : ℝ)] with Y hY
    rw [adjointTrunc,Set.Finite.mem_toFinset]
    exact Nat.le_floor hY
  filter_upwards [(hg.hasSum.comp ht).eventually (Metric.ball_mem_nhds _ hε)] with Y hY
  intro a ha
  let t := adjointTrunc E R Y
  let f := fun b : adjointSupported E R => adjointTerm E a 1 b.val
  have h : (∑' b, g b) - ∑ b ∈ t, g b < ε := by
    refine lt_of_le_of_lt (le_abs_self _) ?_
    rw [← Real.dist_eq,dist_comm]
    exact hY
  refine lt_of_le_of_lt ?_ h
  have hf := adjoint_finite_series E R a ha
  unfold HasSum at hf
  have hg' := hg.hasSum
  unfold HasSum at hg'
  apply le_of_tendsto_of_tendsto ((hf.sub (tendsto_const_nhds (x:=∑ b ∈ t, f b))).norm)
    (hg'.sub (tendsto_const_nhds (x:=∑ b ∈ t, g b)))
  filter_upwards [eventually_ge_atTop t] with u hu
  change ‖∑ b ∈ u, f b - ∑ b ∈ t, f b‖ ≤ ∑ b ∈ u, g b - ∑ b ∈ t, g b
  rw [← sum_sdiff_eq_sub hu,← sum_sdiff_eq_sub hu]
  exact (norm_sum_le _ _).trans (sum_le_sum fun b _ => adjoint_finite_dom E R a ha b)

end QuadraticTwists.Hilbert.Hecke
