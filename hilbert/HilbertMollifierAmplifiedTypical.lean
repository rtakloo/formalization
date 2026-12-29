import HilbertHarmonicSmallValue
import HilbertHarmonicApproximation
import HilbertMollifierSecondMertens
import HilbertGoodEulerProduct
import HilbertWWIndexSupport
import HilbertIdealMoments
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! §28, lines 6595–6652. The first estimate of (typ) for the ideal
mollifier with a smooth cutoff. The prime sums retain multiplicities
even when several primes have the same norm. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real Filter QuadraticTwists.Typical
open scoped Classical ContDiff
variable {F ι : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))}
local notation "I" => Ideal (𝓞 F)
set_option maxHeartbeats 2200000

theorem amplified_prime_cubic (S : Set I) (X : ℝ) :
    (∑ q : Places S X, 1 / (normP q)^(3/2:ℝ)) ≤
      ∑' w : FinitePlace F, (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)^(-(3/2:ℝ)) := by
  have h := (good_norm_summable (F:=F) (3/2) (by norm_num)).sum_le_tsum
    ((univ : Finset (Places S X)).image goodPlace)
    (fun _ _ => rpow_nonneg (Nat.cast_nonneg _) _)
  rw [sum_image good_inj.injOn] at h
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h
  intro q _
  rw [goodPlace,FinitePlace.maximalIdeal_mk,rpow_neg (Nat.cast_nonneg _),one_div]
  rfl

theorem amplified_below_sum (S : Set I) {X Y : ℝ} (hy : Y ≤ X) :
    (∑ q ∈ below S X Y, 1/normP q) = ∑ q : Places S Y, 1/normP q := by
  symm
  refine sum_bij (fun q _ => (⟨q.val,q.property.1,q.property.2.1,
    q.property.2.2.1,q.property.2.2.2.trans hy⟩ : Places S X)) ?_ ?_ ?_ ?_
  · intro q _
    exact mem_filter.mpr ⟨mem_univ _,q.property.2.2.2⟩
  · intro i _ j _ he
    exact Subtype.ext (congrArg (fun q : Places S X => q.val) he)
  · intro q hq
    exact ⟨⟨q.val,q.property.1,q.property.2.1,q.property.2.2.1,
      below_bound S X Y q hq⟩,mem_univ _,rfl⟩
  · intro _ _
    rfl

theorem amplified_typical_second (hS : S.Finite) (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime)
    {M B D θ : ℝ} (hm : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - log Y| ≤ M)
    (ht : 0 < θ) (ht' : θ < 1/3) {K : ℕ → ℝ} (hK : Tendsto K atTop atTop)
    (s : ℕ → Finset ι) (w : ℕ → ι → ℝ) (f : ℕ → ι → I → ℝ)
    (hw : ∀ k, ∀ i ∈ s k, 0 ≤ w k i)
    (ww : ∀ᶠ k in atTop, WW S (K k) B D (s k) (w k) (f k))
    (law : ∀ᶠ k in atTop, ∀ i ∈ s k, ∀ u : Places S (K k^θ) → ℕ,
      f k i (idealIndex u) = Primes.basis u (fun q => f k i q.val)) :
    let R := fun k => log (log (K k))
    let J := fun k => ⌈(R k)^2⌉₊
    let p := fun k i => sharpPrimeSum S (K k) θ (f k i)
    ∀ r : ℝ, 0 < r → r < 1/2 → ∃ (g : ℝ → ℝ) (C₂ : ℝ),
      (∀ t, 0 ≤ t → t ≤ 1-r → g t = 1) ∧
      (∀ t, 0 ≤ t → 0 ≤ g t ∧ g t ≤ 1) ∧ (∀ t, 1 ≤ t → g t = 0) ∧
      ∀ᶠ k in atTop, ∑ i ∈ s k, w k i *
        (sharpSmoothValue S (K k) θ g (f k i) * amp (J k) (p k i))^2 ≤
          C₂ * (log (K k))^3 * (R k)^8 := by
  intro R J p r hr hr'
  have hb : 0 ≤ B := by
    refine ge_of_tendsto (harmonic_ww_mass (fun p hp => (hs p hp).2.ne_top)
      hK (s:=s) (v:=w) ⟨D,?_⟩) (.of_forall fun k => sum_nonneg (hw k))
    filter_upwards [ww,law] with k hk he
    refine ⟨f k,?_,hk⟩
    intro i hi
    simpa only [idealIndex,Pi.zero_apply,pow_zero,prod_const_one,Primes.basis,U] using he i hi 0
  let g : ContDiffBump (0:ℝ) := ⟨1-r,1,by linarith,by linarith⟩
  have hz (t : ℝ) (ht : 1 ≤ t) : g t = 0 :=
    g.zero_of_le_dist (by rw [Real.dist_eq,sub_zero]; exact ht.trans (le_abs_self _))
  have hg (t : ℝ) : |g t| ≤ 1 := by rw [abs_of_nonneg g.nonneg]; exact g.le_one
  let A₁ := (max M (log 2) + hS.toFinset.card) / log 2 + |1 - log (log 2)|
  let Z := ∑' w : FinitePlace F, (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)^(-(3/2:ℝ))
  let A := max 0 (max A₁ (tiltConstant * Z))
  have ha : 0 ≤ A := le_max_left _ _
  have ha₁ : A₁ ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have ha₂ : tiltConstant * Z ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C,_,H⟩ := ideal_moments g g.contDiff g.hasCompactSupport hz hg ha
  refine ⟨g,B*C+|D|,?_,fun _ _ => ⟨g.nonneg,g.le_one⟩,hz,?_⟩
  · intro t ht hu
    apply g.one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg ht]
    exact hu
  have hL := tendsto_log_atTop.comp hK
  have hR : Tendsto R atTop atTop := tendsto_log_atTop.comp hL
  filter_upwards [ww,law,hK.eventually (eventually_gt_atTop 1),
    hL.eventually (eventually_ge_atTop 1),hR.eventually (eventually_ge_atTop 240),
    hR.eventually (eventually_ge_atTop (2*A)),hR.eventually (eventually_ge_atTop (148/θ))]
    with k tr he hk hl hR₀ hA hθ
  change 1 ≤ log (K k) at hl
  let X := K k ^ θ
  let Y := K k ^ (1/(R k)^4:ℝ)
  have hR₁ : 1 ≤ R k := by linarith
  have hθ' : 148 ≤ θ*(R k)^2 := by
    have h := (div_le_iff₀ ht).mp hθ
    nlinarith [mul_le_mul_of_nonneg_left (le_self_pow₀ hR₁ (by decide : 2 ≠ 0)) ht.le]
  have hy : 4 ≤ Y := cutoff_large hk rfl hR₀
  have hyx : Y ≤ X := by
    apply rpow_le_rpow_of_exponent_le hk.le
    refine (div_le_iff₀ (by positivity : 0 < (R k)^4)).mpr ?_
    have h := pow_le_pow_right₀ hR₁ (by decide : 2 ≤ 4)
    linarith [mul_le_mul_of_nonneg_left h ht.le]
  have hx : 2 ≤ X := by linarith
  have hu := (abs_le.mp (second_mertens_excluded hS hm hx)).2
  have hlo := (abs_le.mp (second_mertens_excluded hS hm (show 2 ≤ Y by linarith))).1
  have htr : WW S (K k) B |D| (s k) (w k) (f k) := by
    intro m h1 h2 h3
    have hk' : 0 < K k := by linarith
    exact (tr m h1 h2 h3).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity)) (by positivity))
  have hz' := (mul_le_mul_of_nonneg_left (amplified_prime_cubic S X)
    tiltConstant_pos.le).trans ha₂
  have hv := (H S (K k) θ B |D| (s k) (w k) (f k) hs htr he hk ht ht' hR₀ hA hθ'
    hb (abs_nonneg _) (by rw [add_comm]; exact sub_le_iff_le_add.mp (hu.trans ha₁))
    (by rw [amplified_below_sum S hyx,sub_eq_add_neg,add_comm]; exact le_sub_iff_add_le.mp ((neg_le_neg ha₁).trans hlo))
    (hz'.trans (by linarith))).1
  refine hv.trans ?_
  change B * (C * exp (3 * R k) * R k ^ 8) + |D| / X ≤ _
  have ee : exp (3*R k) = (log (K k))^3 := by
    rw [show 3*R k = (3:ℕ)*R k by norm_num,exp_nat_mul]
    exact congrArg (fun x : ℝ => x^3) (exp_log (log_pos hk))
  rw [ee]
  have hd := div_le_self (abs_nonneg D) (show 1 ≤ X by linarith)
  have hd' := mul_le_mul_of_nonneg_left
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl (n:=3)) (one_le_pow₀ hR₁ (n:=8)))
    (abs_nonneg D)
  linarith only [hd,hd']

end QuadraticTwists.Hilbert.Hecke
