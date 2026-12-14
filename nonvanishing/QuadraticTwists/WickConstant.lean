import QuadraticTwists.WickScale

/-! # Removing the full Cq part of the square comparison in §16 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Offset
open Finset Real Filter Topology Sieve TraceError PrimeMoment ShortGaussian WalkTrace Gaussian

/-- The index-dependent part of the square trace, with positive log convention. -/
def logPiece (J : Instance) (n : ℕ) := WalkTrace.slope J n * (log n / 2)

theorem scalar_split (A : Sieve.Box) (D E : Twist) (i j : ℕ) :
    WalkTrace.scalar A D E i j (squareMain A.J) =
      Cq A.J * WalkTrace.scalar A D E i j (WalkTrace.slope A.J) -
      WalkTrace.scalar A D E i j (logPiece A.J) := by
  let L := iterate (supportSet A.P (K A.J)) (ShortGaussian.coeff E (K A.J)) j
    (iterate (supportSet A.P (K A.J)) (ShortGaussian.coeff D (K A.J)) i (evaluate A))
  have he (f : ℕ → ℝ) : WalkTrace.scalar A D E i j f = L f / (4*A.normalizer*A.normalizer) := by
    simp only [L,iterate_apply,WalkTrace.scalar,mainTerm,WalkTrace.form,sum_singleton,one_mul]
    rfl
  have h : squareMain A.J = Cq A.J • WalkTrace.slope A.J - logPiece A.J := by
    funext n
    simp only [squareMain,logPiece,WalkTrace.slope,alpha,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he,he,he,h,map_sub,map_smul,smul_eq_mul,sub_div,mul_div_assoc]

variable (J : ℕ → Instance) (P : Finset ℕ) {a : ℝ}
    (H : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (ha : 0 < a) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hd : ∀ k, (J k).D = (J 0).D) (hf : ∀ k, forbidden (J k) P = P)

include H hp ha hw hd hf

theorem offset_ratio :
    Tendsto (fun k => Cq (J k) / (box (J k) P a).normalizer) atTop
      (𝓝 ((1/a) / factor (J 0) P)) := by
  have hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ ((J 0).D.q:ℝ)*K (J k)^(0:ℝ) := by
    filter_upwards with k
    rw [hd k,rpow_zero,mul_one]
  have hm : 0 < ((J 0).D.q:ℝ) := by exact_mod_cast (J 0).D.positive
  have hc : 0 < factor (J 0) P := by
    rw [factor,hf]
    refine prod_pos fun p h => sub_pos.mpr ?_
    have hpr : (1:ℝ) < p := by exact_mod_cast (hp p h).one_lt
    exact (div_lt_one (by positivity)).mpr hpr
  have hz := (constant_limit J le_rfl hm hw hq).add ((fixed_subpower J hw hd).const_add 1)
  rw [add_zero,zero_add] at hz
  have ht := (hz.mul (normalizers J P H hp le_rfl hm ha hw hq).1).div_const (factor (J 0) P)
  rw [one_mul] at ht
  apply ht.congr
  intro k
  have hk := weight_gt (J k)
  have hn := (log_pos hk).ne'
  have hq' := zero_lt_one.trans_le (conductor_ge (J k).D)
  have he : (box (J k) P a).c = factor (J 0) P := by
    simp only [Sieve.Box.c,box,factor,hf]
  rw [Sieve.Box.sizeRatio,he,log_mul (zero_lt_one.trans hk).ne' hq'.ne']
  change ((_ - (_ + _)) / _ + (1 + _)) * (factor (J 0) P * log (K (J k)) / _) / _ = _
  have hpos := (box (J k) P a).normalizer_pos (valid _ _ ha)
  field_simp [hc.ne',hn,hpos.ne']
  ring

variable (R : Pair) (d : MixedInput.AdditiveDavenport)
    (h₁ : R.D₁.q.primeFactors ⊆ P) (h₂ : R.D₂.q.primeFactors ⊆ P)

include d h₁ h₂

theorem scaled_limit (i j : ℕ) :
    Tendsto (fun k => scaled R.D₁ R.D₂ i j (box (J k) P a)) atTop
      (𝓝 (cq (J 0).D * (wick i * wick j))) := by
  have hr := rows J R P H d hw hp h₁ h₂
  have ht := (wick_limit hr.toDiffuse hr.self₁ hr.self₂ hr.cross i j).const_mul (cq (J 0).D)
  have he := (scaled_error R.D₁ R.D₂ i j J P H hp ha hw hf).add ht
  rw [zero_add] at he
  apply he.congr
  intro k
  rw [hd k]
  exact sub_add_cancel _ _

theorem constant_comparison (i j : ℕ) :
    Tendsto (fun k => let A := box (J k) P a
      Cq (J k) * (WalkTrace.scalar A R.D₁ R.D₂ i j (WalkTrace.slope (J k)) -
        wick i * wick j * WalkTrace.scalar A R.D₁ R.D₂ 0 0 (WalkTrace.slope (J k))))
      atTop (𝓝 0) := by
  have ht := scaled_limit J P H hp ha hw hd hf R d h₁ h₂
  have h := (offset_ratio J P H hp ha hw hd hf).mul
    ((ht i j).sub ((ht 0 0).const_mul (wick i * wick j)))
  rw [wick,one_mul,mul_one,mul_comm (wick i * wick j) (cq _),sub_self,mul_zero] at h
  apply h.congr
  intro k
  have hn := (box (J k) P a).normalizer_pos (valid _ _ ha)
  simp only [scaled,show (box (J k) P a).J = J k from rfl]
  field_simp
  ring

def LogComparison (J : ℕ → Instance) (P : Finset ℕ) (a : ℝ) (R : Pair) :=
  ∀ i j, Tendsto (fun k => let A := box (J k) P a
    WalkTrace.scalar A R.D₁ R.D₂ i j (logPiece (J k)) -
      wick i * wick j * WalkTrace.scalar A R.D₁ R.D₂ 0 0 (logPiece (J k))) atTop (𝓝 0)

theorem square_iff_log :
    Stable J J P a R.D₁ R.D₂ (fun k => squareMain (J k)) ↔ LogComparison J P a R := by
  rw [stable_iff R.D₁ R.D₂ J P H hp ha hw hd hf]
  constructor <;> intro h i j
  all_goals
    have ht := (constant_comparison J P H hp ha hw hd hf R d h₁ h₂ i j).sub (h i j)
    rw [sub_zero] at ht
    apply ht.congr
    intro k
    have he (l m : ℕ) : WalkTrace.scalar (box (J k) P a) R.D₁ R.D₂ l m (squareMain (J k)) =
        Cq (J k) * WalkTrace.scalar (box (J k) P a) R.D₁ R.D₂ l m (WalkTrace.slope (J k)) -
        WalkTrace.scalar (box (J k) P a) R.D₁ R.D₂ l m (logPiece (J k)) :=
      scalar_split _ _ _ _ _
    simp only [he]
    ring

end QuadraticTwists.Arithmetic.Joint.Offset
