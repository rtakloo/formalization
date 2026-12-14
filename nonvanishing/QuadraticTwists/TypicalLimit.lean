import QuadraticTwists.TiltTail
import QuadraticTwists.ObservableBound
import QuadraticTwists.NormalizerGrowth

/-! # Typical size of the smoothed polynomial

For each fixed taper, a small positive exponent absorbs the local test.
A separate small power accounts for the reciprocal sharp normalizer. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Real Filter Topology Finset TraceError Instance
open scoped ContDiff

/-- The smooth polynomial with its local test before dividing by 2H. -/
def rawTaperOf (B : Box) (w : ℝ → ℝ) (i : Fin B.J.F.d) :=
  test B.J B.P i * Typical.taperedOf B w (eigen B.J.F i)

def rawTaper (B : Box) (j : ℕ) (i : Fin B.J.F.d) := rawTaperOf B (taper j) i

theorem smooth_raw (B : Box) (j : ℕ) (i : Fin B.J.F.d) :
    B.smooth j i = rawTaper B j i / (2*B.normalizer) := rfl

theorem scaled_threshold (J : ℕ → Instance) (P : Finset ℕ) {t ε : ℝ}
    (ht : 5*t < ε) (hw : Tendsto (fun k => K (J k)) atTop atTop) :
    Tendsto (fun k => (log (K (J k)))^(-(1/2:ℝ)-ε) *
      ((4:ℝ)^P.card * log (K (J k))^(1/2+5*t))) atTop (𝓝 0) := by
  have h := ((tendsto_rpow_neg_atTop (sub_pos.mpr ht)).comp
    (Real.tendsto_log_atTop.comp hw)).const_mul ((4:ℝ)^P.card)
  rw [mul_zero] at h
  apply h.congr
  intro k
  simp only [Function.comp_apply]
  rw [mul_left_comm _ ((4:ℝ)^P.card),← Real.rpow_add (log_pos (weight_gt _))]
  exact congrArg (fun z : ℝ => (4:ℝ)^P.card * log (K (J k)) ^ z) (by ring)

theorem smooth_size {B : Box} {j : ℕ} {i : Fin B.J.F.d} {t : ℝ}
    (hn : log (K B.J)^(1-t) ≤ B.normalizer)
    (hf : |rawTaper B j i| ≤ log (K B.J)^(3/2+4*t)) :
    |B.smooth j i| ≤ (4:ℝ)^B.P.card * log (K B.J)^(1/2+5*t) := by
  have hk := log_pos (weight_gt B.J)
  have hH := lt_of_lt_of_le (rpow_pos_of_pos hk _) hn
  rw [smooth_raw,abs_div,abs_of_pos (by positivity : 0 < 2*B.normalizer)]
  calc
    _ ≤ log (K B.J)^(3/2+4*t) / log (K B.J)^(1-t) :=
      div_le_div₀ (by positivity) hf (by positivity) (by linarith)
    _ = log (K B.J)^(1/2+5*t) := by
      rw [← Real.rpow_sub hk,show 3/2+4*t-(1-t) = 1/2+5*t by ring]
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

theorem raw_size (D : Transfer.Ramanujan) {B : Box} (hp : ∀ p ∈ B.P, Nat.Prime p)
    {w : ℝ → ℝ} {i : Fin B.J.F.d} {t ε : ℝ}
    (hc : (4:ℝ)^B.P.card ≤ log (K B.J)^(ε-4*t))
    (hf : |Typical.taperedOf B w (eigen B.J.F i)| ≤ exp ((3/2+4*t)*log (log (K B.J)))) :
    |rawTaperOf B w i| ≤ log (K B.J)^((3/2:ℝ)+ε) := by
  have hk := log_pos (weight_gt B.J)
  rw [mul_comm,← Real.rpow_def_of_pos hk] at hf
  rw [rawTaperOf,abs_mul]
  refine (mul_le_mul ((Transfer.test_bound D B.J B.P hp i).trans hc) hf
    (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hk,show ε-4*t+(3/2+4*t) = 3/2+ε by ring]

theorem negligible_subset {J : ℕ → Instance} {μ : Weights J}
    {E : (family J μ).Event} {A : ∀ k, Finset (Fin (J k).F.d)}
    (h : Tendsto (fun k => (μ k).mass (A k)) atTop (𝓝 0))
    (hs : ∀ᶠ k in atTop, ∀ i ∈ E k, i ∈ A k) :
    Tendsto ((family J μ).mass E) atTop (𝓝 0) := by
  classical
  apply squeeze_zero' (Eventually.of_forall ((family J μ).mass_nonneg E)) _ h
  filter_upwards [hs] with k hk
  change (∑ i, (μ k).w i * (if i ∈ E k then 1 else 0)) ≤ _
  simp_rw [mul_ite,mul_one,mul_zero]
  rw [← sum_filter]
  exact (μ k).mass_mono (show univ.filter (fun i => i ∈ E k) ⊆ A k from
    fun i hi => hk i (mem_filter.mp hi).2)

theorem typical_raw_aux (J : ℕ → Instance) (P : Finset ℕ)
    (H : Petersson.Inputs) (D : Transfer.Ramanujan) (hp : ∀ p ∈ P, Nat.Prime p)
    (hω : ∀ k i, 0 < weight (J k).F i) {a ε : ℝ} (he : 0 < ε)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (w : ℝ → ℝ) (hu : ∀ t : ℝ, 0 < t → t < 1 → Typical.UniformBoundsFor J P w a t) :
    Tendsto (fun k => (Transfer.tilted (J k).F 1 (hω k)).mass
      (univ.filter (fun i => log (K (J k))^((3/2:ℝ)+ε) < |rawTaperOf (box (J k) P a) w i|)))
        atTop (𝓝 0) := by
  let t := min (ε/10) (1/2)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have ht' : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hs : 0 < ε-4*t := by linarith [show t ≤ ε/10 from min_le_left _ _]
  have hc := ((tendsto_rpow_atTop hs).comp (tendsto_log_atTop.comp hw)).eventually
    (eventually_ge_atTop ((4:ℝ)^P.card))
  have h := Typical.tail_limit_for J P w a hω H hw ht ht' (hu t ht ht')
  apply squeeze_zero' (Eventually.of_forall fun k => Law.mass_nonneg _ _) _ h
  filter_upwards [hc] with k hk
  apply Law.mass_mono
  intro i hi
  obtain ⟨hi,hlt⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi,lt_of_not_ge fun hle => ?_⟩
  exact (not_le.mpr hlt) (raw_size (B := box (J k) P a) (w := w) (t := t) D hp hk hle)

/-- Lemma 10.1 for the prescribed taper, retaining the full local test
and its original unnormalized size threshold. -/
theorem typical_raw (J : ℕ → Instance) (P : Finset ℕ)
    (H : Petersson.Inputs) (D : Transfer.Ramanujan) (hp : ∀ p ∈ P, Nat.Prime p)
    (hω : ∀ k i, 0 < weight (J k).F i) {a ε : ℝ} (he : 0 < ε)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hu : ∀ (j : ℕ) (t : ℝ), 0 < t → t < 1 → Typical.UniformBounds J P j a t) (j : ℕ) :
    Tendsto (fun k => (Transfer.tilted (J k).F 1 (hω k)).mass
      (univ.filter (fun i => log (K (J k))^((3/2:ℝ)+ε) < |rawTaper (box (J k) P a) j i|)))
        atTop (𝓝 0) :=
  typical_raw_aux J P H D hp hω he hw (taper j) (hu j)

/-- The typical part of the smoothing hypothesis. The threshold may be
chosen independently of the taper index. -/
theorem typical_limit (J : ℕ → Instance) (P : Finset ℕ) (E : PrimeEstimates)
    (H : Petersson.Inputs) (D : Transfer.Ramanujan) (hp : ∀ p ∈ P, Nat.Prime p)
    (hω : ∀ k i, 0 < weight (J k).F i) {a δ M ε : ℝ} (ha : 0 < a)
    (hd : 0 ≤ δ) (hm : 0 < M) (he : 0 < ε)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    (hu : ∀ (j : ℕ) (t : ℝ), 0 < t → t < 1 → Typical.UniformBounds J P j a t) (j : ℕ) :
    ∃ T : ℕ → ℝ, Tendsto (fun k => (log (K (J k)))^(-(1/2:ℝ)-ε)*T k) atTop (𝓝 0) ∧
      Tendsto ((family J (fun k => Transfer.tilted (J k).F 1 (hω k))).mass
        (exceptional J (fun k => Transfer.tilted (J k).F 1 (hω k)) P a j T)) atTop (𝓝 0) := by
  let t := min (ε/10) (1/2)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have hs : 5*t < ε := by linarith [show t ≤ ε/10 from min_le_left _ _]
  refine ⟨_,scaled_threshold J P hs hw,?_⟩
  have hn := lower_normalizer_excluding J P E hp ha hd hm ht hw hq
  refine negligible_subset (typical_raw J P H D hp hω
    (a := a) (by positivity : 0 < 4*t) hw hu j) ?_
  filter_upwards [hn] with k hk
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,lt_of_not_ge fun hle => ?_⟩
  exact (not_le.mpr hi) (smooth_size (B := box (J k) P a) (j := j) (t := t) hk hle)


theorem raw_rescale (B : Box) (w : ℝ → ℝ) {C : ℝ} (hc : 0 < C) (i : Fin B.J.F.d) :
    rawTaperOf B w i = C * rawTaperOf B (fun x => w x / C) i := by
  unfold rawTaperOf Typical.taperedOf Squarefree.coeff Squarefree.applyTo Typical.profileOf
  rw [mul_left_comm C]
  congr 1
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro m _
  rw [← mul_assoc C,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro d _
  field_simp

/-- The complete cutoff class in Lemma 10.1. A fixed arbitrary
supremum norm is absorbed by half the exponent margin. -/
theorem typical_raw_for (J : ℕ → Instance) (P : Finset ℕ)
    (H : Petersson.Inputs) (D : Transfer.Ramanujan) (hp : ∀ p ∈ P, Nat.Prime p)
    (hω : ∀ k i, 0 < weight (J k).F i) {a ε : ℝ} (he : 0 < ε)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hu : ∀ w : ℝ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w →
      (∀ t : ℝ, 1 ≤ t → w t = 0) → (∀ t, |w t| ≤ 1) →
      ∀ t : ℝ, 0 < t → t < 1 → Typical.UniformBoundsFor J P w a t)
    (w : ℝ → ℝ) (hd : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (hs : ∀ t : ℝ, 1 ≤ t → w t = 0) :
    Tendsto (fun k => (Transfer.tilted (J k).F 1 (hω k)).mass
      (univ.filter (fun i => log (K (J k))^((3/2:ℝ)+ε) < |rawTaperOf (box (J k) P a) w i|)))
        atTop (𝓝 0) := by
  obtain ⟨A,hA⟩ := (hc.abs.isCompact_range hd.continuous.abs).bddAbove
  let C := 1 + |A|
  have hC : 0 < C := by unfold C; positivity
  let v := fun x => w x / C
  have hv : ∀ x, |v x| ≤ 1 := by
    intro x
    unfold v
    rw [abs_div,abs_of_pos hC,div_le_one hC]
    have hx : |w x| ≤ A := hA (Set.mem_range_self x)
    unfold C
    linarith [le_abs_self A]
  have hvd : ContDiff ℝ ∞ v := hd.div_const C
  have hvc : HasCompactSupport v :=
    hc.comp_left (g := fun x => x/C) (zero_div _)
  have hvs (t : ℝ) (ht : 1 ≤ t) : v t = 0 := by simp [v,hs t ht]
  have hl := typical_raw_aux J P H D hp hω (half_pos he) hw v (hu v hvd hvc hvs hv)
  have ht := ((tendsto_rpow_atTop (half_pos he)).comp
    (tendsto_log_atTop.comp hw)).eventually (eventually_ge_atTop C)
  apply squeeze_zero' (Eventually.of_forall fun k => Law.mass_nonneg _ _) _ hl
  filter_upwards [ht] with k hk
  apply Law.mass_mono
  intro i hi
  obtain ⟨hi,hlt⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi,lt_of_not_ge fun hle => (not_le.mpr hlt) ?_⟩
  rw [raw_rescale _ w hC,abs_mul,abs_of_pos hC]
  have hk' : C ≤ log (K (J k))^(ε/2) := hk
  refine (mul_le_mul hk' hle (abs_nonneg _) (hC.le.trans hk')).trans_eq ?_
  rw [← Real.rpow_add (log_pos (weight_gt _)),show ε/2+(3/2+ε/2) = 3/2+ε by ring]

end QuadraticTwists.Arithmetic.Sieve
