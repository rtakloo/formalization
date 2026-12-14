import QuadraticTwists.BoxAbsolute

/-! # Exact discarded weight on each modulus, §5 -/
noncomputable section
namespace QuadraticTwists.DoublePoisson
open Arithmetic Poisson Filter MeasureTheory Finset
variable {ι : Type} (T : Partition ι) {D E : Primitive} {Q c : ℕ}
  (J L : Instance) {u v : ℕ}

def remainder (T : Partition ι) (S : Finset ι) (p : ℝ × ℝ) : ℂ :=
  1 - ∑ b ∈ S, (T.W b p:ℂ)

theorem remainder_measurable (S : Finset ι) : Measurable (remainder T S) := by
  unfold remainder
  exact measurable_const.sub (Finset.measurable_sum _ fun b _ =>
    Complex.continuous_ofReal.measurable.comp (T.smooth b).continuous.measurable)

theorem remainder_bound (S : Finset ι) (p : ℝ × ℝ) : ‖remainder T S p‖ ≤ 1 := by
  have hu : ∑ b ∈ S, T.W b p ≤ 1 := by
    by_cases hp : 0 < p.1 ∧ 0 < p.2
    · have h := T.unity p hp.1 hp.2
      exact (h.summable.sum_le_tsum S (fun b _ => T.nonneg b p)).trans_eq h.tsum_eq
    have hz (b : ι) : T.W b p = 0 := by
      exact of_not_not fun hn => hp (T.quadrant b (subset_closure (show p ∈ Function.support (T.W b) from hn)))
    simp [hz]
  rw [remainder,← Complex.ofReal_sum,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu)]
  exact sub_le_self _ (sum_nonneg (fun b _ => T.nonneg _ _))

theorem kept_sum (hu : 0 < u) (hv : 0 < v) (c : ℕ) (S : Finset ι)
    (H : MellinBounds.Inputs) :
    (∫ p, Kernel.F J L u v c p) - ∑ b ∈ S, ∫ p, cut T (Kernel.F J L u v c) b p =
    ∫ p, remainder T S p * Kernel.F J L u v c p := by
  have hi (b : ι) : Integrable (cut T (Kernel.F J L u v c) b) := by
    obtain ⟨hd,hc,_⟩ := regular T J L hu hv c b
    exact hd.continuous.integrable_of_hasCompactSupport hc
  rw [← integral_finset_sum S (fun b _ => hi b),
    ← integral_sub (Kernel.integrable J L hu hv c H)
      (integrable_finset_sum _ (fun b _ => hi b))]
  apply integral_congr_ae
  filter_upwards with p
  simp [remainder,cut,sub_mul,sum_mul]


variable [NeZero c]

theorem orig_remainder (A : Formula) (D E : Primitive) (hu : 0 < u) (hv : 0 < v)
    (S : Finset ι) (ha : Summable (original D E v c (Kernel.F J L u v c))) :
    (∑' p, original D E v c (Kernel.F J L u v c) p) -
      ∑ b ∈ S, ∑' p, original D E v c (cut T (Kernel.F J L u v c) b) p =
    ∑' p, original D E v c (fun x => remainder T S x * Kernel.F J L u v c x) p := by
  have hf (b : ι) (_ : b ∈ S) : Summable (original D E v c (cut T (Kernel.F J L u v c) b)) := by
    obtain ⟨hd,hc,_⟩ := regular T J L hu hv c b
    exact summable_original A _ _ _ _ hd hc
  rw [← Summable.tsum_finsetSum hf,← ha.tsum_sub (summable_sum hf)]
  apply tsum_congr
  intro p
  dsimp only [original,cut,remainder]
  rw [sub_mul,one_mul,Finset.sum_mul,mul_sub,Finset.mul_sum]

variable [Countable ι]

theorem packet_remainder (A : Formula) (H : MellinBounds.Inputs)
    (i : Period Q D) (j : Period Q E) (hu : 0 < u) (hv : 0 < v)
    (S : Finset ι) (ha : Summable (original D E v c (Kernel.F J L u v c))) :
    (∑' b, ∑' z, packet T J L i j u v c b z) -
      ∑ b ∈ S, ∑' z, packet T J L i j u v c b z =
    (∑' p, original D E v c (fun x => remainder T S x * Kernel.F J L u v c x) p) -
      P c i j v 0 0 * ∫ p, remainder T S p * Kernel.F J L u v c p := by
  have hz (b : ι) : transform (c*Q) (cut T (Kernel.F J L u v c) b) 0 =
      ∫ p, cut T (Kernel.F J L u v c) b p := by
    obtain ⟨hd,hc,_⟩ := regular T J L hu hv c b
    exact zero_value _ (hd.continuous.integrable_of_hasCompactSupport hc) _
  rw [(boxes T J L A H i j hu hv ha).tsum_eq,
    zero_value _ (Kernel.integrable J L hu hv c H),
    ← orig_remainder T J L A D E hu hv S ha,← kept_sum T J L hu hv c S H]
  simp_rw [(packet_sum (c:=c) T J L A i j hu hv _).tsum_eq,hz]
  rw [sum_sub_distrib,← mul_sum]
  ring

end QuadraticTwists.DoublePoisson
