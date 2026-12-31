import Manin.UnitaryZeta
import Manin.NormFibers

/-! A28. The ordinary Dedekind series and its positive simple pole. -/

namespace Manin
open NumberField Filter Topology
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

/-- Voight, Quaternion Algebras, §26.2, (26.2.2) and Theorem 26.2.3.
H is the analytic extension of (s-1)ζ(s). We use only positivity of
the residue, without introducing the class number formula constants. -/
def UnitaryVoight (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ (R : ℝ) (H : ℂ → ℂ), 0 < R ∧ H 1 = (R : ℂ) ∧
    DifferentiableOn ℂ H {s | 0 < s.re} ∧
    ∀ s : ℂ, 1 < s.re →
      Summable (fun I : (Ideal (𝓞 K))⁰ => ‖1 / (Ideal.absNorm I.val : ℂ) ^ s‖) ∧
      H s = (s - 1) * ∑' I : (Ideal (𝓞 K))⁰, 1 / (Ideal.absNorm I.val : ℂ) ^ s

theorem unitary_full_group {s L : ℂ}
    (h : HasSum (fun I : (Ideal (𝓞 K))⁰ => (Ideal.absNorm I.val : ℂ) ^ (-s)) L) :
    HasSum (fun n : ℕ => ((normFiber (1 : (Ideal (𝓞 K))⁰) n).card : ℂ) *
      (n : ℂ) ^ (-s)) L := by
  have hs := unitary_zeta_delete 1 s L h
  rw [unitaryZetaFactor_one, one_mul] at hs
  refine (hasSum_normFiber _ hs).congr_fun fun n => ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun I hi => ?_
  rw [idealNorm, Complex.ofReal_natCast, (mem_normFiber _ _ _).mp hi]

theorem unitary_voight_residue {R : ℝ} {H : ℂ → ℂ}
    (he : H 1 = (R : ℂ)) (hd : DifferentiableOn ℂ H {s | 0 < s.re})
    (hs : ∀ s : ℂ, 1 < s.re →
      H s = (s - 1) * ∑' I : (Ideal (𝓞 K))⁰, 1 / (Ideal.absNorm I.val : ℂ) ^ s) :
    fullZetaResidue K = R := by
  have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hc := (hd.differentiableAt (ho.mem_nhds (by simp : (1 : ℂ) ∈ {s : ℂ | 0 < s.re}))).continuousAt
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi (1 : ℝ)) (Complex.continuous_ofReal.tendsto (1 : ℝ)))
  have ht' := hc.tendsto.comp ht
  rw [he] at ht'
  apply Tendsto.limUnder_eq
  apply tendsto_ofReal_iff.mp
  refine ht'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 1 < x := hx
  change H x = (fullZetaScaled K x : ℂ)
  rw [hs x (by simpa using hx'), fullZetaScaled]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_tsum,
    Complex.ofReal_inv, Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast, one_div]

theorem unitary_voight_apply (h : UnitaryVoight K) : UnitaryFullZeta K := by
  obtain ⟨R, H, hr, he, hd, hs⟩ := h
  have hv := unitary_voight_residue (K := K) he hd (fun s h => (hs s h).2)
  have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h1 : (1 : ℂ) ∈ {s : ℂ | 0 < s.re} := by simp
  refine ⟨hv.symm ▸ hr, _, dslope H 1, ho, fun s h => lt_of_lt_of_le (zero_lt_one : (0 : ℝ) < 1) (show 1 ≤ s.re from h),
    (Complex.differentiableOn_dslope (ho.mem_nhds h1)).mpr hd, ?_⟩
  intro s h
  obtain ⟨ha, hh⟩ := hs s h
  have hn : s ≠ 1 := by intro e; simp [e] at h
  rw [dslope_of_ne H hn, slope_def_field, he, hv, hh, ← add_div, sub_add_cancel,
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr hn)]
  simpa only [Complex.cpow_neg, one_div] using (Summable.of_norm ha).hasSum

end Manin
