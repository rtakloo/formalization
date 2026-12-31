import Manin.UnitaryZeta

/-! A05. Identify the coefficient of the ordinary pole by restricting the
full ideal series to the real axis from the right. -/

namespace Manin

open Filter Topology
open scoped NumberField nonZeroDivisors

/-- The ordinary Dedekind zeta pole with an independently specified residue. -/
def OrdinaryZetaPole (K : Type) [Field K] [NumberField K] (A : ℝ) : Prop :=
  0 < A ∧ ∃ (U : Set ℂ) (Z : ℂ → ℂ), IsOpen U ∧
    {s : ℂ | 1 ≤ s.re} ⊆ U ∧ DifferentiableOn ℂ Z U ∧ ∀ s : ℂ, 1 < s.re →
      HasSum (fun I : (Ideal (𝓞 K))⁰ => (Ideal.absNorm I.val : ℂ) ^ (-s))
        (Z s + (A : ℂ) / (s - 1))

variable {K : Type} [Field K] [NumberField K] {A : ℝ}

theorem fullZetaScaled_of_hasSum {s : ℝ} {L : ℂ}
    (h : HasSum (fun I : (Ideal (𝓞 K))⁰ => (Ideal.absNorm I.val : ℂ) ^ (-(s : ℂ))) L) :
    (fullZetaScaled K s : ℂ) = ((s : ℂ) - 1) * L := by
  rw [← h.tsum_eq]
  simp only [fullZetaScaled, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_tsum, Complex.ofReal_inv, Complex.ofReal_cpow (Nat.cast_nonneg _),
    Complex.ofReal_natCast, Complex.cpow_neg]

theorem ordinary_zeta_residue_limit (h : OrdinaryZetaPole K A) :
    Tendsto (fullZetaScaled K) (𝓝[>] (1 : ℝ)) (𝓝 A) := by
  obtain ⟨_, U, Z, ho, hu, hZ, hs⟩ := h
  have h1 : (1 : ℂ) ∈ U := hu (by simp)
  have hc : ContinuousAt Z 1 := (hZ.differentiableAt (ho.mem_nhds h1)).continuousAt
  have hid : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    simpa only [Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
  have hone : Tendsto (fun _ : ℝ => (1 : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 1) := tendsto_const_nhds
  have ht : Tendsto (fun s : ℝ => ((s : ℂ) - 1) * Z s + (A : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (A : ℂ)) := by
    simpa only [sub_self, zero_mul, zero_add, Function.comp_def] using
      Tendsto.add_const (A : ℂ) ((hid.sub hone).mul (hc.tendsto.comp hid))
  rw [← tendsto_ofReal_iff]
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs'
  have hsc : 1 < (s : ℂ).re := hs'
  have hn : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (fun he => by
    rw [he, Complex.one_re] at hsc
    exact lt_irrefl _ hsc)
  change ((s : ℂ) - 1) * Z s + (A : ℂ) = (fullZetaScaled K s : ℂ)
  rw [fullZetaScaled_of_hasSum (hs s hsc), mul_add, mul_div_cancel₀ _ hn]

theorem ordinary_zeta_residue (h : OrdinaryZetaPole K A) : fullZetaResidue K = A :=
  (ordinary_zeta_residue_limit h).limUnder_eq

theorem unitaryFullZeta_of_ordinary (h : OrdinaryZetaPole K A) : UnitaryFullZeta K := by
  change OrdinaryZetaPole K (fullZetaResidue K)
  rwa [ordinary_zeta_residue h]

end Manin
