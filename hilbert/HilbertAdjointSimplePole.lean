import HilbertAdjointCompletedPole
import Mathlib.Analysis.Meromorphic.Order

/-! §29, lines 6736–6739. Pass from meromorphic order minus one to
the nonzero completed residue, removing any exponential conductor
multiplier before applying the local-product norm convention. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter
open scoped Topology

theorem adjoint_simple_residue {R : ℂ → ℂ} (hm : MeromorphicAt R 1)
    (ho : hm.order = ((-1 : ℤ) : WithTop ℤ)) :
    ∃ r : ℂ, r ≠ 0 ∧ Tendsto (fun s : ℂ => (s - 1) * R s) (𝓝[≠] 1) (𝓝 r) := by
  obtain ⟨g, hg, hn, he⟩ := hm.order_eq_int_iff.mp ho
  refine ⟨g 1, hn, hg.continuousAt.continuousWithinAt.tendsto.congr' ?_⟩
  filter_upwards [he, self_mem_nhdsWithin] with s hs hne
  have h : s - 1 ≠ 0 := sub_ne_zero.mpr hne
  simp only [hs, zpow_neg_one, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

variable {F : Type} [Field F] [NumberField F]
variable (β : FinitePlace F × Fin 3 → ℂ) (n : InfinitePlace F → ℕ)

/-- For a local-product completion take c = 0. A completion with a
factor Q^(s/2) uses c = log Q / 2. The residue in the norm formula
is the analytic residue divided by exp c. -/
theorem adjoint_simple_completed {R : ℂ → ℂ} (hm : MeromorphicAt R 1)
    (ho : hm.order = ((-1 : ℤ) : WithTop ℤ)) (c : ℂ)
    (matchR : ∀ᶠ s in 𝓝[{s : ℂ | 1 < s.re}] 1,
      R s = Complex.exp (c*s) *
        ((∏' w : FinitePlace F, (1-adjointPrimePower w s)⁻¹ * adjointTriple β w s) *
          (Complex.Gammaℝ s ^ Fintype.card (InfinitePlace F) *
            adjointGammaFactor (fun v => n v + 1) s))) :
    ∃ r : ℂ, Tendsto (fun s : ℂ => (s-1)*R s) (𝓝[≠] 1) (𝓝 r) ∧
      r / Complex.exp c ≠ 0 ∧
      Tendsto (fun s => adjointRankinRegular (F:=F) β s *
        (Complex.Gammaℝ s ^ Fintype.card (InfinitePlace F) *
          adjointGammaFactor (fun v => n v + 1) s))
        (𝓝[{s : ℂ | 1 < s.re}] 1) (𝓝 (r / Complex.exp c)) := by
  obtain ⟨r, hr, ht⟩ := adjoint_simple_residue hm ho
  refine ⟨r, ht, div_ne_zero hr (Complex.exp_ne_zero _), ?_⟩
  have hsub : 𝓝[{s : ℂ | 1 < s.re}] 1 ≤ 𝓝[≠] (1 : ℂ) := by
    apply nhdsWithin_mono
    intro s hs
    change 1 < s.re at hs
    change s ≠ 1
    rintro rfl
    simp at hs
  have he : Tendsto (fun s : ℂ => Complex.exp (c*s))
      (𝓝[{s : ℂ | 1 < s.re}] 1) (𝓝 (Complex.exp c)) := by
    have hc : Continuous (fun s : ℂ => Complex.exp (c*s)) := by fun_prop
    simpa only [mul_one] using (hc.continuousAt (x := 1)).continuousWithinAt
      (s := {s : ℂ | 1 < s.re}) |>.tendsto
  apply ((ht.mono_left hsub).div he (Complex.exp_ne_zero _)).congr'
  filter_upwards [matchR] with s hs
  rw [Pi.div_apply, hs, div_eq_iff (Complex.exp_ne_zero _)]
  unfold adjointRankinRegular
  ring

end QuadraticTwists.Hilbert.Hecke
