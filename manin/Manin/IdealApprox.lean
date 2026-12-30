import Mathlib.Analysis.SpecialFunctions.Integrals

/-! §3, Lemma 3.3. Approximation on one fixed half-open interval.
Dyadic subdivision preserves the open left and closed right endpoints
of the difference of two counting windows. -/

namespace Manin

open Set

/-- A property stable under addition and valid for constant interval
tests can be imposed on a uniform approximation of a continuous test. -/
theorem exists_ideal_step {ψ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hc : Continuous ψ) (hs : ∀ x, x ∉ Ioc a b → ψ x = 0)
    (Good : (ℝ → ℂ) → Prop)
    (hi : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b → ∀ z : ℂ,
      Good ((Ioc u v).indicator (fun _ => z)))
    (ha : ∀ f g, Good f → Good g → Good (f + g))
    {ε : ℝ} (he : 0 < ε) :
    ∃ f, Good f ∧ (∀ x, x ∉ Ioc a b → f x = 0) ∧ ∀ x, ‖ψ x - f x‖ ≤ ε := by
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc a b) hc.continuousOn) ε he
  have recStep (n : ℕ) (u v : ℝ) (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b)
      (h : v - u < 2 ^ n * δ) :
      ∃ f, Good f ∧ (∀ x, x ∉ Ioc u v → f x = 0) ∧ ∀ x ∈ Ioc u v, ‖ψ x - f x‖ ≤ ε := by
    induction n generalizing u v with
    | zero =>
      simp only [pow_zero, one_mul] at h
      refine ⟨_, hi u v hu huv hv (ψ v), fun x hx => indicator_of_not_mem hx _, ?_⟩
      intro x hx
      rw [indicator_of_mem hx, ← dist_eq_norm]
      apply le_of_lt
      apply hd x (show x ∈ Icc a b from ⟨hu.trans hx.1.le,hx.2.trans hv⟩)
        v (show v ∈ Icc a b from ⟨hu.trans huv,hv⟩)
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2)]
      linarith [hx.1]
    | succ n ih =>
      let w := (u + v) / 2
      have h₁ : u ≤ w := by unfold w; linarith
      have h₂ : w ≤ v := by unfold w; linarith
      rw [pow_succ, mul_right_comm] at h
      obtain ⟨f,hf,hfz,hfe⟩ := ih u w hu h₁ (h₂.trans hv) (by unfold w; linarith)
      obtain ⟨g,hg,hgz,hge⟩ := ih w v (hu.trans h₁) h₂ hv (by unfold w; linarith)
      refine ⟨_,ha f g hf hg,?_,?_⟩
      · intro x hx
        rw [Pi.add_apply, hfz x (fun h => hx ⟨h.1,h.2.trans h₂⟩),
          hgz x (fun h => hx ⟨h₁.trans_lt h.1,h.2⟩), add_zero]
      intro x hx
      rw [Pi.add_apply]
      rcases le_or_gt x w with hle | hgt
      · rw [hgz x (fun h => (not_le.mpr h.1) hle),add_zero]
        exact hfe x ⟨hx.1,hle⟩
      · rw [hfz x (fun h => (not_le.mpr hgt) h.2),zero_add]
        exact hge x ⟨hgt,hx.2⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((b-a)/δ) (show (1:ℝ) < 2 by norm_num)
  obtain ⟨f,hf,hz,hfe⟩ := recStep n a b le_rfl hab le_rfl ((div_lt_iff₀ hδ).mp hn)
  refine ⟨f,hf,hz,fun x => ?_⟩
  by_cases hx : x ∈ Ioc a b
  · exact hfe x hx
  · simpa [hs x hx,hz x hx] using he.le

end Manin
