import HilbertUnfold

/-! §25. Simultaneously unfold all open orbits. For WW the translation
group is F × F, the orbit index is Fˣ and A is the adelic plane.
The L¹ majorant is on the unfolded plane. -/
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
open scoped ENNReal
variable {G A B : Type*} [AddGroup G] [MeasurableSpace G] [Countable G]
  [AddAction G A] [MeasurableSpace A] [MeasurableVAdd G A]
  {μ : Measure A} [VAddInvariantMeasure G A μ] {s : Set A} [Countable B]

theorem unfold_orbits (h : IsAddFundamentalDomain G s μ) (f : B → A → ℂ)
    (hf : ∀ b, Integrable (f b) μ) (hs : Summable fun b => ∫ x, ‖f b x‖ ∂μ) :
    (∫ x in s, ∑' p : B × G, f p.1 (p.2 +ᵥ x) ∂μ) = ∑' b, ∫ x, f b x ∂μ := by
  let u := fun p : B × G => fun x => f p.1 (p.2 +ᵥ x)
  have hi (p : B × G) : Integrable (u p) (μ.restrict s) :=
    (((measurePreserving_vadd p.2 μ).integrable_comp
      (hf p.1).aestronglyMeasurable).mpr (hf p.1)).integrableOn
  have ha : Summable (fun p => ∫ x in s, ‖u p x‖ ∂μ) := by
    refine (summable_prod_of_nonneg (fun p => integral_nonneg fun _ => norm_nonneg _)).mpr ⟨?_,?_⟩
    · intro b
      have ht : Summable (fun g : G => (∫⁻ x in s, ‖f b (g +ᵥ x)‖ₑ ∂μ).toReal) :=
        ENNReal.summable_toReal (by
          rw [← h.lintegral_eq_tsum'' (fun x => ‖f b x‖ₑ)]
          exact (hf b).hasFiniteIntegral.ne)
      exact ht.congr (fun g => (integral_norm_eq_lintegral_enorm
        (hi (b,g)).aestronglyMeasurable).symm)
    · exact hs.congr fun b => h.integral_eq_tsum'' _ (hf b).norm
  have hu : Summable (fun p => ∫ x in s, u p x ∂μ) :=
    Summable.of_norm_bounded _ ha (fun p => norm_integral_le_integral_norm _)
  exact (integral_tsum_of_summable_integral_norm hi ha).symm.trans
    (hu.tsum_prod.trans (tsum_congr fun b => (h.integral_eq_tsum'' _ (hf b)).symm))

theorem global_twist (h : IsAddFundamentalDomain G s μ) (χ : A → ℂ)
    (hc : ∀ (g : G) x, χ (g +ᵥ x) = χ x) (f : B → A → ℂ)
    (hf : ∀ b, Integrable (fun x => χ x * f b x) μ)
    (hs : Summable fun b => ∫ x, ‖χ x * f b x‖ ∂μ) :
    (∫ x in s, χ x * ∑' p : B × G, f p.1 (p.2 +ᵥ x) ∂μ) =
    ∑' b, ∫ x, χ x * f b x ∂μ := by
  simpa only [hc,tsum_mul_left] using unfold_orbits h (fun b x => χ x * f b x) hf hs

theorem kill_frequency {Q : Type*} [AddGroup Q] [MeasurableSpace Q] [MeasurableAdd Q]
    (ν : Measure Q) [ν.IsAddLeftInvariant] (χ : Q → ℂ)
    (hχ : ∀ a x, χ (a+x) = χ a * χ x) (ha : ∃ a, χ a ≠ 1) :
    (∫ x, χ x ∂ν) = 0 := by
  obtain ⟨a,ha⟩ := ha
  have h := integral_add_left_eq_self (μ := ν) χ a
  simp_rw [hχ,integral_const_mul] at h
  exact (mul_eq_zero.mp (show (χ a - 1)*(∫ x, χ x ∂ν) = 0 by
    rw [sub_mul,h,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr ha)

end QuadraticTwists.Hilbert.Hecke
