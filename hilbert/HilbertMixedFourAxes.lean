import HilbertRealSeparated
import HilbertFiniteSeparated

/-! §25, v1 lines 5673–5766. In the projected integral the multiplicative
coordinates come first. The standard box mass scales the additive measure
once, before the coordinates are paired. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory MeasurableSpace
open scoped ENNReal

def mixedAxesEquiv {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] :
    ((A × B) × (C × D)) ≃ᵐ ((A × C) × (B × D)) where
  toFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  invFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := ((measurable_fst.fst.prodMk measurable_snd.fst).prodMk (measurable_fst.snd.prodMk measurable_snd.snd))
  measurable_invFun := ((measurable_fst.fst.prodMk measurable_snd.fst).prodMk (measurable_fst.snd.prodMk measurable_snd.snd))

theorem mixed_axes_preserving {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (a : Measure A) (b : Measure B)
    (c : Measure C) (d : Measure D) [SigmaFinite a] [SigmaFinite b]
    [SigmaFinite c] [SigmaFinite d] :
    MeasurePreserving mixedAxesEquiv ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  refine ⟨mixedAxesEquiv.measurable, (Measure.prod_eq_generateFrom generateFrom_prod
    generateFrom_prod isPiSystem_prod isPiSystem_prod
    (a.toFiniteSpanningSetsIn.prod c.toFiniteSpanningSetsIn)
    (b.toFiniteSpanningSetsIn.prod d.toFiniteSpanningSetsIn) ?_).symm⟩
  rintro _ ⟨s,hs,t,ht,rfl⟩ _ ⟨u,hu,v,hv,rfl⟩
  rw [MeasurableEquiv.map_apply, show mixedAxesEquiv ⁻¹' ((s ×ˢ t) ×ˢ (u ×ˢ v)) =
    (s ×ˢ u) ×ˢ (t ×ˢ v) by ext p; simp [mixedAxesEquiv, and_assoc, and_left_comm, and_comm]]
  simp only [Measure.prod_prod]
  ac_rfl

theorem mixed_axes_scale {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (a : Measure A) (b : Measure B) [SigmaFinite a] [SigmaFinite b]
    (c : ℝ≥0∞) : a.prod (c • b) = c • a.prod b := by
  ext1 s hs
  rw [Measure.prod_apply hs, Measure.smul_apply, Measure.prod_apply hs, smul_eq_mul,
    ← lintegral_const_mul _ (measurable_measure_prodMk_left hs)]
  rfl

theorem mixed_axes_integral {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (a : Measure A) (b : Measure B)
    (d : Measure C) (e : Measure D) [SigmaFinite a] [SigmaFinite b]
    [SigmaFinite d] [SigmaFinite e] (c : ℝ≥0∞) (hc : c ≠ ∞)
    (f : A × C → ℂ) (g : B × D → ℂ) (hf : Integrable f (a.prod d))
    (hg : Integrable g (b.prod e)) :
    let μ := (a.prod b).prod (c • d.prod e)
    let F := fun p : (A × B) × (C × D) => f (p.1.1,p.2.1) * g (p.1.2,p.2.2)
    Integrable F μ ∧
    (∫ p, F p ∂μ) = c.toReal • ((∫ x, f x ∂a.prod d) * ∫ y, g y ∂b.prod e) ∧
    (∫ p, ‖F p‖ ∂μ) = c.toReal • ((∫ x, ‖f x‖ ∂a.prod d) * ∫ y, ‖g y‖ ∂b.prod e) := by
  rw [mixed_axes_scale]
  intro μ F
  have hp := mixed_axes_preserving a b d e
  let H := fun p : (A × C) × (B × D) => f p.1 * g p.2
  refine ⟨((hp.integrable_comp_emb mixedAxesEquiv.measurableEmbedding (g := H)).mpr
    (hf.mul_prod hg)).smul_measure hc, ?_, ?_⟩
  · unfold μ
    rw [integral_smul_measure]
    exact congrArg (c.toReal • ·) ((hp.integral_comp' H).trans (integral_prod_mul f g))
  unfold μ
  rw [integral_smul_measure]
  have h := hp.integral_comp' (fun p => ‖H p‖)
  simp only [H,norm_mul] at h
  simp only [F,norm_mul]
  exact congrArg (c.toReal • ·) (h.trans (integral_prod_mul (fun x => ‖f x‖) (fun y => ‖g y‖)))

theorem mixed_four_axes {ι κ : Type} [Fintype ι] [Fintype κ] (K : ι → Type)
    [∀ i, GroupWithZero (K i)] [∀ i, MeasurableSpace (K i)] [∀ i, MeasurableSingletonClass (K i)]
    (ν : ∀ i, Measure (K i)ˣ) (η : ∀ i, Measure (K i))
    [∀ i, SigmaFinite (ν i)] [∀ i, SigmaFinite (η i)]
    (ρ : Measure ℝˣ) [ρ.IsHaarMeasure]
    (hρ : ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (c : ℝ≥0∞) (hc : c ≠ ∞)
    (f : (∀ i, K i × K i) → ℂ) (g : κ → ℝ × ℝ → ℂ)
    (hf : Integrable f (Measure.pi fun i => (((ν i).map Units.val).restrict {0}ᶜ).prod (η i)))
    (hg : ∀ j, Integrable (g j)
      ((volume.withDensity (fun z : ℝ => ENNReal.ofReal (|z|⁻¹))).prod volume)) :
    let μ := ((Measure.pi ν).prod (Measure.pi fun _ : κ => ρ)).prod
      (c • (Measure.pi η).prod (volume : Measure (κ → ℝ)))
    let M := Measure.pi fun i => (((ν i).map Units.val).restrict {0}ᶜ).prod (η i)
    let R := (volume.withDensity (fun z : ℝ => ENNReal.ofReal (|z|⁻¹))).prod (volume : Measure ℝ)
    let F := fun p : ((∀ i, (K i)ˣ) × (κ → ℝˣ)) × ((∀ i, K i) × (κ → ℝ)) =>
      f (mixedFinitePair K (p.1.1,p.2.1)) * ∏ j, g j ((p.1.2 j).val,p.2.2 j)
    Integrable F μ ∧
    (∫ p, F p ∂μ) = c.toReal • ((∫ x, f x ∂M) * ∏ j, ∫ y, g j y ∂R) ∧
    (∫ p, ‖F p‖ ∂μ) = c.toReal • ((∫ x, ‖f x‖ ∂M) * ∏ j, ∫ y, ‖g j y‖ ∂R) := by
  letI : SigmaFinite ρ := by rw [mixed_real_unit_window_unique ρ hρ]; exact mixed_real_units_sigma_finite
  obtain ⟨fi,fv,fn⟩ := mixed_finite_separated K ν η f
  obtain ⟨gi,gn,gv⟩ := mixed_real_separated ρ hρ g hg
  obtain ⟨hi,hv,hn⟩ := mixed_axes_integral (Measure.pi ν) (Measure.pi fun _ : κ => ρ)
    (Measure.pi η) (volume : Measure (κ → ℝ)) c hc (f ∘ mixedFinitePair K)
    (fun p => ∏ j, g j ((p.1 j).val,p.2 j)) (fi.mpr hf) gi
  exact ⟨hi,hv.trans (congrArg (c.toReal • ·) (congrArg₂ (· * ·) fv gv)),
    hn.trans (congrArg (c.toReal • ·) (congrArg₂ (· * ·) fn gn))⟩

end QuadraticTwists.Hilbert.Hecke
