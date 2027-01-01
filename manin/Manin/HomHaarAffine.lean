import Manin.HomHaarCombined
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Algebra.Group.MinimalAxioms

/-! A nonunimodular model of (13.4) and (13.5). The stabilizer is the
group of maps x ↦ exp(r) x + b, with point (r,b) and logarithm r. Right
Haar measure is dr db. The group is the product with a plane, and dg is
the image of dr db under inversion, which is left Haar measure, times
area on the plane. The exponent in (13.5) is then −r, and the opposite
sign fails. -/

namespace Manin
open MeasureTheory Function
open scoped ENNReal

/-- The maps x ↦ exp(r) x + b, written as pairs (r,b). -/
def HomHaarAffine : Type := ℝ × ℝ

/-- The point (r,b) of the affine group. -/
def homHaarAff (r b : ℝ) : HomHaarAffine := (r, b)

/-- The logarithm r of the dilation. -/
def homHaarAffLog (x : HomHaarAffine) : ℝ := Prod.fst (α := ℝ) (β := ℝ) x

/-- The translation b. -/
def homHaarAffShift (x : HomHaarAffine) : ℝ := Prod.snd (α := ℝ) (β := ℝ) x

noncomputable instance : Mul HomHaarAffine :=
  ⟨fun x y => homHaarAff (homHaarAffLog x + homHaarAffLog y)
    (homHaarAffShift x + Real.exp (homHaarAffLog x) * homHaarAffShift y)⟩
noncomputable instance : One HomHaarAffine := ⟨homHaarAff 0 0⟩
noncomputable instance : Inv HomHaarAffine :=
  ⟨fun x => homHaarAff (-homHaarAffLog x) (-(Real.exp (-homHaarAffLog x) * homHaarAffShift x))⟩

theorem hom_haar_aff_ext {x y : HomHaarAffine} (h : homHaarAffLog x = homHaarAffLog y)
    (h' : homHaarAffShift x = homHaarAffShift y) : x = y := Prod.ext h h'

@[simp] theorem hom_haar_aff_log_mk (r b : ℝ) : homHaarAffLog (homHaarAff r b) = r := rfl
@[simp] theorem hom_haar_aff_shift_mk (r b : ℝ) : homHaarAffShift (homHaarAff r b) = b := rfl
@[simp] theorem hom_haar_aff_log_mul (x y : HomHaarAffine) :
    homHaarAffLog (x * y) = homHaarAffLog x + homHaarAffLog y := rfl
@[simp] theorem hom_haar_aff_shift_mul (x y : HomHaarAffine) : homHaarAffShift (x * y) =
    homHaarAffShift x + Real.exp (homHaarAffLog x) * homHaarAffShift y := rfl
@[simp] theorem hom_haar_aff_log_one : homHaarAffLog 1 = 0 := rfl
@[simp] theorem hom_haar_aff_shift_one : homHaarAffShift 1 = 0 := rfl
@[simp] theorem hom_haar_aff_log_inv (x : HomHaarAffine) :
    homHaarAffLog x⁻¹ = -homHaarAffLog x := rfl
@[simp] theorem hom_haar_aff_shift_inv (x : HomHaarAffine) :
    homHaarAffShift x⁻¹ = -(Real.exp (-homHaarAffLog x) * homHaarAffShift x) := rfl

noncomputable instance : Group HomHaarAffine :=
  Group.ofLeftAxioms
    (fun x y z => hom_haar_aff_ext (by simp [add_assoc])
      (by simp [Real.exp_add]; ring))
    (fun x => hom_haar_aff_ext (by simp) (by simp))
    (fun x => hom_haar_aff_ext (by simp) (by simp))

instance : TopologicalSpace HomHaarAffine := inferInstanceAs (TopologicalSpace (ℝ × ℝ))
instance : PolishSpace HomHaarAffine := inferInstanceAs (PolishSpace (ℝ × ℝ))
instance : LocallyCompactSpace HomHaarAffine := inferInstanceAs (LocallyCompactSpace (ℝ × ℝ))
instance : MeasurableSpace HomHaarAffine := inferInstanceAs (MeasurableSpace (ℝ × ℝ))
instance : BorelSpace HomHaarAffine := inferInstanceAs (BorelSpace (ℝ × ℝ))

theorem hom_haar_aff_log_continuous : Continuous homHaarAffLog :=
  continuous_fst (X := ℝ) (Y := ℝ)

theorem hom_haar_aff_shift_continuous : Continuous homHaarAffShift :=
  continuous_snd (X := ℝ) (Y := ℝ)

theorem hom_haar_aff_mk_continuous {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => homHaarAff (f x) (g x) :=
  (hf.prodMk hg : Continuous fun x => ((f x, g x) : ℝ × ℝ))

instance : IsTopologicalGroup HomHaarAffine where
  continuous_mul := by
    have h1 := hom_haar_aff_log_continuous
    have h2 := hom_haar_aff_shift_continuous
    exact hom_haar_aff_mk_continuous ((h1.comp continuous_fst).add (h1.comp continuous_snd))
      ((h2.comp continuous_fst).add
        ((Real.continuous_exp.comp (h1.comp continuous_fst)).mul (h2.comp continuous_snd)))
  continuous_inv := by
    have h1 := hom_haar_aff_log_continuous
    have h2 := hom_haar_aff_shift_continuous
    exact hom_haar_aff_mk_continuous h1.neg ((Real.continuous_exp.comp h1.neg).mul h2).neg

/-- The measure dr db. -/
noncomputable def homHaarAffArea : Measure HomHaarAffine :=
  (volume : Measure ℝ).prod (volume : Measure ℝ)

instance : IsFiniteMeasureOnCompacts homHaarAffArea :=
  inferInstanceAs (IsFiniteMeasureOnCompacts ((volume : Measure ℝ).prod (volume : Measure ℝ)))
instance : SigmaFinite homHaarAffArea :=
  inferInstanceAs (SigmaFinite ((volume : Measure ℝ).prod (volume : Measure ℝ)))

theorem hom_haar_aff_area_ne : homHaarAffArea ≠ 0 := by
  have h : (volume : Measure ℝ).prod (volume : Measure ℝ) ≠ 0 := NeZero.ne _
  exact h

/-- The measure dr db is right invariant. -/
instance hom_haar_aff_right : homHaarAffArea.IsMulRightInvariant := by
  refine ⟨fun g => ?_⟩
  have h := (measurePreserving_add_right (volume : Measure ℝ) (homHaarAffLog g)).skew_product
    (μc := (volume : Measure ℝ)) (μd := volume)
    (g := fun r b => b + Real.exp r * homHaarAffShift g)
    (by
      change Measurable fun p : ℝ × ℝ => p.2 + Real.exp p.1 * homHaarAffShift g
      fun_prop)
    (Filter.Eventually.of_forall fun r => map_add_right_eq_self volume _)
  exact h.map_eq

/-- Left Haar measure, the image of dr db under inversion, has density
exp(−r) with respect to dr db. -/
theorem hom_haar_aff_inv : homHaarAffArea.inv =
    homHaarAffArea.withDensity fun x => ENNReal.ofReal (Real.exp (-homHaarAffLog x)) := by
  have hρ : Measurable fun x => ENNReal.ofReal (Real.exp (-homHaarAffLog x)) :=
    hom_haar_aff_log_continuous.measurable.neg.exp.ennreal_ofReal
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hf' : Measurable fun p : ℝ × ℝ => f (homHaarAff p.1 p.2) := hf
  rw [Measure.inv, lintegral_map hf measurable_inv,
    lintegral_withDensity_eq_lintegral_mul _ hρ hf]
  have h1 : ∫⁻ x, f x⁻¹ ∂homHaarAffArea =
      ∫⁻ r : ℝ, ∫⁻ b : ℝ, f (homHaarAff (-r) (-(Real.exp (-r) * b))) :=
    lintegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (fun p => f (homHaarAff p.1 p.2)⁻¹) (hf.comp measurable_inv).aemeasurable
  have h2 : ∫⁻ x, ((fun x => ENNReal.ofReal (Real.exp (-homHaarAffLog x))) * f) x
      ∂homHaarAffArea = ∫⁻ r : ℝ, ∫⁻ b : ℝ, ENNReal.ofReal (Real.exp (-r)) * f (homHaarAff r b) :=
    lintegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (fun p => ENNReal.ofReal (Real.exp (-p.1)) * f (homHaarAff p.1 p.2))
      (hρ.mul hf).aemeasurable
  rw [h1, h2, ← lintegral_neg_eq_self (μ := (volume : Measure ℝ))]
  refine lintegral_congr fun r => ?_
  have hr : Measurable fun b : ℝ => f (homHaarAff r b) :=
    hf'.comp (measurable_const.prodMk measurable_id)
  have hc : -Real.exp r ≠ 0 := neg_ne_zero.mpr (Real.exp_pos r).ne'
  rw [lintegral_const_mul _ hr]
  have h3 := lintegral_map (μ := (volume : Measure ℝ)) hr (measurable_const_mul (-Real.exp r))
  rw [Real.map_volume_mul_left hc, lintegral_smul_measure, smul_eq_mul, abs_inv, abs_neg,
    abs_of_pos (Real.exp_pos r), ← Real.exp_neg] at h3
  rw [h3]
  simp only [neg_neg, neg_mul]

/-- The logarithm as a homomorphism. -/
noncomputable def homHaarAffHom : HomHaarAffine →* Multiplicative ℝ where
  toFun x := Multiplicative.ofAdd (homHaarAffLog x)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem hom_haar_aff_ker (k : homHaarAffHom.ker) : homHaarAffLog k.val = 0 := k.property

/-- The translation by b, as an element of the kernel. -/
noncomputable def homHaarAffAxis : Multiplicative ℝ →* homHaarAffHom.ker where
  toFun b := ⟨homHaarAff 0 b.toAdd, rfl⟩
  map_one' := rfl
  map_mul' b b' := Subtype.ext (hom_haar_aff_ext (by simp) (by simp))

/-- The translation part on the kernel. -/
def homHaarAffSnd (k : homHaarAffHom.ker) : ℝ := homHaarAffShift k.val

theorem hom_haar_aff_snd_mul (k k' : homHaarAffHom.ker) :
    homHaarAffSnd (k * k') = homHaarAffSnd k + homHaarAffSnd k' := by
  change homHaarAffShift (k.val * k'.val) = _
  rw [hom_haar_aff_shift_mul, hom_haar_aff_ker, Real.exp_zero, one_mul]
  rfl

theorem hom_haar_aff_snd_axis (b : ℝ) :
    homHaarAffSnd (homHaarAffAxis (Multiplicative.ofAdd b)) = b := rfl

theorem hom_haar_aff_axis_snd (k : homHaarAffHom.ker) :
    homHaarAffAxis (Multiplicative.ofAdd (homHaarAffSnd k)) = k :=
  Subtype.ext (hom_haar_aff_ext (hom_haar_aff_ker k).symm rfl)

theorem hom_haar_aff_snd_zpow (n : ℤ) :
    homHaarAffSnd (homHaarAffAxis (Multiplicative.ofAdd 1) ^ n) = n := by
  rw [← map_zpow, ← ofAdd_zsmul, hom_haar_aff_snd_axis, zsmul_eq_mul, mul_one]

theorem hom_haar_aff_snd_continuous : Continuous homHaarAffSnd :=
  hom_haar_aff_shift_continuous.comp continuous_subtype_val

theorem hom_haar_aff_axis_continuous :
    Continuous fun b : ℝ => homHaarAffAxis (Multiplicative.ofAdd b) :=
  (hom_haar_aff_mk_continuous continuous_const continuous_id).subtype_mk _

instance : BorelSpace homHaarAffHom.ker :=
  Subtype.borelSpace (homHaarAffHom.ker : Set HomHaarAffine)

/-- The integer translations. -/
noncomputable def homHaarAffLattice : Subgroup homHaarAffHom.ker :=
  Subgroup.zpowers (homHaarAffAxis (Multiplicative.ofAdd 1))

/-- The translations by b in [0,1). -/
def homHaarAffInterval : Set homHaarAffHom.ker := homHaarAffSnd ⁻¹' Set.Ico 0 1

/-- The measure db on the translations. -/
noncomputable def homHaarAffLength : Measure homHaarAffHom.ker :=
  (volume : Measure ℝ).map fun b => homHaarAffAxis (Multiplicative.ofAdd b)

theorem hom_haar_aff_interval : MeasurableSet homHaarAffInterval :=
  hom_haar_aff_snd_continuous.measurable measurableSet_Ico

theorem hom_haar_aff_length : homHaarAffLength homHaarAffInterval = 1 := by
  rw [homHaarAffLength, Measure.map_apply hom_haar_aff_axis_continuous.measurable
    hom_haar_aff_interval]
  change volume (Set.Ico (0 : ℝ) 1) = 1
  rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_one]

theorem hom_haar_aff_normalized : HomHaarNormalized homHaarAffHom volume homHaarAffArea
    (fun r => homHaarAff r 0) homHaarAffLength := by
  have hk := hom_haar_aff_axis_continuous.measurable
  refine ⟨⟨fun C hC => ?_⟩, ⟨fun k => ?_⟩, ?_⟩
  · rw [homHaarAffLength, Measure.map_apply hk hC.measurableSet]
    refine lt_of_le_of_lt (measure_mono ?_)
      (hC.image hom_haar_aff_snd_continuous).measure_lt_top
    intro b hb
    exact ⟨_, hb, hom_haar_aff_snd_axis b⟩
  · have hm : Measurable fun k' : homHaarAffHom.ker => k' * k := (continuous_mul_right k).measurable
    rw [homHaarAffLength, Measure.map_map hm hk]
    conv_rhs => rw [← map_add_right_eq_self (volume : Measure ℝ) (homHaarAffSnd k),
      Measure.map_map hk (measurable_add_const _)]
    congr 1
    funext b
    change homHaarAffAxis (Multiplicative.ofAdd b) * k =
      homHaarAffAxis (Multiplicative.ofAdd (b + homHaarAffSnd k))
    rw [← hom_haar_aff_axis_snd (_ * k), hom_haar_aff_snd_mul, hom_haar_aff_snd_axis]
  · have hm : Measurable fun x : ℝ × homHaarAffHom.ker => x.2.val * homHaarAff x.1 0 :=
      (measurable_subtype_coe.comp measurable_snd).mul
        ((hom_haar_aff_mk_continuous continuous_id continuous_const).measurable.comp
          measurable_fst)
    have hp := Measure.map_prod_map (volume : Measure ℝ) (volume : Measure ℝ) measurable_id hk
    rw [Measure.map_id] at hp
    rw [homHaarMeasure, homHaarAffLength, hp, Measure.map_map hm (measurable_id.prodMap hk)]
    have hid : ((fun x : ℝ × homHaarAffHom.ker => x.2.val * homHaarAff x.1 0) ∘
        Prod.map id fun b => homHaarAffAxis (Multiplicative.ofAdd b)) =
          (id : ℝ × ℝ → ℝ × ℝ) := by
      funext x
      refine Prod.ext (zero_add x.1) ?_
      change x.2 + Real.exp 0 * 0 = x.2
      rw [mul_zero, add_zero]
    rw [hid]
    exact Measure.map_id.symm

theorem hom_haar_aff_domain (μ : Measure homHaarAffHom.ker) :
    IsFundamentalDomain homHaarAffLattice homHaarAffInterval μ := by
  refine IsFundamentalDomain.mk' hom_haar_aff_interval.nullMeasurableSet fun k => ?_
  let u := homHaarAffAxis (Multiplicative.ofAdd 1)
  have hs : ∀ n : ℤ, homHaarAffSnd (u ^ n * k) = n + homHaarAffSnd k := fun n => by
    rw [hom_haar_aff_snd_mul, hom_haar_aff_snd_zpow]
  refine ⟨⟨u ^ (-⌊homHaarAffSnd k⌋), ⟨_, rfl⟩⟩, ?_, ?_⟩
  · change homHaarAffSnd (u ^ (-⌊homHaarAffSnd k⌋) * k) ∈ Set.Ico 0 1
    rw [hs, Int.cast_neg]
    exact ⟨by linarith [Int.floor_le (homHaarAffSnd k)],
      by linarith [Int.lt_floor_add_one (homHaarAffSnd k)]⟩
  · rintro ⟨_, n, rfl⟩ hn
    change homHaarAffSnd (u ^ n * k) ∈ Set.Ico 0 1 at hn
    rw [hs] at hn
    have h1 : ⌊homHaarAffSnd k⌋ = -n := by
      rw [Int.floor_eq_iff, Int.cast_neg]
      exact ⟨by linarith [hn.1], by linarith [hn.2]⟩
    apply Subtype.ext
    change u ^ n = u ^ (-⌊homHaarAffSnd k⌋)
    rw [h1, neg_neg]

/-- Left Haar measure on the affine group times area on the plane. -/
noncomputable def homHaarAffModel : Measure (HomHaarAffine × HomHaarPlane) :=
  homHaarAffArea.inv.prod homHaarArea

/-- The measure dg is invariant under left translation by the stabilizer. -/
theorem hom_haar_aff_left (x : HomHaarAffine) :
    homHaarAffModel.map (fun g => MonoidHom.inl HomHaarAffine HomHaarPlane x * g) =
      homHaarAffModel := by
  have h := Measure.map_prod_map homHaarAffArea.inv homHaarArea (measurable_const_mul x)
    measurable_id
  rw [map_mul_left_eq_self, Measure.map_id] at h
  conv_rhs => rw [homHaarAffModel, h]
  rw [homHaarAffModel]
  congr 1
  funext g
  exact Prod.ext rfl (one_mul g.2)

/-- (13.5) in the model, with exponent h(g) = −L. -/
theorem hom_haar_aff_density : HomHaarDensity (MonoidHom.inl HomHaarAffine HomHaarPlane)
    (MonoidHom.inr HomHaarAffine HomHaarPlane) homHaarArea homHaarAffArea
    (fun g => -homHaarAffLog g.1) homHaarAffModel := by
  have hρ : Measurable fun x => ENNReal.ofReal (Real.exp (-homHaarAffLog x)) :=
    hom_haar_aff_log_continuous.measurable.neg.exp.ennreal_ofReal
  have h1 : (fun p : HomHaarPlane × HomHaarAffine => MonoidHom.inl HomHaarAffine HomHaarPlane p.2 *
      MonoidHom.inr HomHaarAffine HomHaarPlane p.1) = Prod.swap := by
    funext p
    exact Prod.ext (mul_one p.2) (one_mul p.1)
  haveI : SFinite (homHaarAffArea.withDensity
      fun x => ENNReal.ofReal (Real.exp (-homHaarAffLog x))) := inferInstance
  rw [HomHaarDensity, h1, Measure.prod_swap, homHaarAffModel, hom_haar_aff_inv,
    prod_withDensity_left hρ]

/-- The coordinates on the group of the model. -/
noncomputable def homHaarAffEquiv : HomHaarPlane × HomHaarAffine ≃ᵐ HomHaarAffine × HomHaarPlane :=
  MeasurableEquiv.prodComm

theorem hom_haar_aff_equiv (p : HomHaarPlane × HomHaarAffine) : homHaarAffEquiv p =
    MonoidHom.inl HomHaarAffine HomHaarPlane p.2 * MonoidHom.inr HomHaarAffine HomHaarPlane p.1 :=
  Prod.ext (mul_one p.2).symm (one_mul p.1).symm

theorem hom_haar_plane_area_ne : homHaarArea ≠ 0 := by
  have h : (volume : Measure (ℝ × ℝ)) ≠ 0 := NeZero.ne _
  exact h

/-- The pushforward of the right Haar measure dr db under left
translation by x is exp(−L(x)) dr db. -/
theorem hom_haar_aff_modulus (x : HomHaarAffine) :
    homHaarAffArea.map (fun k => x * k) =
      ENNReal.ofReal (Real.exp (-homHaarAffLog x)) • homHaarAffArea :=
  hom_haar_modulus (MonoidHom.inl HomHaarAffine HomHaarPlane) homHaarAffEquiv hom_haar_aff_equiv
    homHaarArea hom_haar_plane_area_ne
    (hom_haar_aff_log_continuous.measurable.comp measurable_fst).neg homHaarAffArea
    hom_haar_aff_density x (hom_haar_aff_left x) fun _ => neg_add_rev _ _

/-- The stabilizer is not unimodular. -/
theorem hom_haar_aff_not_left : ¬ homHaarAffArea.IsMulLeftInvariant := by
  intro hl
  have h1 := hom_haar_aff_modulus (homHaarAff 1 0)
  rw [map_mul_left_eq_self] at h1
  obtain ⟨S, h0, h2⟩ := hom_haar_finite_set homHaarAffArea hom_haar_aff_area_ne
  have h3 := congrArg (fun μ : Measure HomHaarAffine => μ S) h1
  simp only [Measure.smul_apply, smul_eq_mul, hom_haar_aff_log_mk] at h3
  have h4 := (ENNReal.mul_left_inj h0 h2).mp ((one_mul _).trans h3)
  rw [eq_comm, ENNReal.ofReal_eq_one, Real.exp_eq_one_iff] at h4
  norm_num at h4

/-- With the opposite sign in the exponent (13.5) is false. -/
theorem hom_haar_aff_opposite : ¬ HomHaarDensity (MonoidHom.inl HomHaarAffine HomHaarPlane)
    (MonoidHom.inr HomHaarAffine HomHaarPlane) homHaarArea homHaarAffArea
    (fun g => homHaarAffLog g.1) homHaarAffModel := by
  intro hd
  have h1 := hom_haar_modulus (MonoidHom.inl HomHaarAffine HomHaarPlane) homHaarAffEquiv
    hom_haar_aff_equiv homHaarArea hom_haar_plane_area_ne
    (hom_haar_aff_log_continuous.measurable.comp measurable_fst) homHaarAffArea hd
    (homHaarAff 1 0) (hom_haar_aff_left _) (ℓ := 1) fun g => add_comm _ _
  rw [hom_haar_aff_modulus] at h1
  obtain ⟨S, h0, h2⟩ := hom_haar_finite_set homHaarAffArea hom_haar_aff_area_ne
  have h3 := congrArg (fun μ : Measure HomHaarAffine => μ S) h1
  simp only [Measure.smul_apply, smul_eq_mul, hom_haar_aff_log_mk] at h3
  have h4 := (ENNReal.mul_left_inj h0 h2).mp h3
  rw [ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le, Real.exp_eq_exp] at h4
  norm_num at h4

/-- All hypotheses of hom_haar_combined_nonneg hold in the model, and
(13.4) has τ = 1. Here both the height coordinate and the exponent are
−L, and the exponent changes under the stabilizer. -/
theorem hom_haar_affine_model :
    homHaarKernel homHaarAffHom volume homHaarAffArea (fun r => homHaarAff r 0)
      homHaarAffInterval = 1 ∧
    ∃ F, IsFundamentalDomain (homHaarRational (MonoidHom.inl HomHaarAffine HomHaarPlane)
        homHaarAffHom homHaarAffLattice) F homHaarAffModel ∧
      ∀ {Φ : HomHaarPlane × ℝ → ℝ≥0∞} {Ψ : HomHaarAffine × HomHaarPlane → ℝ≥0∞},
        Measurable Φ → Measurable Ψ →
        (∀ γ ∈ homHaarAffLattice, ∀ g,
          Ψ (MonoidHom.inl HomHaarAffine HomHaarPlane γ.val * g) = Ψ g) →
        ∫⁻ g in F, Φ (g.2, -homHaarAffLog g.1) *
            ENNReal.ofReal (Real.exp (- -homHaarAffLog g.1)) * Ψ g ∂homHaarAffModel =
          ∫⁻ u, ∫⁻ r, Φ (u, r) * homLPeriod (MonoidHom.inl HomHaarAffine HomHaarPlane)
            homHaarAffHom (homHaarLaw homHaarAffLength homHaarAffInterval) id Ψ
              (homHaarAff (-r) 0, u) ∂volume ∂homHaarArea := by
  let ι := MonoidHom.inl HomHaarAffine HomHaarPlane
  let σ := MonoidHom.inr HomHaarAffine HomHaarPlane
  have hι : Injective ι := fun x x' h => congrArg Prod.fst h
  have hιm : Measurable ι := measurable_id.prodMk measurable_const
  have hσm : Measurable σ := measurable_const.prodMk measurable_id
  have hL : Continuous fun x => (homHaarAffHom x).toAdd := hom_haar_aff_log_continuous
  have ht : Measurable fun r => homHaarAff r 0 :=
    (hom_haar_aff_mk_continuous continuous_id continuous_const).measurable
  have hLt : ∀ r, (homHaarAffHom (homHaarAff r 0)).toAdd = r := fun _ => rfl
  have hy : ∀ g g' : HomHaarAffine × HomHaarPlane, g'.2 = g.2 ↔ ∃ h, ι h * g = g' := by
    intro g g'
    constructor
    · intro h
      exact ⟨g'.1 * g.1⁻¹, Prod.ext (inv_mul_cancel_right _ _) ((one_mul _).trans h.symm)⟩
    · rintro ⟨h, rfl⟩
      exact one_mul _
  have hσ : ∀ u, (σ u).2 = u := fun _ => rfl
  have hh : Measurable fun g : HomHaarAffine × HomHaarPlane => -homHaarAffLog g.1 :=
    (hom_haar_aff_log_continuous.measurable.comp measurable_fst).neg
  have has : ∀ h (g : HomHaarAffine × HomHaarPlane),
      -homHaarAffLog (ι h * g).1 = -homHaarAffLog g.1 - (homHaarAffHom h).toAdd := by
    intro h g
    change -(homHaarAffLog h + homHaarAffLog g.1) = -homHaarAffLog g.1 - homHaarAffLog h
    ring
  have hhΓ : ∀ γ ∈ homHaarAffLattice, ∀ g : HomHaarAffine × HomHaarPlane,
      -homHaarAffLog (ι γ.val * g).1 = -homHaarAffLog g.1 := by
    intro γ _ g
    rw [has, show (homHaarAffHom γ.val).toAdd = 0 from hom_haar_aff_ker γ, sub_zero]
  haveI : Countable homHaarAffLattice := by
    refine Surjective.countable (f := fun n : ℤ =>
      (⟨homHaarAffAxis (Multiplicative.ofAdd 1) ^ n, ⟨n, rfl⟩⟩ : homHaarAffLattice)) ?_
    rintro ⟨_, n, rfl⟩
    exact ⟨n, rfl⟩
  have hK : homHaarKernel homHaarAffHom volume homHaarAffArea (fun r => homHaarAff r 0) =
      homHaarAffLength :=
    hom_haar_kernel_eq hL ht hLt (NeZero.ne _) hom_haar_aff_area_ne hom_haar_aff_normalized
  have hD := hom_haar_aff_domain
    (homHaarKernel homHaarAffHom volume homHaarAffArea fun r => homHaarAff r 0)
  have hτ : homHaarKernel homHaarAffHom volume homHaarAffArea (fun r => homHaarAff r 0)
      homHaarAffInterval = 1 := by
    rw [hK, hom_haar_aff_length]
  obtain ⟨F, hF⟩ := hom_haar_combined_domain ι hι hιm homHaarAffHom hL homHaarAffLattice hy hσm hσ
    ht hLt homHaarArea volume homHaarAffArea hom_haar_aff_area_ne hD hom_haar_aff_density
  refine ⟨hτ, F, hF, fun {Φ Ψ} hΦ hΨm hΨ => ?_⟩
  have h := hom_haar_combined_nonneg ι hι hιm homHaarAffHom hL homHaarAffLattice hy hσm hσ ht hLt
    homHaarArea volume homHaarAffArea hom_haar_aff_area_ne hom_haar_aff_interval hD
    (hτ.trans_ne ENNReal.one_ne_top) hh has hh hhΓ hom_haar_aff_density
    (fun γ _ => hom_haar_aff_left γ.val) hF (lift := fun u r => (homHaarAff (-r) 0, u))
    (fun u r => ⟨rfl, neg_neg r⟩) hΦ hΨm hΨ
  rw [hτ, one_mul, hK] at h
  exact h

end Manin
