import HilbertHarmonicConstantHol
import HilbertHarmonicPolarAction

/-! §24, v1 lines 5518–5519. From growth at a selected archimedean
coordinate to vanishing of the actual constant term everywhere.
An unrestricted rotation includes the missing edge of the open chart.
The negative component is obtained by a reflection on the left. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Real
open scoped Classical
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

theorem harmonic_constant_positive (a : RealMatˣ) (ha : 0 < a.val.det) :
    ∃ (s : ℂ) (β : ℝ), s ∈ harmonicUpper ∧ harmonicPatchMap (s,β) = realClass a := by
  apply (harmonic_patch_rotate_iff _).mp
  by_cases h : a.val 1 1 = 0
  · have hn : a.val 1 0 ≠ 0 := by
      intro e
      simp [Matrix.det_fin_two,h,e] at ha
    refine ⟨π/2,a * klRotation (π/2),⟨?_,?_⟩,map_mul _ _ _⟩
    · rw [Units.val_mul,Matrix.det_mul,show (klRotation (π/2)).val.det = 1 from klRotation_det _,mul_one]
      exact ha
    change (a.val * klRotationMat (π/2)) 1 1 ≠ 0
    simpa [Matrix.mul_apply,Fin.sum_univ_two,klRotationMat] using hn
  have e : klRotation 0 = 1 := by
    apply Units.ext
    change klRotationMat 0 = (1 : RealMat)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [klRotationMat]
  exact ⟨0,a,⟨ha,h⟩,by rw [e,map_one,mul_one]⟩

theorem harmonic_flip_square : realClass realFlip * realClass realFlip = 1 := by
  rw [← map_mul]
  have hh : realFlip * realFlip = 1 := by
    apply Units.ext
    change !![(-1:ℝ),0;0,1] * !![(-1:ℝ),0;0,1] = (1 : RealMat)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  rw [hh,map_one]

theorem harmonic_constant_nak (g : RealPGL) :
    ∃ (δ : RealPGL) (s : ℂ) (β : ℝ), (δ = 1 ∨ δ = realClass realFlip) ∧
      s ∈ harmonicUpper ∧ g = δ * harmonicPatchMap (s,β) := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective g
  rcases lt_or_gt_of_ne (real_det_ne a) with h | h
  · obtain ⟨s,β,hs,e⟩ := harmonic_constant_positive (realFlip*a) (by rw [flip_det]; exact neg_pos.mpr h)
    refine ⟨realClass realFlip,s,β,Or.inr rfl,hs,?_⟩
    rw [e,map_mul,← mul_assoc,harmonic_flip_square,one_mul]
    rfl
  obtain ⟨s,β,hs,e⟩ := harmonic_constant_positive a h
  exact ⟨1,s,β,Or.inl rfl,hs,by rw [one_mul,e]; rfl⟩

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper hHaar adelicMeas adelicBorel fieldMeas addA
  axisAction axisConst axisMeas axisInv
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "ι" => algebraMap F A
local notation "G" => TraceGroup F
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL F))

variable (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    {S : Set (AdeleRing (𝓞 F) F)} (hs : IsAddFundamentalDomain F S ξ)
    (vol : (ξ.restrict S).real Set.univ = 1)
    (n : InfinitePlace F → ℕ) (φ : TraceQuotient F → ℂ) (hφ : Continuous φ)
    (hp : harmonicArchPoint n φ) (j : InfinitePlace F)

local notation "D" => (fun s : ℂ => ((1,Pi.mulSingle (f:=fun _ : InfinitePlace F => RealPGL) j (harmonicAffine s)⁻¹) : TraceGroup F))
local notation "K" => (fun β : ℝ => ((1,Pi.mulSingle (f:=fun _ : InfinitePlace F => RealPGL) j (realClass (klRotation β))) : TraceGroup F))

omit [Countable F] [ξ.IsAddHaarMeasure] [ξ.Regular] in
include hp in
theorem harmonic_constant_rotate (g : G) (β : ℝ) :
    ttConstantTerm ξ φ S (g * K β) = Complex.exp (β*Complex.I)^(n j+1) * ttConstantTerm ξ φ S g := by
  rw [ttConstantTerm,ttConstantTerm,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simpa only [quotientRight_project,mul_assoc] using (hp j (q (axisUnipotent x * g))).1 β

omit [Countable F] [IsTotallyReal F] in
theorem harmonic_constant_decompose (g : G) :
    ∃ (b : G) (s : ℂ) (β : ℝ), (b.2 j = 1 ∨ b.2 j = realClass realFlip) ∧
      s ∈ harmonicUpper ∧ g = b * D s * K β := by
  obtain ⟨δ,s,β,hd,hu,e⟩ := harmonic_constant_nak (g.2 j)
  let b : G := (g.1,Function.update g.2 j δ)
  refine ⟨b,s,β,by simpa only [b,Function.update_self] using hd,hu,?_⟩
  apply Prod.ext
  · change g.1 = g.1 * 1 * 1
    rw [mul_one,mul_one]
  funext k
  change g.2 k = Function.update g.2 j δ k * Pi.mulSingle (f:=fun _ : InfinitePlace F => RealPGL) j (harmonicAffine s)⁻¹ k *
    Pi.mulSingle (f:=fun _ : InfinitePlace F => RealPGL) j (realClass (klRotation β)) k
  by_cases h : k = j
  · subst k
    rw [Function.update_self,Pi.mulSingle_eq_same,Pi.mulSingle_eq_same,mul_assoc]
    exact e
  simp [Function.update_of_ne h,Pi.mulSingle_eq_of_ne h]

include hs vol hφ hp in
theorem harmonic_constant_all
    (shift : ∀ b : G, b.2 j = 1 ∨ b.2 j = realClass realFlip →
      ∀ s ∈ harmonicUpper, ∀ x : ℝ, ttConstantTerm ξ φ S (b * D (s+x)) =
        ttConstantTerm ξ φ S (b * D s))
    (bound : ∀ b : G, b.2 j = 1 ∨ b.2 j = realClass realFlip →
      ∃ d : ℕ, d < n j+1 ∧ ∃ C : ℝ, ∀ᶠ u : ℝ in atTop,
        ‖ttConstantTerm ξ φ S (b * D (((u^2-1:ℝ):ℂ)*Complex.I))‖ ≤ C * u^d)
    (g : G) : ttConstantTerm ξ φ S g = 0 := by
  obtain ⟨b,s,β,hb,hu,rfl⟩ := harmonic_constant_decompose j g
  obtain ⟨d,hd,C,hC⟩ := bound b hb
  have he := harmonic_constant_vanish ξ hs vol n φ hφ hp j b (shift b hb) d hd C hC
  rw [harmonic_constant_rotate ξ n φ hp j,harmonic_constant_growth ξ hs vol n φ hφ hp j b
    (shift b hb) hu,he,mul_zero,mul_zero]

local notation "δ" => mellinRepresentative (Units.map (RingHom.toMonoidHom ι) (-1 : Fˣ))

omit [Countable F] in
theorem harmonic_constant_sign : (δ).2 j = realClass realFlip := by
  let a := Units.map (RingHom.toMonoidHom ι) (-1 : Fˣ)
  have he : (mellinRealUnit j a).val = -1 := by
    change realAxisCoord j (ι (-1)) = -1
    rw [map_neg,map_one,map_neg,map_one]
  change realClass (mellinUnit (mellinRealUnit j a)) = _
  apply congrArg realClass
  apply Units.ext
  change (!![(mellinRealUnit j a).val,0;0,1] : RealMat) = !![-1,0;0,1]
  rw [he]

omit [ξ.Regular] in
include hs in
theorem harmonic_constant_rational_flip (g : G) :
    ttConstantTerm ξ φ S (δ * g) = ttConstantTerm ξ φ S g := by
  let e := MeasurableEquiv.neg A
  have hp' : MeasurePreserving e ξ ξ := by
    refine ⟨e.measurable,?_⟩
    let r := Units.map (RingHom.toMonoidHom ι)
    have h := tt_adelic_dilation (r (-1 : Fˣ)⁻¹) ξ
    rw [mellinNorm_rational,ENNReal.ofReal_one,one_smul,map_inv,inv_inv] at h
    have he : (e : A → A) = fun x => x * (r (-1 : Fˣ)).val := by
      funext x
      change -x = x * ι (-1)
      rw [map_neg,map_one,mul_neg_one]
    rw [he]
    exact h
  have ht : IsAddFundamentalDomain F (e ⁻¹' S) ξ := by
    refine hs.preimage_of_equiv hp'.quasiMeasurePreserving (Equiv.neg F).bijective (fun b x => ?_)
    change -(ι (-b)+x) = ι b + -x
    rw [map_neg,neg_add,neg_neg]
  have hi : ttConstantTerm ξ φ (e ⁻¹' S) g = ttConstantTerm ξ φ S g :=
    ht.setIntegral_eq hs (fun a x => congrArg φ (tt_fourier_period g a x))
  refine Eq.trans ?_ hi
  unfold ttConstantTerm
  rw [← hp'.setIntegral_preimage_emb e.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  let a := Units.map (RingHom.toMonoidHom ι) (-1 : Fˣ)
  have ex : e x = a.val*x := by
    change -x = ι (-1) * x
    rw [map_neg,map_one,neg_one_mul]
  change φ (q (axisUnipotent (e x) * (mellinRepresentative a * g))) = _
  rw [ex,← mul_assoc,tt_fourier_conjugate,mul_assoc]
  unfold a
  rw [mellinRepresentative_rational]
  exact congrArg φ (leftProjection_smul (diagonalPGL F).range
    ⟨_,⟨localClass (mellinUnit (-1 : Fˣ)),rfl⟩⟩ (axisUnipotent x*g))

include hs vol hφ hp in
theorem harmonic_constant_reduce
    (shift : ∀ b : G, b.2 j = 1 →
      ∀ s ∈ harmonicUpper, ∀ x : ℝ, ttConstantTerm ξ φ S (b * D (s+x)) =
        ttConstantTerm ξ φ S (b * D s))
    (bound : ∀ b : G, b.2 j = 1 →
      ∃ d : ℕ, d < n j+1 ∧ ∃ C : ℝ, ∀ᶠ u : ℝ in atTop,
        ‖ttConstantTerm ξ φ S (b * D (((u^2-1:ℝ):ℂ)*Complex.I))‖ ≤ C * u^d)
    (g : G) : ttConstantTerm ξ φ S g = 0 := by
  have repair (b : G) (hb : b.2 j = realClass realFlip) : (δ * b).2 j = 1 := by
    change (δ).2 j * b.2 j = 1
    rw [harmonic_constant_sign,hb,harmonic_flip_square]
  have eq (b : G) (s : ℂ) : ttConstantTerm ξ φ S (δ * b * D s) = ttConstantTerm ξ φ S (b * D s) := by
    rw [mul_assoc,harmonic_constant_rational_flip ξ hs φ]
  refine harmonic_constant_all ξ hs vol n φ hφ hp j ?_ ?_ g
  · rintro b (hb|hb)
    · exact shift b hb
    intro s hu x
    simpa only [eq] using shift _ (repair b hb) s hu x
  rintro b (hb|hb)
  · exact bound b hb
  simpa only [eq] using bound _ (repair b hb)

end QuadraticTwists.Hilbert.Hecke
