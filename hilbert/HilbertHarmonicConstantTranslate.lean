import HilbertTTCuspContinuity
import HilbertHarmonicArchEvaluation

/-! §24, lines 5512–5513. The constant term is invariant under
horizontal translation in the affine coordinate. A real translation
is inserted as an adele with zero finite part. The initial diagonal
can have either sign and changes the translation by its signed ratio. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter
open scoped Classical
attribute [local instance] finiteGroupTop localMeas localBorel localProper hHaar adelicMeas
  adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "G" => TraceGroup F
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL F))

theorem harmonic_translate_affine (s : ℂ) (hs : s ∈ harmonicUpper) (x : ℝ) :
    (harmonicAffine (s+x))⁻¹ = realClass (axisUnit x) * (harmonicAffine s)⁻¹ := by
  have hx : 0 < 1 + (x:ℂ).im := by simp
  have e := harmonic_affine_product (s := (x:ℂ)) (t := s) hx hs
  simp only [Complex.ofReal_im,add_zero,Complex.ofReal_one,one_mul,add_comm (x:ℂ)] at e
  rw [e,mul_inv_rev]
  congr 1
  rw [harmonicAffine,dif_pos hx,← map_inv]
  apply congrArg realClass
  rw [inv_eq_iff_eq_inv]
  apply Units.ext
  change harmonicAffineMat ↑x = !![1,-x;0,1]
  simp [harmonicAffineMat]

/-- Explicit insertion with no finite component. -/
theorem harmonic_translate_adele (j : InfinitePlace F) (x : ℝ) :
    ∃ b : A, axisUnipotent b = (1,Pi.mulSingle j (realClass (axisUnit x))) := by
  let b : A := (fun v => (archCoord v).symm (Pi.single (f:=fun _ : InfinitePlace F => ℝ) j x v),0)
  refine ⟨b,Prod.ext ?_ ?_⟩
  · change (axisUnipotent (0 : A)).1 = (1:G).1
    exact congrArg Prod.fst (axisUnipotent_zero (F:=F))
  funext v
  change realClass (axisUnit (archCoord v ((archCoord v).symm (Pi.single (f:=fun _ : InfinitePlace F => ℝ) j x v)))) =
    Pi.mulSingle (f:=fun _ : InfinitePlace F => RealPGL) j (realClass (axisUnit x)) v
  rw [(archCoord v).apply_symm_apply]
  by_cases h : v = j
  · subst v
    simp
  rw [Pi.single_eq_of_ne h,Pi.mulSingle_eq_of_ne h]
  have e : axisUnit (0:ℝ) = 1 := by
    apply mul_left_cancel (a := axisUnit (0:ℝ))
    rw [← axisUnit_add,zero_add,mul_one]
  rw [e,map_one]

variable [Countable F] (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure]
    {S : Set (AdeleRing (𝓞 F) F)} (hs : IsAddFundamentalDomain F S ξ)
    (φ : TraceQuotient F → ℂ)

include hs in
theorem harmonic_constant_unipotent (b : A) (g : G) :
    ttConstantTerm ξ φ S (axisUnipotent b * g) = ttConstantTerm ξ φ S g := by
  let T := (fun x => x + -b) ⁻¹' S
  have hm := measurePreserving_add_right ξ (-b)
  have ht : IsAddFundamentalDomain F T ξ :=
    hs.preimage_of_equiv hm.quasiMeasurePreserving Function.bijective_id
      (fun a x => add_assoc (algebraMap F A a) x (-b))
  have he := hm.setIntegral_preimage_emb (MeasurableEquiv.addRight (-b)).measurableEmbedding
    (fun x => φ (q (axisUnipotent x * (axisUnipotent b * g)))) S
  unfold ttConstantTerm
  rw [← he]
  refine Eq.trans ?_ (ht.setIntegral_eq hs (fun a x => congrArg φ (tt_fourier_period g a x)))
  apply integral_congr_ae
  filter_upwards with x
  simp only [← mul_assoc,← axisUnipotent_add,add_assoc,neg_add_cancel,add_zero]

include hs in
/-- One local commutation relation suffices, regardless of the remaining
components and of the right factor. -/
theorem harmonic_constant_move (j : InfinitePlace F) (g : G) (u z : RealPGL) (x : ℝ)
    (he : g.2 j * u = realClass (axisUnit x) * (g.2 j * z)) (r : G) :
    ttConstantTerm ξ φ S (g * (1,Pi.mulSingle j u) * r) =
      ttConstantTerm ξ φ S (g * (1,Pi.mulSingle j z) * r) := by
  obtain ⟨b,hb⟩ := harmonic_translate_adele j x
  have e : g * (1,Pi.mulSingle j u) =
      axisUnipotent b * (g * (1,Pi.mulSingle j z)) := by
    rw [hb]
    apply Prod.ext
    · simp
    funext k
    by_cases hk : k = j
    · subst k
      simpa using he
    simp [Pi.mulSingle_eq_of_ne hk]
  rw [e,mul_assoc (axisUnipotent b),harmonic_constant_unipotent ξ hs φ]

include hs in
theorem harmonic_constant_horizontal_diag (j : InfinitePlace F) (g : G) (y : ℝ) (hy : y ≠ 0)
    (hg : g.2 j = mellinDiag y hy) (s : ℂ) (hs' : s ∈ harmonicUpper) (x : ℝ) :
    ttConstantTerm ξ φ S (g * (1,Pi.mulSingle j (harmonicAffine (s+x))⁻¹)) =
      ttConstantTerm ξ φ S (g * (1,Pi.mulSingle j (harmonicAffine s)⁻¹)) := by
  have e : g.2 j * (harmonicAffine (s+x))⁻¹ =
      realClass (axisUnit (y*x)) * (g.2 j * (harmonicAffine s)⁻¹) := by
    rw [harmonic_translate_affine s hs' x,hg,← mul_assoc,← mul_assoc]
    exact congrArg (fun a => a * (harmonicAffine s)⁻¹)
      (tt_fourier_local (Units.mk0 y hy) x).symm
  simpa only [mul_one] using harmonic_constant_move ξ hs φ j g _ _ _ e 1

include hs in
theorem harmonic_constant_horizontal (j : InfinitePlace F) (g : G) (hg : g.2 j = 1)
    (s : ℂ) (hs' : s ∈ harmonicUpper) (x : ℝ) :
    ttConstantTerm ξ φ S (g * (1,Pi.mulSingle j (harmonicAffine (s+x))⁻¹)) =
      ttConstantTerm ξ φ S (g * (1,Pi.mulSingle j (harmonicAffine s)⁻¹)) :=
  harmonic_constant_horizontal_diag ξ hs φ j g 1 one_ne_zero
    (hg.trans mellinDiag_one.symm) s hs' x

end QuadraticTwists.Hilbert.Hecke
