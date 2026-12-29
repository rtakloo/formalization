import HilbertHarmonicPolarPatch

/-! §24, v1 lines 5512–5513. Affine transport in the translated upper
half-plane and right rotations of the real projective group. In the
complement argument the original angle must be unrestricted, since
the angular window of the open patch need not be invariant. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Set Real
open scoped Classical
set_option maxHeartbeats 1000000

theorem harmonic_affine_upper_add {t : ℂ} (ht : t ∈ harmonicUpper) (s : ℂ) :
    t + (↑(1+t.im : ℝ):ℂ) * s ∈ harmonicUpper ↔ s ∈ harmonicUpper := by
  have ht' : 0 < 1+t.im := ht
  have e : 1 + (t + (↑(1+t.im : ℝ):ℂ) * s).im = (1+t.im)*(1+s.im) := by
    simp
    ring
  change 0 < 1 + (t + (↑(1+t.im : ℝ):ℂ) * s).im ↔ 0 < 1+s.im
  rw [e,mul_pos_iff_of_pos_left ht']

theorem harmonic_affine_add_div {t : ℂ} (ht : t ∈ harmonicUpper) (s : ℂ) :
    t + (↑(1+t.im : ℝ):ℂ) * ((s-t) / ↑(1+t.im : ℝ)) = s := by
  have ht' : 0 < 1+t.im := ht
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr ht'.ne'),add_sub_cancel]

theorem harmonic_affine_upper_div {t : ℂ} (ht : t ∈ harmonicUpper) (s : ℂ) :
    (s-t) / ↑(1+t.im : ℝ) ∈ harmonicUpper ↔ s ∈ harmonicUpper := by
  rw [← harmonic_affine_upper_add ht ((s-t) / ↑(1+t.im : ℝ)),harmonic_affine_add_div ht]

theorem harmonic_affine_inv_patch {t s : ℂ} (ht : t ∈ harmonicUpper)
    (hs : s ∈ harmonicUpper) (β : ℝ) :
    (harmonicAffine t)⁻¹ * harmonicPatchMap (s,β) =
      harmonicPatchMap (t + (↑(1+t.im : ℝ):ℂ) * s,β) := by
  simp only [harmonicPatchMap,harmonicPolarPoint,harmonic_affine_product
    (s := t) (t := s) ht hs,mul_inv_rev,mul_assoc]

theorem harmonic_affine_patch {t s : ℂ} (ht : t ∈ harmonicUpper)
    (hs : s ∈ harmonicUpper) (β : ℝ) :
    harmonicAffine t * harmonicPatchMap (s,β) =
      harmonicPatchMap ((s-t) / ↑(1+t.im : ℝ),β) := by
  apply (eq_inv_mul_iff_mul_eq).mp
  rw [harmonic_affine_inv_patch ht ((harmonic_affine_upper_div ht s).mpr hs),
    harmonic_affine_add_div ht]

theorem harmonic_patch_rotation (s : ℂ) (β θ : ℝ) :
    harmonicPatchMap (s,β) * realClass (klRotation θ) = harmonicPatchMap (s,β+θ) := by
  have e : klRotation β * klRotation θ = klRotation (β+θ) := by
    apply Units.ext
    change klRotationMat β * klRotationMat θ = klRotationMat (β+θ)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [klRotationMat,Matrix.mul_apply,Fin.sum_univ_two,cos_add,sin_add] <;> ring
  simp only [harmonicPatchMap,harmonicPolarPoint,mul_assoc,← map_mul,e]

theorem harmonic_patch_rotation_inv (s : ℂ) (β θ : ℝ) :
    harmonicPatchMap (s,β) * (realClass (klRotation θ))⁻¹ = harmonicPatchMap (s,β-θ) := by
  rw [mul_inv_eq_iff_eq_mul,harmonic_patch_rotation,sub_add_cancel]

/-- A right rotation reaches the open patch precisely when the starting
element has affine coordinates with some unrestricted angular parameter.
This accounts for the missing boundary angle of harmonicPatch. -/
theorem harmonic_patch_rotate_iff (g : RealPGL) :
    (∃ θ : ℝ, g * realClass (klRotation θ) ∈ harmonicPatchTarget) ↔
    ∃ (s : ℂ) (β : ℝ), s ∈ harmonicUpper ∧ harmonicPatchMap (s,β) = g := by
  constructor
  · rintro ⟨θ,h⟩
    obtain ⟨hp,e⟩ := harmonic_patch_back h
    generalize harmonicPatchInv (g * realClass (klRotation θ)) = p at hp e
    rcases p with ⟨s,β⟩
    refine ⟨s,β-θ,hp.1,?_⟩
    rw [← harmonic_patch_rotation_inv,e,mul_inv_cancel_right]
  rintro ⟨s,β,hs,rfl⟩
  refine ⟨-β,?_⟩
  rw [harmonic_patch_rotation,add_neg_cancel]
  exact harmonic_patch_into (p := (s,0))
    ⟨hs,neg_lt_zero.mpr (half_pos pi_pos),half_pos pi_pos⟩

theorem harmonic_affine_inv_outside {g : RealPGL}
    (hg : ¬ ∃ (s : ℂ) (β : ℝ), s ∈ harmonicUpper ∧ harmonicPatchMap (s,β) = g)
    {t : ℂ} (ht : t ∈ harmonicUpper) (θ : ℝ) :
    (harmonicAffine t)⁻¹ * g * realClass (klRotation θ) ∉ harmonicPatchTarget := by
  intro h
  obtain ⟨s,β,hs,e⟩ := (harmonic_patch_rotate_iff _).mp ⟨θ,h⟩
  apply hg
  refine ⟨(s-t) / ↑(1+t.im : ℝ),β,(harmonic_affine_upper_div ht s).mpr hs,?_⟩
  rw [← harmonic_affine_patch ht hs,e,mul_inv_cancel_left]

theorem harmonic_affine_outside {g : RealPGL}
    (hg : ¬ ∃ (s : ℂ) (β : ℝ), s ∈ harmonicUpper ∧ harmonicPatchMap (s,β) = g)
    {t : ℂ} (ht : t ∈ harmonicUpper) (θ : ℝ) :
    harmonicAffine t * g * (realClass (klRotation θ))⁻¹ ∉ harmonicPatchTarget := by
  intro h
  obtain ⟨hp,e⟩ := harmonic_patch_back h
  generalize harmonicPatchInv (harmonicAffine t * g * (realClass (klRotation θ))⁻¹) = p at hp e
  rcases p with ⟨s,β⟩
  have hs : s ∈ harmonicUpper := hp.1
  apply hg
  refine ⟨t + (↑(1+t.im : ℝ):ℂ) * s,β+θ,(harmonic_affine_upper_add ht s).mpr hs,?_⟩
  rw [← harmonic_affine_inv_patch ht hs,← harmonic_patch_rotation,e,inv_mul_cancel_right,
    inv_mul_cancel_left]

end QuadraticTwists.Hilbert.Hecke
