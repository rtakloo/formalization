import HilbertMellinDifferent
import HilbertMellinReal
import HilbertMellinGamma
import HilbertMellinGood

/-! §24. Evaluate the unfolded local product using exactly the
same group functions as in the Fourier coefficient of F59. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
set_option maxHeartbeats 1500000

def mellinDiag (y : ℝ) (hy : y ≠ 0) : RealPGL :=
  realClass (detUnit ⟨!![y,0;0,1],by simp [Matrix.det_fin_two,hy]⟩)

theorem mellinDiag_one : mellinDiag 1 one_ne_zero = 1 := by
  unfold mellinDiag
  refine Eq.trans (congrArg realClass ?_) (map_one realClass)
  apply Units.ext
  change (!![(1:ℝ),0;0,1] : RealMat) = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

def realMellinAt (R : RealPGL → ℂ) (s : ℂ) : ℂ :=
  ∫ y : ℝ, if hy : y ≠ 0 then R (mellinDiag y hy) * (↑|y| : ℂ) ^ s / (↑|y| : ℂ) else 0

theorem realMellinAt_eq (R : RealPGL → ℂ) (l : ℕ)
    (profile : ∀ y hy, R (mellinDiag y hy) = lowestWhittaker l y)
    (s : ℂ) (hs : 0 < ((l : ℂ) + s).re) :
    realMellinAt R s = Complex.Gamma (l + s) / (↑(2 * Real.pi : ℝ) : ℂ) ^ ((l : ℂ) + s) := by
  rw [realMellinAt,← (mellinReal l s hs).2]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ≠ 0
  · simp only [dif_pos hy,profile]
  simp [not_ne_iff.mp hy]

variable {F : Type} [Field F] [NumberField F]
variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (σ : ∀ w (hw : w ∈ E), (L w hw).D.Ω)
    (h : ∀ w ∉ E, localExponent (differentIdeal ℤ (𝓞 F)) w = 0)
    (hD : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) = (NumberField.discr F).natAbs)
    (W : ∀ w : FinitePlace F, LocalPGL (fieldAt w) → ℂ)
    (shell : ∀ w (hw : w ∈ E) y (hy : y ≠ 0), W w (shiftAt w y hy) =
      whittakerAt w (L w hw) (σ w hw) ((L w hw).h (σ w hw)) y)

include h hD shell in
theorem exceptionalMellin_eq (s : ℂ) :
    (∏ w : E, goodMellin w.val (W w.val) (L w.val w.property).P.ν s) =
      (absDiscWW F : ℂ) ^ s := by
  rw [← mellinDifferent E τ L σ h hD s]
  refine Finset.prod_congr rfl fun w _ => ?_
  unfold goodMellin
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ≠ 0
  · simp only [dif_pos hy,shell w.val w.property]
  have ho : (0 : fieldAt w.val) ∉ unitShell w.val := by
    change ‖(0 : fieldAt w.val)‖ ≠ 1
    simp
  simp [not_ne_iff.mp hy,whittakerAt,(L w.val w.property).H.vector,unitIndicator,ho]

variable (R : InfinitePlace F → RealPGL → ℂ) (l : InfinitePlace F → ℕ)
    (hl : ∀ v, 0 < l v)
    (profile : ∀ v y hy, R v (mellinDiag y hy) = lowestWhittaker (l v) y)
    (ν : ∀ w : {w : FinitePlace F // w ∉ E}, Measure (fieldAt w.val)) (α β : {w : FinitePlace F // w ∉ E} → ℂ) (B : ℝ)
    (hlocal : ∀ w : {w : FinitePlace F // w ∉ E}, ∀ u : ℂ, B < u.re →
      goodMellin w.val (W w.val) (ν w) (u - 1/2) = goodEuler w.val (α w) (β w) u)
    (det : ∀ w, α w * β w = 1)
    (Lfin : ℂ → ℂ)
    (hprod : ∀ u : ℂ, B < u.re →
      HasProd (fun w : {w : FinitePlace F // w ∉ E} => goodEuler w.val (α w) (α w)⁻¹ u) (Lfin u))

def mellinProduct (s : ℂ) : ℂ :=
  (∏ w : E, goodMellin w.val (W w.val) (L w.val w.property).P.ν s) *
  (∏ v, realMellinAt (R v) s) *
  ∏' w : {w : FinitePlace F // w ∉ E}, goodMellin w.val (W w.val) (ν w) s

include h hD shell hl profile hlocal det hprod in
theorem mellinProduct_eq (s : ℂ) (hs : -1 < s.re) (hu : B < s.re + 1/2) :
    mellinProduct E τ L W R ν s =
      (absDiscWW F : ℂ) ^ s * mellinGamma l s * Lfin (s + 1/2) := by
  have hr (v : InfinitePlace F) := realMellinAt_eq (R v) (l v) (profile v) s
    (mellinGamma_pos l hl s hs v)
  rw [mellinProduct,exceptionalMellin_eq E τ L σ h hD W shell,
    (goodMellin_hasProd E W ν α β B hlocal det Lfin hprod s hu).tprod_eq]
  simp only [hr,mellinGamma]

end QuadraticTwists.Hilbert.Hecke
