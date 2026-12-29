import HilbertAdjointMellinInversion
import HilbertAdjointIdealSeries
import HilbertAbsoluteSeries

/-! §29, lines 6945–6955. Mellin inversion on the initial line
with the full ideal series away from E. The bound on the absolute
integrals uses the Dirichlet series at 2 and the vertical Gamma norm. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Complex
open scoped Classical
set_option maxHeartbeats 900000

theorem adjoint_mellin_scale (n Y : ℝ) (hn : 0 < n) (hy : 0 < Y) (z c : ℂ) :
    c * (n:ℂ)^(-(1+z)) * (Y:ℂ)^z = c / (n:ℂ) * (↑(n/Y):ℂ)^(-z) := by
  have e : (↑(n/Y):ℂ)^(-z) = (n:ℂ)^(-z) * (Y:ℂ)^z := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (div_pos hn hy).ne'),
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr hn.ne'),
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr hy.ne'),
      ← ofReal_log (div_pos hn hy).le,← ofReal_log hn.le,← ofReal_log hy.le,
      Real.log_div hn.ne' hy.ne',ofReal_sub,← Complex.exp_add]
    congr 1
    ring
  rw [e,neg_add,cpow_add _ _ (ofReal_ne_zero.mpr hn.ne'),cpow_neg_one,div_eq_mul_inv]
  ring

variable {F : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))}
    (E : Finset (FinitePlace F)) (a : FinitePlace F → ℂˣ)
local notation "N" => Ideal.absNorm

def adjointInitialRatio (z : ℂ) : ℂ :=
  (∏' w : {v : FinitePlace F // v ∉ E}, adjointEulerFactor w.val (a w.val) (1+z)) /
  (∏' w : {v : FinitePlace F // v ∉ E}, (1-adjointPrimePower w.val (2*(1+z)))⁻¹)

def adjointSmoothedTerm (Y : ℝ) (b : adjointAway S) : ℂ :=
  wwEulerCoeff E (fun w => (a w:ℂ)) (b.val^2) / (N b.val:ℂ) *
    (Real.exp (-((N b.val:ℝ)/Y)) : ℂ)

theorem adjoint_initial_contour
    (he : ∀ w : FinitePlace F, w ∈ E ↔ w.maximalIdeal.asIdeal ∈ S)
    (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime)
    (ha : ∀ w, ‖(a w:ℂ)‖ = 1) (Y : ℝ) (hy : 0 < Y) :
    let z := fun t : ℝ => (1:ℂ) + t * I
    let f := fun t => adjointInitialRatio E a (z t) * (Y:ℂ)^(z t) * Gamma (z t)
    Integrable f ∧ HasSum (adjointSmoothedTerm (S:=S) E a Y)
      ((1 / (2 * Real.pi) : ℝ) • ∫ t, f t) := by
  intro z f
  let g := fun (b : adjointAway S) (t : ℝ) =>
    adjointTerm E a (1+z t) b * (Y:ℂ)^(z t) * Gamma (z t)
  let c := fun b : adjointAway S => wwEulerCoeff E (fun w => (a w:ℂ)) (b.val^2)
  have hn (b : adjointAway S) : 0 < (N b.val:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp b.property.1)
  have eq (b : adjointAway S) : g b = fun t =>
      (c b / (N b.val:ℂ)) * ((↑((N b.val:ℝ)/Y):ℂ)^(-z t) * Gamma (z t)) := by
    funext t
    unfold g adjointTerm c
    rw [← ofReal_natCast,adjoint_mellin_scale _ _ (hn b) hy,mul_assoc]
  have hi (b) : Integrable (g b) := by
    rw [eq]
    exact (adjoint_mellin_integrable _ (div_pos (hn b) hy)).const_mul _
  have hnorm (b) (t) :
      ‖g b t‖ = ‖adjointTerm E a 2 b‖ * Y * ‖Gamma (z t)‖ := by
    unfold g adjointTerm
    simp only [norm_mul,← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos (hn b),
      norm_cpow_eq_rpow_re_of_pos hy,z,neg_re,add_re,one_re,mul_re,ofReal_re,I_re,
      ofReal_im,I_im,mul_zero,zero_mul,sub_zero,add_zero,Real.rpow_one]
    norm_num
  have hsum : Summable (fun b => ∫ t, ‖g b t‖) := by
    simp_rw [hnorm,integral_const_mul]
    exact ((adjoint_ideal_summable E he hs a 2 ha (by norm_num)).norm.mul_right Y).mul_right _
  have hf : f = fun t => ∑' b, g b t := by
    funext t
    obtain ⟨L,Z,_,_,hL,hZ,h⟩ := adjoint_ideal_series E he hs a (1+z t) ha (by simp [z])
    unfold f adjointInitialRatio g
    rw [hL.tprod_eq,hZ.tprod_eq,← h.tsum_eq,tsum_mul_right,tsum_mul_right]
  letI : Countable (Ideal (𝓞 F)) := by
    apply Set.countable_univ_iff.mp
    refine (Set.countable_iUnion (fun n : ℕ => (show Set.Finite {b : Ideal (𝓞 F) | N b ≤ n} from Ideal.finite_setOf_absNorm_le n).countable)).mono ?_
    exact fun b _ => Set.mem_iUnion.mpr ⟨N b,show N b ≤ N b from le_rfl⟩
  rw [hf]
  refine ⟨absolute_series g hi hsum,?_⟩
  rw [← integral_tsum_of_summable_integral_norm hi hsum]
  have ht : Summable (fun b => ∫ t, g b t) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun _ => norm_integral_le_integral_norm _) hsum)
  refine (ht.hasSum.const_smul (1 / (2 * Real.pi) : ℝ)).congr_fun fun b => ?_
  rw [eq,integral_const_mul,← mul_smul_comm]
  unfold adjointSmoothedTerm c z
  rw [adjoint_mellin_inversion _ (div_pos (hn b) hy)]

end QuadraticTwists.Hilbert.Hecke
