import QuadraticTwists.SatoTate
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! §30, lines 7008–7014. Adapt the recurrence and summable majorant
proofs of QuadraticTwists.CubeEuler (§11) to arbitrary residue sizes,
including proper prime powers. Reflection of the weighted measure
uses the change of variable t ↦ π − t. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open QuadraticTwists.Arithmetic.Transfer QuadraticTwists.Typical
open MeasureTheory Finset Filter Real
open scoped Classical
attribute [local instance] satoTate_probability
local notation "I" => Set.Icc (-2:ℝ) 2
set_option maxHeartbeats 900000

theorem harmonic_density_denom {p : ℕ} (hp : 2 ≤ p) {x : ℝ} (hx : x ∈ Set.Icc (-2:ℝ) 2) :
    0 < (1+1/(p:ℝ))^2 - x^2/p := by
  have h : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p from hp)
  have he := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hx) 2
  rw [sq_abs] at he
  have ht : 0 < 1-1/(p:ℝ) := sub_pos.mpr ((div_lt_one (by positivity)).mpr h)
  calc
    0 < (1-1/(p:ℝ))^2 := by positivity
    _ = (1+1/(p:ℝ))^2 - 2^2 / (p:ℝ) := by ring
    _ ≤ _ := sub_le_sub_left (div_le_div_of_nonneg_right he (by positivity)) _

theorem harmonic_density_pos {p : ℕ} (hp : 2 ≤ p) (x : Set.Icc (-2:ℝ) 2) :
    0 < densityAt p x.val :=
  div_pos (by positivity) (harmonic_density_denom hp x.property)

theorem harmonic_density_continuous {p : ℕ} (hp : 2 ≤ p) :
    Continuous (fun x : Set.Icc (-2:ℝ) 2 => densityAt p x.val) := by
  unfold densityAt
  exact continuous_const.div
    (continuous_const.sub ((continuous_subtype_val.pow 2).div_const (p:ℝ)))
    (fun x => (harmonic_density_denom hp x.property).ne')

theorem harmonic_density_bound {p : ℕ} (hp : 2 ≤ p) {x : ℝ}
    (hx : x ∈ Set.Icc (-2:ℝ) 2) (j : ℕ) :
    |U (2*j) x / (p:ℝ)^j| ≤ Majorant.term j := by
  rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)^j)]
  have he : |U (2*j) x| ≤ 2*(j:ℝ)+1 := by
    simpa using cheb_bound (abs_le.mpr hx) (2*j)
  apply (div_le_div_of_nonneg_right he (by positivity : 0 ≤ (p:ℝ)^j)).trans
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp) _

/-- The recurrence for the entire interval needs no realization of x
as an eigenvalue of a modular form. -/
theorem harmonic_density_series {p : ℕ} (hp : 2 ≤ p) {x : ℝ}
    (hx : x ∈ Set.Icc (-2:ℝ) 2) :
    HasSum (fun j : ℕ => U (2*j) x / (p:ℝ)^j) (densityAt p x) := by
  let f := fun j : ℕ => U (2*j) x / (p:ℝ)^j
  have h : Summable f :=
    Summable.of_norm_bounded _ Majorant.summable fun j =>
      (Real.norm_eq_abs _).trans_le (harmonic_density_bound hp hx j)
  let L := ∑' n, f n
  have hs : HasSum f L := h.hasSum
  have h₁ := (hasSum_nat_add_iff' 1).mpr hs
  have h₂ := (hasSum_nat_add_iff' 2).mpr hs
  have h₃ := (h₁.mul_left ((x^2 - 2)/p)).sub (hs.mul_left ((1/(p:ℝ))^2))
  have hrec : (fun k => f (k+2)) = fun k =>
      ((x^2 - 2)/p) * f (k+1) - (1/(p:ℝ))^2 * f k := by
    funext k
    simp only [f,mul_add,pow_add]
    rw [show 2*2 = (4:ℕ) by decide,show 2*1 = (2:ℕ) by decide,cheb_even]
    simp only [div_eq_mul_inv,mul_inv,← inv_pow]
    ring
  rw [hrec] at h₂
  have h₄ := h₂.unique h₃
  have hf : f 0 = 1 := by simp [f,U]
  have hf' : f 1 = (x^2 - 1) / (p:ℝ) := by simp [f,U,pow_two]
  rw [sum_range_succ,sum_range_one,hf,hf'] at h₄
  have he : L = densityAt p x := by
    rw [densityAt,eq_div_iff (harmonic_density_denom hp hx).ne']
    linear_combination h₄
  exact he ▸ hs

theorem harmonic_density_integral_series (μ : Measure (Set.Icc (-2:ℝ) 2)) [IsFiniteMeasure μ]
    {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    HasSum (fun j : ℕ => (∫ x, U k x.val * U (2*j) x.val ∂μ) / (p:ℝ)^j)
      (∫ x, U k x.val * densityAt p x.val ∂μ) := by
  let F := fun (j : ℕ) (x : Set.Icc (-2:ℝ) 2) => U k x.val * (U (2*j) x.val / (p:ℝ)^j)
  have hs : HasSum (fun j => ∫ x, F j x ∂μ) (∫ x, U k x.val * densityAt p x.val ∂μ) := by
    refine hasSum_integral_of_dominated_convergence (F := F)
      (fun j _ => ((k:ℝ)+1) * Majorant.term j) ?_ ?_ ?_ (integrable_const _) ?_
    · intro j
      exact ((U_continuous k).mul ((U_continuous (2*j)).div_const _)).aestronglyMeasurable
    · intro j
      refine Eventually.of_forall fun x => ?_
      simp only [Real.norm_eq_abs,F,abs_mul]
      exact mul_le_mul (cheb_bound (abs_le.mpr x.property) k)
        (harmonic_density_bound hp x.property j) (abs_nonneg _) (by positivity)
    · exact Eventually.of_forall fun _ => Majorant.summable.mul_left _
    · exact Eventually.of_forall fun x =>
        (harmonic_density_series hp x.property).mul_left (U k x.val)
  simpa only [F,← mul_div_assoc,integral_div] using hs

def harmonicModel (q : ℕ) : Measure I :=
  satoTate.withDensity (fun x => ENNReal.ofReal (densityAt q x.val))

theorem harmonic_model_integral {q : ℕ} (hq : 2 ≤ q) (g : I → ℝ) :
    (∫ x, g x ∂harmonicModel q) = ∫ x, g x * densityAt q x.val ∂satoTate := by
  rw [harmonicModel,integral_withDensity_eq_integral_toReal_smul
    (harmonic_density_continuous hq).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (harmonic_density_pos hq _).le,smul_eq_mul,mul_comm]

theorem harmonic_model_moment {q : ℕ} (hq : 2 ≤ q) (k : ℕ) :
    (∫ x, U k x.val ∂harmonicModel q) =
      if Even k then (q:ℝ)^(-(k:ℝ)/2) else 0 := by
  rw [harmonic_model_integral hq,← (harmonic_density_integral_series satoTate hq k).tsum_eq]
  simp only [satoTate_ortho]
  by_cases h : Even k
  · rw [if_pos h]
    obtain ⟨j,rfl⟩ := h.two_dvd
    rw [tsum_eq_single j,if_pos rfl]
    · rw [show -((↑(2*j:ℕ)):ℝ)/2 = -(j:ℝ) by push_cast; ring,
        Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_natCast,one_div]
    intro i hi
    rw [if_neg (by omega : 2*j ≠ 2*i),zero_div]
  rw [if_neg h]
  have hn (j : ℕ) : k ≠ 2*j := fun e => h (e.symm ▸ even_two_mul j)
  simp [hn]

theorem harmonic_model_probability {q : ℕ} (hq : 2 ≤ q) :
    IsProbabilityMeasure (harmonicModel q) := by
  have hi : Integrable (fun _ : I => (1:ℝ)) (harmonicModel q) := by
    by_contra h
    have e := harmonic_model_moment hq 0
    simp [U,integral_undef h] at e
  letI : IsFiniteMeasure (harmonicModel q) := (integrable_const_iff_isFiniteMeasure one_ne_zero).mp hi
  constructor
  apply (ENNReal.toReal_eq_one_iff _).mp
  simpa [U,integral_const,Measure.real_def] using harmonic_model_moment hq 0

def harmonicSignedCoord (χ : ℝ) (hχ : |χ| = 1) (x : I) : I :=
  ⟨χ*x.val,abs_le.mp (by rw [abs_mul,hχ,one_mul]; exact abs_le.mpr x.property)⟩

theorem harmonic_model_sign {q : ℕ} (hq : 2 ≤ q) (χ : ℝ) (hχ : |χ| = 1) :
    MeasurePreserving (harmonicSignedCoord χ hχ) (harmonicModel q) (harmonicModel q) := by
  letI := harmonic_model_probability hq
  have hc : Continuous (harmonicSignedCoord χ hχ) :=
    (continuous_const.mul continuous_subtype_val).subtype_mk _
  refine ⟨hc.measurable,ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
  rw [integral_map hc.aemeasurable f.continuous.aestronglyMeasurable,
    harmonic_model_integral hq,harmonic_model_integral hq,
    satoTate_integral ((f.continuous.comp' hc).mul (harmonic_density_continuous hq)),
    satoTate_integral (f.continuous.mul (harmonic_density_continuous hq))]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hχ with h|h
  · have eq : harmonicSignedCoord χ hχ = id := by
      ext x
      simp [harmonicSignedCoord,h]
    rw [eq]
    rfl
  let g := fun t => stWeight t * (f (stCoord t) * densityAt q (stCoord t).val)
  have eq (t : ℝ) : harmonicSignedCoord χ hχ (stCoord t) = stCoord (π-t) := by
    apply Subtype.ext
    simp [harmonicSignedCoord,h,stCoord,cos_pi_sub]
  have ht := intervalIntegral.integral_comp_sub_left (a:=0) (b:=π) g π
  rw [sub_self,sub_zero] at ht
  refine Eq.trans ?_ ht
  apply intervalIntegral.integral_congr
  intro t _
  simp only [Function.comp_apply,eq,g,stWeight,sin_pi_sub]
  simp [densityAt,stCoord,cos_pi_sub]

end QuadraticTwists.Hilbert.Hecke
