import HilbertHarmonicCubeApprox
import QuadraticTwists.Moments
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.UrysohnsLemma

/-! §30, lines 6998–7024. The measure of the event need only be
eventually bounded. No rate in the polynomial tests is required. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Filter Topology Finset Polynomial MeasureTheory QuadraticTwists.Moments
open scoped Classical
set_option maxHeartbeats 1300000

theorem harmonic_lower_sum {J : Type} (s : Finset J) (c b : J → ℝ) (u : J → ℕ → ℝ)
    (hc : ∀ j, 0 ≤ c j) (h : ∀ j, Lower (u j) (b j)) :
    Lower (fun n => ∑ j ∈ s, c j * u j n) (∑ j ∈ s, c j * b j) := by
  induction s using Finset.induction_on with
  | empty =>
    intro t ht
    simpa using (Eventually.of_forall (f:=atTop (α:=ℕ)) fun _ => ht)
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    rcases (hc j).eq_or_lt with e|e
    · simpa only [← e,zero_mul,zero_add] using ih
    intro t ht
    obtain ⟨r,hr,hr'⟩ := exists_between (sub_lt_iff_lt_add.mpr ht)
    filter_upwards [h j (r / c j) ((div_lt_iff₀ e).mpr (by linarith)),ih (t-r) (by linarith)]
      with n hn hn'
    linarith [(div_lt_iff₀ e).mp hn]

local notation "I" => Set.Icc (-2:ℝ) 2
variable {ι : Type} [Fintype ι]
variable (μ : ℕ → Measure (ι → I)) [∀ n, IsFiniteMeasure (μ n)]
    (ν : Measure (ι → I)) [IsFiniteMeasure ν] (a : ℝ)
    (ha : 0 ≤ a) (M : ℝ) (mass : ∀ᶠ n in atTop, (μ n).real Set.univ ≤ M)
    (tests : ∀ p : ι → ℝ[X],
      Lower (fun n => ∫ x : (ι → I), ∏ i, ((p i).eval (x i : ℝ))^2 ∂μ n)
        (a * ∫ x : (ι → I), ∏ i, ((p i).eval (x i : ℝ))^2 ∂ν))

include ha mass tests in
theorem harmonic_cube_continuous (f : C((ι → I),ℝ)) (hf : ∀ x, 0 ≤ f x) :
    Lower (fun n => ∫ x, f x ∂μ n) (a * ∫ x, f x ∂ν) := by
  intro t ht
  obtain ⟨ε,he,he'⟩ := exists_pos_mul_lt (sub_pos.mpr ht) (M + a * ν.real Set.univ)
  obtain ⟨s,c,p,hc,hp⟩ := harmonic_cube_approx f hf ε he
  let g := fun (u : ι → s) (x : (ι → I)) => ∏ i, (p (u i)).eval (x i : ℝ)^2
  let G := fun x => ∑ u, c u * g u x
  have gi (ρ : Measure (ι → I)) [IsFiniteMeasure ρ] (u) : Integrable (g u) ρ := by
    have h : Continuous (g u) := by
      unfold g
      exact continuous_finset_prod _ fun i _ =>
        (((p (u i)).continuous).comp (continuous_subtype_val.comp (continuous_apply i))).pow 2
    exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eq (ρ : Measure (ι → I)) [IsFiniteMeasure ρ] :
      (∫ x, G x ∂ρ) = ∑ u, c u * ∫ x, g u x ∂ρ := by
    unfold G
    rw [integral_finset_sum _ (fun u _ => (gi ρ u).const_mul (c u))]
    simp_rw [integral_const_mul]
  have err (ρ : Measure (ι → I)) [IsFiniteMeasure ρ] :
      |(∫ x, G x ∂ρ) - ∫ x, f x ∂ρ| ≤ ρ.real Set.univ * ε := by
    have hi : Integrable G ρ := integrable_finset_sum _ (fun u _ => (gi ρ u).const_mul (c u))
    rw [← integral_sub hi (f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)),← Real.norm_eq_abs]
    have h := norm_integral_le_of_norm_le (integrable_const (μ:=ρ) ε)
      (f:=fun x => G x - f x) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact (hp x).le)
    rwa [integral_const,smul_eq_mul] at h
  have hG : Lower (fun n => ∫ x, G x ∂μ n) (a * ∫ x, G x ∂ν) := by
    simp_rw [eq,mul_sum]
    have h := harmonic_lower_sum univ c (fun u => a * ∫ x, g u x ∂ν)
      (fun u n => ∫ x, g u x ∂μ n) hc (fun u => tests (fun i => p (u i)))
    simpa only [mul_left_comm a] using h
  have hb := mul_le_mul_of_nonneg_left (abs_le.mp (err ν)).1 ha
  filter_upwards [mass,hG (t + M * ε) (by linarith)] with n hn hn'
  linarith [(abs_le.mp (err (μ n))).2,mul_le_mul_of_nonneg_right hn he.le]

include ha mass tests in
theorem harmonic_cube_open (U : Set (ι → I)) (ho : IsOpen U) :
    Lower (fun n => (μ n).real U) (a * ν.real U) := by
  intro t ht
  obtain ⟨ε,he,he'⟩ := exists_pos_mul_lt (sub_pos.mpr ht) a
  obtain ⟨K,hs,hk,hu⟩ := ho.measurableSet.exists_isCompact_lt_add
    (measure_ne_top ν U) (ENNReal.ofReal_pos.mpr he).ne'
  have hr : ν.real U < ν.real K + ε := by
    have h := (ENNReal.toReal_lt_toReal (measure_ne_top ν U)
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν K,ENNReal.ofReal_ne_top⟩)).mpr hu
    rwa [ENNReal.toReal_add (measure_ne_top ν K) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal he.le] at h
  obtain ⟨f,hz,h1,hf⟩ := exists_continuous_zero_one_of_isClosed ho.isClosed_compl
    hk.isClosed (Set.disjoint_left.mpr fun x hx hx' => hx (hs hx'))
  have hi (ρ : Measure (ι → I)) [IsFiniteMeasure ρ] : Integrable f ρ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h : ν.real K ≤ ∫ x, f x ∂ν := by
    rw [← integral_indicator_one hk.measurableSet]
    apply integral_mono ((integrable_const (1:ℝ)).indicator hk.measurableSet) (hi ν)
    intro x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      exact (h1 hx).symm.le
    rw [Set.indicator_of_not_mem hx]
    exact (hf x).1
  have hl := harmonic_cube_continuous μ ν a ha M mass tests f (fun x => (hf x).1)
  have hm := mul_le_mul_of_nonneg_left hr.le ha
  filter_upwards [hl t (by linarith [mul_le_mul_of_nonneg_left h ha])] with n hn
  refine hn.trans_le ?_
  rw [← integral_indicator_one ho.measurableSet]
  apply integral_mono (hi (μ n)) ((integrable_const (1:ℝ)).indicator ho.measurableSet)
  intro x
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx]
    exact (hf x).2
  rw [Set.indicator_of_not_mem hx]
  exact (hz (show x ∈ Uᶜ from hx)).le

include ha mass tests in
theorem harmonic_cube_conditional (S : Set (ι → I)) (hb : ν (frontier S) = 0)
    (hp : 0 < ν.real S) (d : ℕ → ℝ) (hd : Tendsto d atTop (𝓝 (ν.real S))) :
    Lower (fun n => (μ n).real S / d n) a := by
  have eq : ν.real S = ν.real (interior S) := by
    have haeq : S =ᵐ[ν] interior S := by
      have hn : ∀ᵐ x ∂ν, x ∉ frontier S := by rw [ae_iff]; simpa using hb
      filter_upwards [hn] with x hx
      exact propext ⟨fun h => Classical.byContradiction fun h' => hx ⟨subset_closure h,h'⟩,
        fun h => interior_subset h⟩
    exact congrArg ENNReal.toReal (measure_congr haeq)
  refine lower_ratio ?_ hd hp
  rw [mul_comm,eq]
  intro t ht
  filter_upwards [harmonic_cube_open μ ν a ha M mass tests (interior S) isOpen_interior t ht]
    with n hn
  exact hn.trans_le (measureReal_mono interior_subset)

end QuadraticTwists.Hilbert.Hecke
