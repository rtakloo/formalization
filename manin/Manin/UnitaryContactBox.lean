import Manin.UnitaryContactExpansion
import Manin.DeletePlace
import Manin.ReferenceTail
import Mathlib.MeasureTheory.Measure.Real

/-! §35, v1 lines 7910–7923. Insert the integral loci at all changed
rational primes into the original product. The complementary test uses
the original law, including the omitted tag. The same bound applies to
each finite truncation of the expansion. -/

namespace Manin

open MeasureTheory Set
open scoped ENNReal NNReal Function

variable {F : Finset ℕ} {A : ↥F → Type*} [∀ p, Fintype (A p)]

/-- Group the reference masses at the good places over each rational prime.
The constant only depends on the full sequence of place masses. -/
theorem unitary_contact_integral_lower {r : ℕ → ℝ} (hp : ∀ n, 0 < r n)
    (hs : Summable fun n ↦ ‖r n - 1‖) (P : ↥F → Finset ℕ)
    (hd : Pairwise (Disjoint on P)) (D : Finset ↥F) :
    Real.exp (-∑' n, ‖Real.log (r n)‖) ≤ ∏ p ∈ D, ∏ n ∈ P p, r n := by
  rw [← Finset.prod_biUnion (s := D) (t := P) (f := r) (fun _ _ _ _ h ↦ hd h),
    ← Real.exp_log (Finset.prod_pos (s := D.biUnion P) fun n _ ↦ hp n),
    Real.log_prod _ _ (fun n _ ↦ (hp n).ne')]
  apply Real.exp_le_exp.mpr
  have hsum := (reference_log_summable hs).norm
  refine (neg_le_neg (hsum.sum_le_tsum (D.biUnion P) (fun n _ ↦ norm_nonneg _))).trans ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun n _ ↦ by
    rw [Real.norm_eq_abs]
    exact neg_abs_le _

variable {X W : Type*} [MeasurableSpace X] [NormedAddCommGroup W]
    {ν : Measure X} {u : X → W}

/-- The mass of a complementary translated ball is uniform in the finite
set of deleted coordinates. The integral block has height zero. -/
theorem unitary_contact_complement_bound {ι : Type*} {Y Z : ι → Type*}
    [∀ i, MeasurableSpace (Y i)] [∀ i, MeasurableSpace (Z i)]
    {μ : ∀ i, Measure (Y i)} {η : ∀ i, Measure (Z i)} [∀ i, SFinite (η i)]
    {a : ∀ i, Y i → W} {b : ∀ i, Z i → W} {L : ∀ i, Set (Y i)}
    (e : ∀ i, X ≃ᵐ (Y i × Z i)) (he : ∀ i, ν.map (e i) = (μ i).prod (η i))
    (hs : ∀ i y z, u ((e i).symm (y, z)) = a i y + b i z)
    (h0 : ∀ i, ∀ y ∈ L i, a i y = 0)
    {c M : ℝ≥0∞} (hc : 0 < c) (hL : ∀ i, c ≤ μ i (L i))
    {R : ℝ} (hM : M ≠ ⊤) (hb : ∀ t, ν (u ⁻¹' Metric.closedBall t R) ≤ M)
    (i : ι) (t : W) : η i (b i ⁻¹' Metric.closedBall t R) ≤ M / c := by
  have hb' : ∀ w, (μ i).prod (η i)
      ((u ∘ (e i).symm) ⁻¹' Metric.closedBall w (R + 0)) ≤ M := by
    intro w
    rw [← he, (e i).map_apply, add_zero]
    simpa only [preimage_preimage, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
      using hb w
  exact deleted_ball_bound (u := u ∘ (e i).symm) (hs i) hc (hL i)
    (fun y hy ↦ by simp [h0 i y hy]) hM hb' t

variable [MeasurableSpace W] [BorelSpace W]

/-- The original product supplies the complementary bound for the expansion.
Here P lists the places over each prime and L is their joint integral locus
on the changed block. The disjoint cells record the unchanged tags. The
weighted conditional test is an integral on that cell, with the center
shifted by the changed coordinates. Their probability law need not have
constant height on a tag. The identity also covers zero-mass tags. -/
theorem unitary_contact_box_of_splitting
    {r : ℕ → ℝ} (hp : ∀ n, 0 < r n) (hs : Summable fun n ↦ ‖r n - 1‖)
    (P : ↥F → Finset ℕ) (hd : Pairwise (Disjoint on P))
    {m : ∀ p, A p → ℝ} (hm : ∀ p x, 0 ≤ m p x)
    {f : (∀ p, A p) → ℂ} {C R : ℝ} (hC : 0 ≤ C)
    {ω : Measure X} {ρ : ℝ≥0} (hν : ν = (ρ : ℝ≥0∞) • ω)
    {M : ℝ≥0∞} (hM : M ≠ ⊤) (hb : ∀ t, ν (u ⁻¹' Metric.closedBall t R) ≤ M)
    {Y Z : Finset ↥F → Type*} [∀ D, MeasurableSpace (Y D)] [∀ D, MeasurableSpace (Z D)]
    {μ : ∀ D, Measure (Y D)} {η : ∀ D, Measure (Z D)} [∀ D, SFinite (η D)]
    {a : ∀ D, Y D → W} {b : ∀ D, Z D → W} {L : ∀ D, Set (Y D)}
    (e : ∀ D, X ≃ᵐ (Y D × Z D)) (he : ∀ D, ω.map (e D) = (μ D).prod (η D))
    (hu : ∀ D y z, u ((e D).symm (y, z)) = a D y + b D z)
    (h0 : ∀ D, ∀ y ∈ L D, a D y = 0)
    (hL : ∀ D, μ D (L D) = ENNReal.ofReal (∏ p ∈ D, ∏ n ∈ P p, r n))
    (hble : ∀ D, Measurable (b D))
    (cell : ∀ D : Finset ↥F, (∀ p : {p // p ∉ D}, A p) → Set (Z D))
    (hcell : ∀ D x, MeasurableSet (cell D x)) (hdis : ∀ D, Pairwise (Disjoint on cell D))
    (law : ∀ D : Finset ↥F, (∀ p : ↥D, A p) → Measure (Y D))
    [∀ D x, IsProbabilityMeasure (law D x)]
    (t : W) (g : ∀ D, Y D → Z D → ℂ) (hg : ∀ D w z, ‖g D w z‖ ≤ C)
    (hint : ∀ (D : Finset ↥F) (x : ∀ p : ↥D, A p) (y : ∀ p : {p // p ∉ D}, A p),
      Integrable (fun w ↦ ∫ z in cell D y ∩ b D ⁻¹' Metric.closedBall (t - a D w) R,
        g D w z ∂((ρ : ℝ≥0∞) • η D)) (law D x))
    (htest : ∀ (D : Finset ↥F) (x : ∀ p : ↥D, A p) (y : ∀ p : {p // p ∉ D}, A p),
      (↑(∏ p : {p // p ∉ D}, m p (y p)) : ℂ) *
        f ((Equiv.piEquivPiSubtypeProd (· ∈ D) A).symm (x, y)) =
        ∫ w, (∫ z in cell D y ∩ b D ⁻¹' Metric.closedBall (t - a D w) R,
          g D w z ∂((ρ : ℝ≥0∞) • η D)) ∂law D x) :
    UnitaryContactBox m f
      (C * (M / ENNReal.ofReal (Real.exp (-∑' n, ‖Real.log (r n)‖))).toReal) := by
  let c := ENNReal.ofReal (Real.exp (-∑' n, ‖Real.log (r n)‖))
  have hc : 0 < c := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hl (D) : c ≤ μ D (L D) := by
    rw [hL]
    exact ENNReal.ofReal_le_ofReal (unitary_contact_integral_lower hp hs P hd D)
  -- Split the same unscaled product ω for every D and put ρ on the complement.
  let τ (D) := (ρ : ℝ≥0∞) • η D
  have hsplit (D) : ν.map (e D) = (μ D).prod (τ D) := by
    rw [hν, Measure.map_smul, he]
    ext s hs
    rw [Measure.smul_apply, Measure.prod_apply hs, Measure.prod_apply hs]
    simp only [τ, Measure.smul_apply, smul_eq_mul]
    exact (lintegral_const_mul' _ _ ENNReal.coe_ne_top).symm
  intro D _ x
  let B (w : Y D) := b D ⁻¹' Metric.closedBall (t - a D w) R
  let E (w : Y D) := fun y ↦ cell D y ∩ B w
  let G (y : ∀ p : {p // p ∉ D}, A p) (w : Y D) :=
    ∫ z in E w y, g D w z ∂τ D
  have hB (w) : τ D (B w) ≤ M / c :=
    unitary_contact_complement_bound e hsplit hu h0 hc hl hM hb D (t - a D w)
  have hfin (w) : τ D (B w) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.div_lt_top hM hc.ne').ne (hB w)
  have hE (w y) : τ D (E w y) < ⊤ :=
    lt_of_le_of_lt (measure_mono inter_subset_right) (lt_top_iff_ne_top.mpr (hfin w))
  have hbound (w) : ∑ y, ‖G y w‖ ≤ C * (M / c).toReal := by
    have hpair : Pairwise (Disjoint on E w) :=
      fun _ _ h ↦ (hdis D h).mono inter_subset_left inter_subset_left
    have hmeas (y) : MeasurableSet (E w y) :=
      (hcell D y).inter (hble D measurableSet_closedBall)
    calc
      _ ≤ ∑ y, C * (τ D).real (E w y) :=
        Finset.sum_le_sum fun y _ ↦ norm_setIntegral_le_of_norm_le_const
          (hE w y) (fun z _ ↦ hg D w z)
      _ = C * (τ D).real (⋃ y, E w y) := by
        rw [← Finset.mul_sum, measureReal_iUnion_fintype hpair hmeas (fun y ↦ (hE w y).ne)]
      _ ≤ C * (M / c).toReal := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        exact (measureReal_mono (iUnion_subset fun _ ↦ inter_subset_right) (hfin w)).trans
          (ENNReal.toReal_mono (ENNReal.div_lt_top hM hc.ne').ne (hB w))
  have hi (y) : Integrable (G y) (law D x) := hint D x y
  calc
    _ = ∑ y, ‖∫ w, G y w ∂law D x‖ := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [show (∫ w, G y w ∂law D x) = _ from (htest D x y).symm,
        norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Finset.prod_nonneg fun (p : {p // p ∉ D}) _ ↦ hm p (y p))]
    _ ≤ ∑ y, ∫ w, ‖G y w‖ ∂law D x :=
      Finset.sum_le_sum fun y _ ↦ norm_integral_le_integral_norm _
    _ = ∫ w, ∑ y, ‖G y w‖ ∂law D x := by
      rw [integral_finset_sum _ (fun y _ ↦ (hi y).norm)]
    _ ≤ C * (M / c).toReal := by
      have h := integral_mono (integrable_finset_sum _ fun y _ ↦ (hi y).norm)
        (integrable_const (C * (M / c).toReal)) hbound
      simpa only [integral_const, measureReal_univ_eq_one, one_smul] using h

end Manin
