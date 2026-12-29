import HilbertRealMajorant
import Mathlib.MeasureTheory.Integral.Pi

/-! §24. Multiply local integrable bounds over the real places.
This statement concerns the product measure, prior to global Haar matching. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Finset

variable {V : Type} [Fintype V]

theorem PairMajorant.pi {G : V → Type} [∀ j, Group (G j)] [∀ j, TopologicalSpace (G j)]
    [∀ j, MeasurableSpace (G j)] (μ : ∀ j, Measure (G j)) [hs : ∀ j, SigmaFinite (μ j)]
    (f : ∀ j, G j → ℂ) (h : ∀ j, PairMajorant (μ j) (f j)) :
    PairMajorant (Measure.pi μ) (fun g => ∏ j, f j (g j)) := by
  intro C hc
  let p := fun j (z : (∀ i, G i) × (∀ i, G i)) => (z.1 j,z.2 j)
  have hp (j : V) : Continuous (p j) :=
    ((continuous_apply j).comp continuous_fst).prodMk ((continuous_apply j).comp continuous_snd)
  choose M hM hm using (fun j => h j _ (hc.image (hp j)))
  letI : ∀ j, MeasureSpace (G j) := fun j => ⟨μ j⟩
  letI : ∀ j, SigmaFinite (volume : Measure (G j)) := hs
  refine ⟨_,Integrable.fintype_prod_dep (f := M) hM,?_⟩
  intro z hz g
  rw [norm_prod]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ =>
    hm j (p j z) (Set.mem_image_of_mem (p j) hz) (g j))

attribute [local instance] realPGLMeas realPGLBorel

/-- The radial function is strictly positive on both components.
Its superlevel sets exhaust the group without any topology assumption
on the measure beyond the Borel structure and left invariance. -/
theorem radial_sigma {μ : Measure RealPGL} [μ.IsMulLeftInvariant]
    {n : ℕ} (hn : 3 ≤ n) (even : Even (n+1))
    (kl : Integrable (realTestPGL n even) μ) : SigmaFinite μ := by
  have hi := radial_integrable hn even kl
  let A := fun m : ℕ => {g : RealPGL | 1 / (m+1:ℝ) ≤ (realHeight g)⁻¹^(n+1)}
  refine ⟨⟨⟨A,fun _ => Set.mem_univ _,fun m => hi.measure_ge_lt_top (by positivity),?_⟩⟩⟩
  apply Set.eq_univ_of_forall
  intro g
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (pow_pos (inv_pos.mpr (height_pos g)) (n+1))
  exact Set.mem_iUnion.mpr ⟨m,hm.le⟩

theorem real_product_majorant (μ : V → Measure RealPGL) [∀ j, (μ j).IsMulLeftInvariant]
    (n : V → ℕ) (hn : ∀ j, 3 ≤ n j) (even : ∀ j, Even (n j+1))
    (kl : ∀ j, Integrable (realTestPGL (n j) (even j)) (μ j)) :
    PairMajorant (Measure.pi μ) (fun g => ∏ j, realTestPGL (n j) (even j) (g j)) := by
  letI : ∀ j, SigmaFinite (μ j) := fun j => radial_sigma (hn j) (even j) (kl j)
  exact PairMajorant.pi μ (fun j => realTestPGL (n j) (even j))
    (fun j => real_majorant (hn j) (even j) (kl j))

theorem real_product_cont (n : V → ℕ) (even : ∀ j, Even (n j+1)) :
    Continuous (fun g : V → RealPGL => ∏ j, realTestPGL (n j) (even j) (g j)) :=
  continuous_finset_prod _ fun j _ => (realTest_cont (n j) (even j)).comp (continuous_apply j)

end QuadraticTwists.Hilbert.Hecke
