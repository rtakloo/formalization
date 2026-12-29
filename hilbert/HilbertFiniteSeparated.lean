import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Complex.Basic

/-! §25, v1 lines 5700–5735. Pair the separate multiplicative and
additive coordinates at any finite stage. The local additive measure
is arbitrary, so its normalization is retained exactly. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory MeasurableSpace Set
variable {ι : Type} [Fintype ι] (K : ι → Type) [∀ i, GroupWithZero (K i)]
  [∀ i, MeasurableSpace (K i)] [∀ i, MeasurableSingletonClass (K i)]

def mixedFinitePair (x : (∀ i, (K i)ˣ) × (∀ i, K i)) (i : ι) : K i × K i :=
  ((x.1 i).val, x.2 i)

omit [Fintype ι] in
theorem mixed_finite_val_emb (i : ι) : MeasurableEmbedding (Units.val : (K i)ˣ → K i) := by
  refine ⟨fun _ _ h => Units.ext h, fun _ h => ⟨_, h, rfl⟩, ?_⟩
  rintro _ ⟨s,hs,rfl⟩
  rw [image_preimage_eq_inter_range, show range (Units.val : (K i)ˣ → K i) = {0}ᶜ from
    Set.ext fun z => ⟨by rintro ⟨u,rfl⟩; exact u.ne_zero, fun h => ⟨Units.mk0 z h,rfl⟩⟩]
  exact hs.inter (measurableSet_singleton _).compl

theorem mixed_finite_pair_emb : MeasurableEmbedding (mixedFinitePair K) := by
  choose v hv hi using fun i => (mixed_finite_val_emb K i).exists_measurable_extend
    measurable_id (fun _ => ⟨1⟩)
  let r := fun p : ∀ i, K i × K i => (fun i => v i (p i).1, fun i => (p i).2)
  refine MeasurableEmbedding.of_measurable_inverse (g := r) ?_ ?_ ?_ ?_
  · exact measurable_pi_lambda _ fun i =>
      ((mixed_finite_val_emb K i).measurable.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
  · have he : range (mixedFinitePair K) =
        univ.pi (fun i => ({0}ᶜ : Set (K i)) ×ˢ (univ : Set (K i))) := by
      ext p
      constructor
      · rintro ⟨x,rfl⟩ i _
        exact ⟨(x.1 i).ne_zero,mem_univ _⟩
      intro hp
      exact ⟨(fun i => Units.mk0 (p i).1 (hp i (mem_univ i)).1,fun i => (p i).2),rfl⟩
    rw [he]
    exact MeasurableSet.univ_pi fun i => (measurableSet_singleton _).compl.prod MeasurableSet.univ
  · exact (measurable_pi_lambda _ fun i => (hv i).comp (measurable_pi_apply i).fst).prodMk
      (measurable_pi_lambda _ fun i => (measurable_pi_apply i).snd)
  intro x
  exact Prod.ext (funext fun i => congrFun (hi i) (x.1 i)) rfl

variable (ν : ∀ i, Measure (K i)ˣ) (η : ∀ i, Measure (K i))
    [∀ i, SigmaFinite (ν i)] [∀ i, SigmaFinite (η i)]

theorem mixed_finite_pair_preserving :
    MeasurePreserving (mixedFinitePair K) ((Measure.pi ν).prod (Measure.pi η))
      (Measure.pi fun i => (((ν i).map Units.val).restrict {0}ᶜ).prod (η i)) := by
  have h := (mixed_finite_pair_emb K).measurable
  let m := fun i => ((ν i).map Units.val).restrict ({0}ᶜ : Set (K i))
  haveI : ∀ i, SigmaFinite ((ν i).map Units.val) :=
    fun i => (mixed_finite_val_emb K i).sigmaFinite_map
  haveI : ∀ i, SigmaFinite (m i) := fun i => by unfold m; infer_instance
  refine ⟨h, (Measure.pi_eq_generateFrom (fun _ => generateFrom_prod)
    (fun _ => isPiSystem_prod) (fun i => (m i).toFiniteSpanningSetsIn.prod
      (η i).toFiniteSpanningSetsIn) ?_).symm⟩
  intro s hs
  choose a ha b hb eq using hs
  have ha' : ∀ i, MeasurableSet (a i) := ha
  have hb' : ∀ i, MeasurableSet (b i) := hb
  rw [← funext eq, Measure.map_apply h (MeasurableSet.univ_pi fun i => (ha' i).prod (hb' i))]
  have hp : mixedFinitePair K ⁻¹' (univ.pi fun i => a i ×ˢ b i) =
      (univ.pi fun i => Units.val ⁻¹' a i) ×ˢ (univ.pi b) := by
    ext x
    simp [Set.mem_pi,mixedFinitePair,forall_and]
  rw [hp,Measure.prod_prod,Measure.pi_pi,Measure.pi_pi,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i _
  have hz : (Units.val : (K i)ˣ → K i) ⁻¹' {0}ᶜ = univ :=
    Set.eq_univ_of_forall fun u => u.ne_zero
  rw [Measure.prod_prod]
  unfold m
  rw [(mixed_finite_val_emb K i).restrict_map,hz,Measure.restrict_univ,
    Measure.map_apply (mixed_finite_val_emb K i).measurable (ha' i)]

theorem mixed_finite_separated (g : (∀ i, K i × K i) → ℂ) :
    let μ := (Measure.pi ν).prod (Measure.pi η)
    let ρ := Measure.pi fun i => (((ν i).map Units.val).restrict {0}ᶜ).prod (η i)
    (Integrable (g ∘ mixedFinitePair K) μ ↔ Integrable g ρ) ∧
    (∫ p, g (mixedFinitePair K p) ∂μ) = (∫ p, g p ∂ρ) ∧
    (∫ p, ‖g (mixedFinitePair K p)‖ ∂μ) = (∫ p, ‖g p‖ ∂ρ) := by
  have h := mixed_finite_pair_preserving K ν η
  have e := mixed_finite_pair_emb K
  exact ⟨h.integrable_comp_emb e, h.integral_comp e g, h.integral_comp e (fun x => ‖g x‖)⟩

end QuadraticTwists.Hilbert.Hecke
