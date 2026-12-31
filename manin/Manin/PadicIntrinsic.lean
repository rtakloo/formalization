import Manin.LocalDiskTransport
import Manin.PadicDisk
import Manin.PadicPuncture

/-! Lemma 6.3. The metric identity on a punctured residue fiber
produces the ambient maps needed in the local character calculation. -/
namespace Manin
open MeasureTheory Set
open scoped ENNReal

variable {p : ℕ} [Fact p.Prime] {Y D : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    {μ : Measure D} {A : Set D} {ν : Measure Y} [SFinite ν] {σ : Measure ℤ_[p]} [SFinite σ]

theorem padic_disk_of_intrinsic [Nonempty Y] (hA : IsOpen A)
    (E : ↥((univ : Set Y) ×ˢ padicPunctured p) ≃ₜ ↥A)
    {ρ : ↥((univ : Set Y) ×ˢ padicPunctured p) → ℝ≥0∞} (hρ : ∀ q, ρ q = 1)
    (hlaw : (((ν.prod σ).comap (Subtype.val : ↥((univ : Set Y) ×ˢ padicPunctured p) → _)).withDensity ρ).map
      (fun q => (E q : D)) = μ.restrict A) :
    ∃ (c : Y × ℤ_[p] → D) (l : D → Y × ℤ_[p]),
      PadicDisk μ A ν σ c l (padicPunctured p) ∧
      ContinuousOn c (univ ×ˢ padicOrderOne p) ∧ ContinuousOn l A ∧
      (∀ q : ↥((univ : Set Y) ×ˢ padicPunctured p), c q = (E q : D)) ∧
      (∀ x : ↥A, l x = (E.symm x : Y × ℤ_[p])) ∧
      (∀ x ∈ A, c (l x) = x) := by
  have hm : MeasurableSet ((univ : Set Y) ×ˢ padicPunctured p) := MeasurableSet.univ.prod (padicPunctured_measurable p)
  obtain ⟨y⟩ := ‹Nonempty Y›
  have hne : ((univ : Set Y) ×ˢ padicPunctured p).Nonempty :=
    ⟨(y,(p : ℤ_[p])),mem_univ _,by change PadicInt.toZMod (p : ℤ_[p]) = 0; simp, (PadicInt.prime_p (p := p)).ne_zero⟩
  obtain ⟨c,l,hc,hl,hcu,hlv,he,hf,_,_,hi,hj⟩ := exists_local_extension hm hA.measurableSet hne E
  refine ⟨c,l,⟨padicOrderOne_subset_punctured p,hA.measurableSet,hc,hl,?_,?_,?_⟩,
    hcu.mono (Set.prod_mono_right (padicOrderOne_subset_punctured p)),hlv,he,hf,hj⟩
  · intro q hq
    let t : ↥((univ : Set Y) ×ˢ padicPunctured p) := ⟨q,mem_univ _,hq⟩
    rw [show c q = (E t : D) from he t]
    exact (E t).property
  · exact fun q hq => hi q ⟨mem_univ _,hq⟩
  · have H := local_disk_transport hm hc E he hρ hlaw
    rwa [← Measure.prod_restrict,Measure.restrict_univ] at H

end Manin
