import Manin.NilLocalChart
import Manin.NilSplitTubes
import Manin.TubeSize

/-! Corollary 6.4. A family of local models for one character yields
the split tube input. All place exclusions are independent of the test. -/
namespace Manin
open MeasureTheory Filter Asymptotics Set
open scoped Classical

variable {ι X Z W : Type*} {D : Type} {Y : ι → Type*} {O : ι → Type}
    [∀ v, Group (O v)] [∀ v, TopologicalSpace (O v)] [∀ v, SecondCountableTopology (O v)]
    [∀ v, MeasurableSpace (O v)] [∀ v, BorelSpace (O v)]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace D] {π : Measure X} [IsProbabilityMeasure π]
    {x : D → X} {y : D → (∀ v, Y v)} {dg : Measure D}
    {R : Z → X → X} {L : ι → Set (X → X)} {χ : Z → ℂ}
    [Add W] {u : D → W} {κ : W → ℝ} {w : ∀ v, O v → W}
    {η : ∀ v, O v → Y v} {μ : ∀ v, Measure (O v)}

/-- The three counting inputs refer to raw total mass, points of one
component and its exceptional points, respectively. -/
def NilResidueFamily (dg : Measure D) (π : Measure X)
    (x : D → X) (y : D → (∀ v, Y v)) (u : D → W) (κ : W → ℝ) (R : Z → X → X)
    (χ : Z → ℂ) (L : ι → Set (X → X)) (μ : ∀ v, Measure (O v)) (η : ∀ v, O v → Y v)
    (w : ∀ v, O v → W) : Prop :=
  ∃ (P : Set ι) (Q : Set ℕ) (d m : ℕ) (q N J : ι → ℝ) (U : ∀ v, Set (O v)),
    (¬ Summable (fun p : Q => (p.val : ℝ)⁻¹)) ∧ 1 ≤ d ∧ 0 < m ∧
    (∀ᶠ r : Q in cofinite, ∃ v : P, q v = (r.val : ℝ)) ∧
    Tendsto (fun v : P => q v) cofinite atTop ∧
    (fun v : P => (μ v).real univ - 1) =O[cofinite] (fun v : P => (q v)⁻¹) ∧
    (fun v : P => N v - q v ^ (d - 1)) =O[cofinite]
      (fun v : P => q v ^ (d - 1) * Real.sqrt (q v)⁻¹) ∧
    (fun v : P => J v) =O[cofinite] (fun v : P => q v ^ (d - 1) / q v) ∧
    ∀ᶠ v : P in cofinite, NilLocalChart dg π x y u κ R χ L v (η v) (μ v) (w v)
      (U v) d m (q v) (N v) (J v)

theorem nil_split_of_residues (h : NilResidueFamily dg π x y u κ R χ L μ η w) :
    NilSplitTubes dg π x y u R χ L μ η := by
  obtain ⟨P,Q,d,m,q,N,J,U,hQ,hd,hm,hp,hq,hω,hN,hJ,hl⟩ := h
  obtain ⟨A,C,hC,hs⟩ := nil_shell_sizes (p := fun v : P => q v) (N := fun v => N v)
    (E := fun v => J v) (d := d) m hq hN hJ
  let good := fun v => v ∈ P ∧ MeasurableSet (U v) ∧
    (μ v).real (U v) = N v * (q v - 1) / q v ^ (d + 1) ∧
    ∀ bad, NilTubeAt dg π x y u R χ L bad (1 / 2) v (η v) (U v)
  have hg : ∀ᶠ v : P in cofinite, good v := by
    filter_upwards [hs,hl] with v hv hmodel
    obtain ⟨hp',hlg,hpos,ha,hn,hb⟩ := hv
    exact ⟨v.property,nil_tube_of_chart hp' hlg hm hpos ha hn hC hb hmodel⟩
  let bad := (eventually_cofinite.mp hg).toFinset.image Subtype.val
  let V := fun v => if good v then U v else ∅
  refine ⟨P,Q,d,q,N,V,1/2,bad,hQ,hd,hp,hq,hω,hN,?_,?_,?_,by norm_num,by norm_num,?_⟩
  · filter_upwards [hg] with v hv
    exact ⟨U v,by simp [V,hv],hv.2.1,hv.2.2.1⟩
  · intro v
    by_cases hv : good v
    · simpa only [V,if_pos hv] using hv.2.1
    · simp [V,hv]
  · intro v hv
    exact if_neg (fun h => hv h.1)
  · intro v hv hb
    have hx : good v := by
      by_contra hnot
      exact hb (Finset.mem_image.mpr ⟨⟨v,hv⟩,(eventually_cofinite.mp hg).mem_toFinset.mpr hnot,rfl⟩)
    rw [show V v = U v from if_pos hx]
    exact hx.2.2.2 bad

end Manin
