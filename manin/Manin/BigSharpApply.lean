import Manin.BigSharpChart
import Manin.BigSharpFamily

/-! Proposition 11.2. The local subgroup and its ambient group are fixed
at every place. The pole, splitting field, and residue charts may depend
on the character. A chart is needed only at sufficiently large split places. -/

namespace Manin
open MeasureTheory Filter Asymptotics Set

variable {K A : Type} [Field K] [NumberField K]
    {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J] (ℓ κ : J → ℝ)
    {G : NilPlace K A → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
    [∀ v, IsTopologicalGroup (G v)] [∀ v, SecondCountableTopology (G v)]
    [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    (M : ∀ v, Subgroup (G v)) [∀ v, MeasurableSpace (BigQuotient (M v))]
    {X Z : Type*} {D : Type} [MeasurableSpace D]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {Y : NilPlace K A → Type*}

/-- The two point counts and a family of ambient contact charts. The
given local law need only agree with the tilted Haar law where a chart
is used. The order of the pole and dimension are fixed for this family. -/
def BigSharpPlaces (dg : Measure D) (π : Measure X) (x : D → X)
    (y : D → (∀ v, Y v)) (H : D → ℝ) (R : Z → X → X) (χ : Z → ℂ)
    (L : NilPlace K A → Set (X → X)) (μ : ∀ v, Measure (M v))
    (η : ∀ v, M v → Y v) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra K E) (_ : IsGalois ℚ E)
    (dim m : ℕ) (N B : NilPlace K A → ℝ),
    1 ≤ dim ∧ 0 < m ∧
    (fun v : nilOverPrimes K A (nilSplitPrimes E) => N v - nilNorm v.val ^ (dim - 1))
      =O[cofinite] (fun v : nilOverPrimes K A (nilSplitPrimes E) =>
        nilNorm v.val ^ (dim - 1) * Real.sqrt (nilNorm v.val)⁻¹) ∧
    (fun v : nilOverPrimes K A (nilSplitPrimes E) => B v) =O[cofinite]
      (fun v : nilOverPrimes K A (nilSplitPrimes E) => nilNorm v.val ^ (dim - 1) / nilNorm v.val) ∧
    ∀ᶠ v : nilOverPrimes K A (nilSplitPrimes E) in cofinite,
      ∃ (b : BigIntegralBase κ (M v)) (D₀ : Set (G v)),
        μ v = bigBaseWeight ℓ κ b.dm (bigFiberVector κ b) ∧
        BigSharpChart ℓ κ b dg π x y H R χ L v (η v) D₀ dim m (nilNorm v.val) (N v) (B v)

variable [Fintype A] {dg : Measure D} {π : Measure X} [IsProbabilityMeasure π]
    {x : D → X} {y : D → (∀ v, Y v)} {H : D → ℝ}
    {R : Z → X → X} {χ : Z → ℂ} {L : NilPlace K A → Set (X → X)}
    {μ : ∀ v, Measure (M v)} {η : ∀ v, M v → Y v}

theorem big_split_of_sharp_charts (E : Type) [Field E] [NumberField E] [Algebra K E]
    [IsGalois ℚ E] {dim m : ℕ} {N B : NilPlace K A → ℝ}
    (hH : ∀ g, 0 < H g) (hdim : 1 ≤ dim) (hm : 0 < m)
    (hω : (fun v : nilOverPrimes K A (nilSplitPrimes E) => (μ v).real univ - 1) =O[cofinite]
      (fun v : nilOverPrimes K A (nilSplitPrimes E) => (nilNorm v.val)⁻¹))
    (hN : (fun v : nilOverPrimes K A (nilSplitPrimes E) => N v - nilNorm v.val ^ (dim - 1))
      =O[cofinite] (fun v : nilOverPrimes K A (nilSplitPrimes E) =>
        nilNorm v.val ^ (dim - 1) * Real.sqrt (nilNorm v.val)⁻¹))
    (hB : (fun v : nilOverPrimes K A (nilSplitPrimes E) => B v) =O[cofinite]
      (fun v : nilOverPrimes K A (nilSplitPrimes E) => nilNorm v.val ^ (dim - 1) / nilNorm v.val))
    (hl : ∀ᶠ v : nilOverPrimes K A (nilSplitPrimes E) in cofinite,
      ∃ (b : BigIntegralBase κ (M v)) (D₀ : Set (G v)),
        μ v = bigBaseWeight ℓ κ b.dm (bigFiberVector κ b) ∧
        BigSharpChart ℓ κ b dg π x y H R χ L v (η v) D₀ dim m (nilNorm v.val) (N v) (B v)) :
    NilSplitTubes (O := fun v => ↥(M v)) dg π x y H R χ L μ η := by
  classical
  let good (v : NilPlace K A) (S : Set (M v)) : Prop :=
    ∃ (b : BigIntegralBase κ (M v)) (D₀ : Set (G v)),
      S = {g : M v | (g : G v) * b.σ b.y ∈ D₀} ∧
      μ v = bigBaseWeight ℓ κ b.dm (bigFiberVector κ b) ∧
      BigSharpChart ℓ κ b dg π x y H R χ L v (η v) D₀ dim m (nilNorm v) (N v) (B v)
  let S (v : NilPlace K A) := if h : ∃ s, good v s then h.choose else ∅
  refine big_split_of_sharp_primes (O := fun v => ↥(M v)) (N := N) (J := B) (S := S)
    E hdim hm hω hN hB ?_
  filter_upwards [hl] with v hv
  have hex : ∃ s, good v s := by
    obtain ⟨b,D₀,hμ,hc⟩ := hv
    exact ⟨_,b,D₀,rfl,hμ,hc⟩
  have hs : good v (S v) := by
    rw [show S v = hex.choose from dif_pos hex]
    exact hex.choose_spec
  obtain ⟨b,D₀,hs',hμ,hc⟩ := hs
  intro a c hp hlarge hm' hpos ha hn hcn hb
  rw [hs',hμ]
  exact big_tube_of_sharp_chart ℓ κ b hH hp hlarge hm' hpos ha hn hcn hb hc

/-- Apply the same total mass estimate to each splitting field selected
by the character. This form supplies the split hypothesis on a fiber. -/
theorem big_split_of_sharp_places (hH : ∀ g, 0 < H g)
    (hω : ∀ P : Set (NilPlace K A),
      (fun v : P => (μ v).real univ - 1) =O[cofinite] (fun v : P => (nilNorm v.val)⁻¹))
    (h : BigSharpPlaces ℓ κ M dg π x y H R χ L μ η) :
    NilSplitTubes (O := fun v => ↥(M v)) dg π x y H R χ L μ η := by
  obtain ⟨E,_,_,_,_,dim,m,N,B,hdim,hm,hN,hB,hl⟩ := h
  exact big_split_of_sharp_charts ℓ κ M E (N := N) (B := B) hH hdim hm (hω _) hN hB hl

end Manin
