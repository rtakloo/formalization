import Manin.BigSharpLaw
import Manin.BigSharpShell
import Manin.NilLocalChart

/-! Proposition 11.2. A critical contact on the ambient group supplies
the contraction and the mass on the actual integral fiber. The character
identities use only the subgroup action on the compact quotient. -/

namespace Manin
open MeasureTheory Set

variable {ι X Z D : Type*} {Y : ι → Type*} [MeasurableSpace D]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {M : Subgroup G} [MeasurableSpace (BigQuotient M)]
    {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    (ℓ κ : J → ℝ) (d : BigIntegralBase κ M)

/-- Sufficient local data at one active place. The shell data live on
the ambient tube D₀. The level and phase data live on M. -/
def BigSharpChart (dg : Measure D) (π : Measure X) (x : D → X) (y : D → (∀ v, Y v))
    (H : D → ℝ) (R : Z → X → X) (χ : Z → ℂ) (L : ι → Set (X → X))
    (v : ι) (η : M → Y v) (D₀ : Set G) (dim m : ℕ) (p N E : ℝ) : Prop :=
  ∃ (j : ↥(bigCritical ℓ κ)) (t : ℝ)
    (A : Type) (_ : MeasurableSpace A) (σ : Measure A)
    (b : A × M → D) (r : A → ℝ) (T : M → C(X,X))
    (K : Type) (_ : Field K) (_ : MeasurableSpace K) (_ : MeasurableSub₂ K)
    (f : M → K) (θ : K → ℂ) (O : AddSubgroup K),
    SFinite σ ∧ SFinite d.dm ∧ d.dm.IsHaarMeasure ∧
    Measurable b ∧ (σ.prod d.dm).map b = dg ∧
    IsClosed (M : Set G) ∧ IsCompact D₀ ∧ IsOpen D₀ ∧ D₀ ⊆ bigProjection M ⁻¹' d.U ∧
    (∀ g : M, ∀ z z', z ∈ d.U → z' ∈ d.U →
      ((g : G) * d.σ z ∈ D₀ ↔ (g : G) * d.σ z' ∈ D₀)) ∧
    (∀ g ∈ D₀, d.u g = Pi.single j.val t) ∧
    (∀ a g, Real.log (H (b (a,g))) = r a + ∑ i, ℓ i * bigFiberVector κ d g i) ∧
    (∀ a g h i, i ≠ v → y (b (a,g)) i = y (b (a,h)) i) ∧
    (∀ a g, y (b (a,g)) v = η g) ∧
    Continuous (fun p : M × X => T p.1 p.2) ∧
    (∀ h, MeasurePreserving (T h) π π) ∧ (∀ z, T 1 z = z) ∧
    (∀ g h z, T h (T g z) = T (g*h) z) ∧
    (∀ a g h, T h (x (b (a,g))) = x (b (a,g*h))) ∧
    (∀ h z a, ∃ z', χ z' = χ z ∧ T h (R z a) = R z' (T h a)) ∧
    (∀ i, i ≠ v → ∀ F ∈ L i, ∀ h a, T h (F a) = F (T h a)) ∧
    Measurable f ∧ Measurable (bigSharp d.σ d.sectionLaw f) ∧
    MeasurableSet (O : Set K) ∧ Measurable θ ∧
    NilLayerAt T R χ (L v) θ f O ∧
    BigSharpResidue d.η D₀ θ (bigSharp d.σ d.sectionLaw f) O dim m p N E

variable {dg : Measure D} {π : Measure X} [IsProbabilityMeasure π]
    {x : D → X} {y : D → (∀ v, Y v)} {H : D → ℝ}
    {R : Z → X → X} {χ : Z → ℂ} {L : ι → Set (X → X)}
    {v : ι} {η : M → Y v} {D₀ : Set G} {dim m : ℕ} {p N E : ℝ}

theorem big_tube_of_sharp_chart {A C : ℝ}
    (hH : ∀ g, 0 < H g)
    (hp : 2 ≤ p) (hlarge : 4 * (2*C + 2*m) ≤ p) (hm : 0 < m)
    (hN : 0 < p ^ (dim - 1)) (ha : (2*A)^2 ≤ p)
    (hn : |N - p ^ (dim - 1)| ≤ A * p ^ (dim - 1) * Real.sqrt p⁻¹)
    (hC : 0 ≤ C) (hb : E ≤ C * p ^ (dim - 1) / p)
    (h : BigSharpChart ℓ κ d dg π x y H R χ L v η D₀ dim m p N E) :
    let S := {g : M | (g : G) * d.σ d.y ∈ D₀}
    let ν := bigBaseWeight ℓ κ d.dm (bigFiberVector κ d)
    MeasurableSet S ∧ ν.real S = N * (p - 1) / p ^ (dim + 1) ∧
      ∀ bad, NilTubeAt dg π x y H R χ L bad (1 / 2) v η S := by
  intro S ν
  letI : BorelSpace M := Subtype.borelSpace (M : Set G)
  letI : SecondCountableTopology M :=
    (Topology.IsEmbedding.subtypeVal (p := fun x => x ∈ M)).secondCountableTopology
  obtain ⟨j,t,A',_,σ,b,r,T,K,_,_,_,f,θ,O,hs,hd,hh,hb',hmap,hM,hc,ho,hbase,hstab,
    ht,hlog,hy,hη,hT,hπ,h1,hprod,hact,hphase,hcomm,hf,hF,hO,hθ,hl,hr⟩ := h
  have hSc : IsCompact S := hM.isClosedEmbedding_subtypeVal.isCompact_preimage
    ((Homeomorph.mulRight (d.σ d.y)).isCompact_preimage.mpr hc)
  have hSo : IsOpen S :=
    ho.preimage (continuous_subtype_val.mul (continuous_const (y := d.σ d.y)))
  obtain ⟨hmass,hcond,_,hpush⟩ :=
    big_sharp_critical ℓ κ d ho.measurableSet hbase hstab j t ht f hf hF
  obtain ⟨hraw,hsh⟩ :=
    big_sharp_shell hcond hpush hF hf hO hθ hl hp hlarge hm hN ha hn hC hb hr
  have hu (g : M) (hg : g ∈ S) : bigFiberVector κ d g = Pi.single j.val t := ht _ hg
  obtain ⟨B,hB⟩ := exists_tube_representation π hπ h1 hprod
  refine ⟨hSo.measurableSet,?_,fun bad =>
    nil_tube_of_shell_action B hb' hmap hSc hSo ?_ hy hη hT hB ?_ hphase
      (fun i _ => hcomm i) hsh⟩
  · exact (congrArg ENNReal.toReal hmass).trans hraw
  · intro a g hg k hk
    have he : Real.log (H (b (a,g))) = Real.log (H (b (a,k))) := by
      rw [hlog,hlog,hu g hg,hu k hk]
    simpa only [Real.exp_log (hH _)] using congrArg Real.exp he
  · intro a g k
    rw [hact,mul_inv_cancel_left]

end Manin
