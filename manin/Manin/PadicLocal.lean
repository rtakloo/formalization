import Manin.PadicApplication
import Manin.PadicCompactTube
import Manin.NilLocalChart
import Manin.MetricSupport

/-! Corollary 6.4. The same unscaled residue disks give the topological,
height and distribution inputs of the local operator argument. -/
namespace Manin
open MeasureTheory Set

variable {D W ι X Z : Type*} {Y : ι → Type*} {G : Type}
    [MeasurableSpace D] [MeasurableSpace G] [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace X] [MeasurableSpace X]
    [Group G] [TopologicalSpace G] [T2Space G] [BorelSpace G]
    {π : Measure X} {dg : Measure D} {ω : Measure G}
    {u : D → W} {w : G → W} {κ : W → ℝ} {U : Set G}
    {x : D → X} {y : D → (∀ i, Y i)} {v : ι} {η : G → Y v}
    {R : Z → X → X} {χ : Z → ℂ} {L : ι → Set (X → X)}
    {p d m : ℕ} [Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    {P : Type} [Fintype P] {A : P → Set G} {S : P → Set ℤ_[p]}
    {c : P → PadicTangents p d × ℤ_[p] → G} {l : P → G → PadicTangents p d × ℤ_[p]}
    {θ : AddChar ℚ_[p] ℂ} {f : G → ℚ_[p]}

theorem nil_local_chart_of_disks {B : Type} [MeasurableSpace B]
    (σ : Measure B) [SFinite σ] (μ : Measure G) [SFinite μ] [μ.IsHaarMeasure]
    (b : B × G → D) (r : B → W) (T : G → C(X,X))
    (hb : Measurable b) (hmap : (σ.prod μ).map b = dg)
    (hω : ω = μ.withDensity (fun g => ENNReal.ofReal (Real.exp (-κ (w g)))))
    (hk : Continuous fun g => κ (w g))
    (hu : ∀ a g, u (b (a,g)) = r a + w g)
    (hy : ∀ a g t i, i ≠ v → y (b (a,g)) i = y (b (a,t)) i)
    (hη : ∀ a g, y (b (a,g)) v = η g)
    (hT : Continuous (fun q : G × X => T q.1 q.2))
    (hπ : ∀ t, MeasurePreserving (T t) π π) (h1 : ∀ z, T 1 z = z)
    (hprod : ∀ g t z, T t (T g z) = T (g*t) z)
    (hact : ∀ a g t, T t (x (b (a,g))) = x (b (a,g*t)))
    (hphase : ∀ t z a, ∃ z', χ z' = χ z ∧ T t (R z a) = R z' (T t a))
    (hcomm : ∀ i, i ≠ v → ∀ F ∈ L i, ∀ t a, T t (F a) = F (T t a))
    (E : Finset P) (hd : 1 ≤ d) (hm : 0 < m) (hlt : m < p)
    (hθ : ∀ x, θ x = 1 ↔ ‖x‖ ≤ 1) (hf : Continuous f)
    (hl : NilLayerAt T R χ (L v) θ f (PadicInt.subring p).toAddSubgroup)
    (hU : U = ⋃ i, padicContact (A i) (l i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (ha : ∀ i, IsOpen (A i)) (hcoord : ∀ i, ContinuousOn (fun x => (l i x).2) (A i))
    (hc : ∀ i, ContinuousOn (c i) (Set.univ ×ˢ padicOrderOne p))
    (h : ∀ i, PadicDisk ω (A i) (padicTangentMeasure (padicHaar p) d)
      (padicHaar p) (c i) (l i) (S i))
    (e : W) (hw : ∀ i g, g ∈ A i → (l i g).2 ≠ 0 → w g = Real.log ‖(l i g).2‖⁻¹ • e)
    (hB : ∀ i ∉ E, ∃ (F : PadicTangents p d → ℤ_[p] → ℤ_[p]) (a : ZMod p), a ≠ 0 ∧
      (∀ y, PadicNumerator (F y)) ∧ (∀ y, PadicInt.toZMod (F y 0) = a) ∧
      ∀ g ∈ padicContact (A i) (l i), f g =
        (F (l i g).1 (l i g).2 : ℚ_[p]) / ((l i g).2 : ℚ_[p]) ^ m) :
    NilLocalChart dg π x y u κ R χ L v η ω w U d m p (Fintype.card P) E.card := by
  haveI : ω.IsOpenPosMeasure := by
    rw [hω]
    exact openPos_of_metricDensity μ (Real.continuous_exp.comp hk.neg) (fun _ => Real.exp_pos _)
  obtain ⟨hcomp,ho⟩ := padic_compact_open_tube hU ha hcoord hc h
  have hw' (g : G) (hg : g ∈ U) : w g = Real.log p • e := by
    rw [hU,Set.mem_iUnion] at hg
    obtain ⟨i,hi⟩ := hg
    have he := (padic_order_one_norm _).mp hi.2
    have hn := norm_ne_zero_iff.mp (he.trans_ne (inv_ne_zero
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)))
    rw [hw i g hi.1 hn,he,inv_inv]
  exact ⟨B,inferInstance,σ,μ,b,r,T,inferInstance,inferInstance,inferInstance,hb,hmap,hω,
    hcomp,ho,fun g hg t ht => (hw' g hg).trans (hw' t ht).symm,hu,hy,hη,hT,hπ,h1,hprod,
    hact,hphase,hcomm,nil_residue_of_disks E hd hm hlt hθ hf hl hU hdis h hB⟩

end Manin
