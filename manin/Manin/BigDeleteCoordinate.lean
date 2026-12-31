import Manin.BigDeleteProduct
import Manin.BigArithmeticLaw
import Manin.BigPrefixFinite

/-! Theorem 10.1. Enlarge the exceptional set to contain one prescribed
place. The law of the other height coordinates is obtained by subtraction,
so a measurable inverse to the presentation is unnecessary. -/
namespace Manin
open MeasureTheory Set IsDedekindDomain
open scoped Classical NumberField

variable {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {J : Type*} {w : D → J → ℝ}

theorem big_delete_coordinate {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] (dx : ∀ i, Measure (X i)) [∀ i, SigmaFinite (dx i)]
    {u : ∀ i, X i → J → ℝ} {r : ∀ i, D → X i}
    {Z : Type*} [MeasurableSpace Z] {m : Measure Z} [SFinite m]
    {p : Z × (∀ i, X i) → D} {a : Z → J → ℝ}
    (hp : Measurable p) (hμ : μ = (m.prod (Measure.pi dx)).map p)
    (ha : Measurable a) (hu : ∀ i, Measurable (u i))
    (hw : Measurable w) (hr : ∀ i, Measurable (r i))
    (hs : ∀ x, w (p x) = a x.1 + ∑ j, u j (x.2 j))
    (hx : ∀ x j, r j (p x) = x.2 j) (k : I) :
    ∃ ν : Measure (J → ℝ), SFinite ν ∧
      μ.map (fun g => (r k g,w g - u k (r k g))) = (dx k).prod ν := by
  letI : Unique {i // i = k} := ⟨⟨⟨k,rfl⟩⟩,fun i => Subtype.ext i.property⟩
  letI : Fintype {i // i = k} := Subtype.fintype (fun i => i = k)
  let b : (∀ i : {i // i ≠ k}, X i) × Z → J → ℝ :=
    fun x => a x.2 + ∑ i : {i // i ≠ k}, u i (x.1 i)
  have hb : Measurable b := (ha.comp measurable_snd).add
    (Finset.measurable_sum _ fun i _ => (hu i).comp ((measurable_pi_apply i).comp measurable_fst))
  refine big_delete_product dx k hp hμ ((hr k).prodMk (hw.sub ((hu k).comp (hr k)))) hb ?_
  intro z x
  dsimp only
  rw [hx,hs,← Fintype.sum_subtype_add_sum_subtype (fun i => i = k) (fun i => u i (x i)),
    Fintype.sum_unique]
  change (x k,a z + (u k (x k) + ∑ i : {i // i ≠ k}, u i (x i)) - u k (x k)) =
    (x k,a z + ∑ i : {i // i ≠ k}, u i (x i))
  exact Prod.ext rfl (by dsimp; abel)

variable {K A : Type} [Field K] [NumberField K] [Fintype A]
    [Fintype J] [Nonempty J] [DecidableEq J] {ℓ κ : J → ℝ}
    {F : ↥(bigCritical ℓ κ) → Type} [∀ j, Field (F j)] [∀ j, NumberField (F j)]
    [∀ j, Algebra K (F j)] {X : NilPlace K A → Type} [∀ i, Group (X i)]
    [∀ i, TopologicalSpace (X i)] [∀ i, IsTopologicalGroup (X i)]
    [∀ i, SecondCountableTopology (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {dx P : ∀ i, Measure (X i)} [∀ i, (dx i).IsMulLeftInvariant] [∀ i, SigmaFinite (dx i)]
    {u : ∀ i, X i → J → ℝ} {r : ∀ i, D → X i} {H : D → ℝ}
    (d : BigPlaceData ℓ κ F dx P u μ w H r)

include d in
theorem big_delete_at (v : NilPlace K A) :
    ∃ ν : Measure (J → ℝ), SFinite ν ∧
      μ.map (fun g => (r v g,w g - u v (r v g))) = (dx v).prod ν := by
  obtain ⟨S,V,hcov,ht,hV,hg,_⟩ := d.places ({v} : Finset (NilPlace K A)).toLeft
  let b : ↥S ⊕ A → NilPlace K A := Sum.elim (fun i => .inl i.val) Sum.inr
  let g := fun n => (Sum.inl (V n) : NilPlace K A)
  have hv : ∃ j, b j = v := by
    rcases v with v | a
    · exact ⟨.inl ⟨v,ht (Finset.mem_toLeft.mpr (Finset.mem_singleton_self _))⟩,rfl⟩
    · exact ⟨.inr a,rfl⟩
  obtain ⟨k,hk⟩ := hv
  obtain ⟨R,m,p,ho,hm,hi,h0,_,hz,hp,hμ,hs,hx⟩ := hg
  letI := big_prefix_sFinite (fun n => dx (g n)) ho hm hi h0
  have ha := measurable_restricted_height (S := R) (u := fun n => u (g n))
    (fun n => d.localMeas (g n)) hz
  rw [← hk]
  exact big_delete_coordinate (fun i => dx (b i)) hp hμ ha (fun i => d.localMeas (b i))
    d.vector (fun i => d.coord (b i)) hs hx k

end Manin
