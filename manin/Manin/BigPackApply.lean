import Manin.BigFiniteBalls
import Manin.BigDeleteApply
import Mathlib.Data.Set.Card

/-! Theorem 10.1. A single packing in the ambient adelic group gives
finite windows on the rational group and every rational coset. The
fiber estimate is needed only on the cosets meeting the open set. -/
namespace Manin
open MeasureTheory Set Filter Topology Asymptotics IsDedekindDomain
open scoped NumberField ENNReal Classical

/-- Pull a finite ambient window back to a right coset, before deleting
the points outside the open set. -/
theorem big_pack_coset_finite {R Γ : Type*} [Group R] {M : Subgroup R}
    (k : Γ ≃ M) (r : R) {H : R → ℝ} {L : Γ → ℝ}
    (hf : ∀ s, {x | H x ≤ s}.Finite) (he : ∀ γ, H ((k γ : R) * r) = L γ)
    (s : ℝ) : {γ | L γ ≤ s}.Finite := by
  let a := fun γ => (k γ : R) * r
  have ha : Function.Injective a := by
    intro γ δ h
    exact k.injective (Subtype.ext (mul_right_cancel h))
  refine ((hf s).preimage ha.injOn).subset ?_
  intro γ hγ
  change H ((k γ : R) * r) ≤ s
  rw [he]
  exact hγ

/-- Express the actual cardinality of an open-set count using the
finite windows on the subtype of points belonging to that set. -/
theorem big_pack_open_windows {R : Type*} (W : Set R) {H : R → ℝ}
    (hf : ∀ s, {x | H x ≤ s}.Finite) :
    ∃ D : ℝ → Finset W, (∀ s x, x ∈ D s ↔ H x.val ≤ s) ∧
      ∀ s, (D s).card = {x ∈ W | H x ≤ s}.ncard := by
  have h (s : ℝ) : {x : W | H x.val ≤ s}.Finite :=
    (hf s).preimage (Subtype.val_injective (p := fun x => x ∈ W)).injOn
  refine ⟨fun s => (h s).toFinset,fun s _ => (h s).mem_toFinset,fun s => ?_⟩
  change (h s).toFinset.card = (W ∩ {x | H x ≤ s}).ncard
  rw [← Set.ncard_eq_toFinset_card _ (h s),inter_comm]
  exact Set.ncard_subtype (fun x => x ∈ W) {x | H x ≤ s}

variable {K A : Type} [Field K] [NumberField K] [Fintype A]
    {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    {ℓ κ : J → ℝ} (F : ↥(bigCritical ℓ κ) → Type)
    [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    {α : ↥(bigCritical ℓ κ) → ℝ}
    {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
    {μ : Measure G} [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    {H : G → ℝ}
    {O B : NilPlace K A → Type} [∀ i, Group (O i)] [∀ i, Group (B i)]
    [∀ i, TopologicalSpace (O i)] [∀ i, IsTopologicalGroup (O i)]
    [∀ i, SecondCountableTopology (O i)] [∀ i, LocallyCompactSpace (O i)] [∀ i, T2Space (O i)]
    [∀ i, MeasurableSpace (O i)] [∀ i, BorelSpace (O i)]
    [∀ i, TopologicalSpace (B i)] [∀ i, IsTopologicalGroup (B i)]
    [∀ i, SecondCountableTopology (B i)] [∀ i, LocallyCompactSpace (B i)] [∀ i, T2Space (B i)]
    [∀ i, MeasurableSpace (B i)] [∀ i, BorelSpace (B i)]
    {dx P : ∀ i, Measure (O i)} [∀ i, (dx i).IsMulLeftInvariant] [∀ i, SigmaFinite (dx i)]
    {db : ∀ i, Measure (B i)} [∀ i, (db i).IsMulLeftInvariant] [∀ i, SigmaFinite (db i)]
    {u : ∀ i, O i → J → ℝ} {w : G → J → ℝ} {x : ∀ i, G → O i}
    {Y : NilPlace K A → Type*} [∀ i, TopologicalSpace (Y i)] [∀ i, T2Space (Y i)]
    [∀ i, LocallyCompactSpace (Y i)] [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    [∀ i, SecondCountableTopology (Y i)] (U : ∀ i, Set (Y i))
    {R : Type*} [Group R] {M : Subgroup R} (W : Set R)
    {N : Type*} [MeasurableSpace N] {ν : Measure N}
    {L : ↥(bigProjection M '' W) → N → ℝ}
    {Q : ↥(bigProjection M '' W) → ∀ i, Measure (B i)}
    {b : ↥(bigProjection M '' W) → ∀ i, B i → J → ℝ}
    {a : ↥(bigProjection M '' W) → N → J → ℝ} {z : ∀ i, N → B i}

theorem big_pack_apply
    (hℓ : ∀ j, 0 < ℓ j) (hκ : ∀ j, 0 < κ j)
    (hz : ∀ j, 2 ≤ Module.finrank ℚ (F j) → OrdinaryZetaPole (F j) (α j))
    (hc : ∀ j, 2 ≤ Module.finrank ℚ (F j) → ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      GRSEstimate (primeModulus (F j) S) (α j))
    (d : BigPlaceData ℓ κ F dx P u μ w H x)
    (f : ∀ t, BigPlaceData ℓ κ F db (Q t) (b t) ν (a t) (L t) z)
    (hw : W.Nonempty) (i : R → G) (Δ : Subgroup G) [DiscreteTopology Δ]
    (hi : Function.Injective i) (hΔ : ∀ r, i r ∈ Δ)
    {C : Type*} [TopologicalSpace C] [CompactSpace C] {orbit : G → C}
    (hmetric : LocalMetricRatios (fun g (_ : Unit) => Real.log (H g)) (fun g _ => orbit g))
    (j : ↥(bigProjection M '' W) → RestrictedProduct Y U cofinite)
    (π : G → RestrictedProduct Y U cofinite)
    (r : RestrictedProduct Y U cofinite → G → RestrictedProduct Y U cofinite)
    (hr : Continuous (Function.uncurry r))
    (he : ∀ y : W, ∀ k, r (π (i y.val * k)) k = j (bigWindowProjection M W y))
    (hj : ∀ C, IsCompact C → (j ⁻¹' C).Finite)
    (e : ∀ v, C(O v,Y v)) (hπ : ∀ g v, π g v = e v (x v g))
    (hdel : BigDeleteData ℓ κ dx u U e)
    {Γ : Type*} (g : Γ → N) (k : Γ ≃ M) (σ : BigQuotient M → R)
    (hσ : Function.RightInverse σ (bigProjection M))
    (hH : ∀ t : ↥(bigProjection M '' W), ∀ γ, H (i ((k γ : R) * σ t.val)) = L t (g γ))
    (hcount : ∀ t (V : ℝ → Finset Γ), (∀ s γ, γ ∈ V s ↔ L t (g γ) ≤ s) →
      Tendsto (fun s => (((V s).filter (bigWindowKeep W k σ t)).card : ℝ) /
        ν.real (bigBall (L t) s)) atTop (𝓝 1)) :
    let ρ := fun j => fullZetaResidue (F j)
    let ζ := fun j => bigPlaceZeta (K := K) (A := A) (F j)
    let I := fun v => (P v).real univ
    let I' := fun t v => (Q t v).real univ
    let c := fun t => bigCoefficient ℓ κ ρ ζ (I' t)
    (∀ s, {r ∈ W | H (i r) ≤ s}.Finite) ∧
    (∀ t, 0 < c t ∧ HasProd (fun v => I' t v / I v) (c t / bigCoefficient ℓ κ ρ ζ I)) ∧
    Summable c ∧ 0 < ∑' t, c t ∧
      (fun s => ({r ∈ W | H (i r) ≤ s}.ncard : ℝ)) ~[atTop]
        (fun s => (∑' t, c t) * bigScale (bigA ℓ κ) (bigB ℓ κ) s) := by
  intro ρ ζ I I' c
  have hvol := (big_coefficient_volume hℓ hκ (fun j => big_residue_pos (hz j))
    (fun j => big_place_zeta_pos (F j)) (big_arithmetic_volume F hz hc d hℓ hκ).1).1
  obtain ⟨Ω,c₀,_,_,hk,ho,hf,hp,hd,hC,hdist⟩ := big_pack_open μ i Δ hi hΔ d.pos hmetric
  have hall := big_finite_balls_of_packing μ i Ω ho hf hp hd hC hdist hvol
  obtain ⟨D,hD,hcard⟩ := big_pack_open_windows W (H := fun r => H (i r)) hall
  have hv (t : ↥(bigProjection M '' W)) (s : ℝ) : {γ | L t (g γ) ≤ s}.Finite :=
    big_pack_coset_finite k (σ t.val) (H := fun r => H (i r)) (L := fun γ => L t (g γ))
      hall (hH t) s
  let V := fun t s => (hv t s).toFinset
  have hV : ∀ t s γ, γ ∈ V t s ↔ L t (g γ) ≤ s := fun t s _ => (hv t s).mem_toFinset
  let iW := fun y : W => i y.val
  have hdW : Pairwise fun x y =>
      Disjoint (bigPackingTranslate iW Ω x) (bigPackingTranslate iW Ω y) :=
    fun _ _ hne => hd (fun h => hne (Subtype.ext h))
  have h := big_delete_apply F U W hℓ hκ hz hc d f hw iW D hD j π r hr he hj Ω hk ho hf hp
    hdW hC (fun y => hdist y.val) e hπ hdel g k σ hσ (V := V)
    (fun t γ => hH t γ.val) hV (fun t => hcount t (V t) (hV t))
  refine ⟨fun s => (hall s).subset (fun _ h => h.2),h.1,h.2.1,h.2.2.1,?_⟩
  have heq : (fun s => ({r ∈ W | H (i r) ≤ s}.ncard : ℝ)) =
      (fun s => ((D s).card : ℝ)) :=
    funext fun s => congrArg (Nat.cast : ℕ → ℝ) (hcard s).symm
  rw [heq]
  exact h.2.2.2

end Manin
