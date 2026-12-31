import Manin.BigArithmeticRational
import Manin.BigPackApply
import Manin.BigArithmeticMass
import Manin.BigSharpApply
import Manin.BigSectionFinite

/-! Theorem 10.1. Apply the rational estimate to every contributing
fiber using one common lattice and quotient, allowing the local closures,
metric data and deleted sets to depend on the fiber. -/
namespace Manin
open MeasureTheory Set Filter Topology Asymptotics IsDedekindDomain
open scoped NumberField ENNReal Classical ComplexConjugate

variable {K A : Type} [Field K] [NumberField K] [Fintype A]
    {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    {ℓ κ : J → ℝ} (F : ↥(bigCritical ℓ κ) → Type)
    [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    {α : ↥(bigCritical ℓ κ) → ℝ}
    {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
    {μ : Measure G} [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    {H : G → ℝ}
    {O : NilPlace K A → Type} [∀ i, Group (O i)]
    [∀ i, TopologicalSpace (O i)] [∀ i, IsTopologicalGroup (O i)]
    [∀ i, SecondCountableTopology (O i)] [∀ i, LocallyCompactSpace (O i)] [∀ i, T2Space (O i)]
    [∀ i, MeasurableSpace (O i)] [∀ i, BorelSpace (O i)]
    (M' : ∀ v, Subgroup (O v)) [∀ v, MeasurableSpace (BigQuotient (M' v))]
    [∀ i, LocallyCompactSpace ↥(M' i)]
    {dx P : ∀ i, Measure (O i)} [∀ i, (dx i).IsMulLeftInvariant] [∀ i, SigmaFinite (dx i)]
    {db : ∀ i, Measure (M' i)} [∀ i, (db i).IsMulLeftInvariant] [∀ i, SigmaFinite (db i)]
    {u : ∀ i, O i → J → ℝ} {w : G → J → ℝ} {x : ∀ i, G → O i}
    {Y : NilPlace K A → Type*} [∀ i, TopologicalSpace (Y i)] [∀ i, T2Space (Y i)]
    [∀ i, LocallyCompactSpace (Y i)] [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    [∀ i, SecondCountableTopology (Y i)] (U : ∀ i, Set (Y i))
    {R : Type*} [Group R] {M : Subgroup R} (W : Set R)
    {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [T2Space N]
    [LocallyCompactSpace N] [MeasurableSpace N] [BorelSpace N]
    {Γ : Subgroup N} [Countable Γ] [DiscreteTopology Γ] [MeasurableSMul Γ N]
    {ν : Measure N} [ν.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts ν]
    [ν.IsOpenPosMeasure] [SMulInvariantMeasure Γ N ν]
    {L : ↥(bigProjection M '' W) → N → ℝ}
    {Q : ↥(bigProjection M '' W) → ∀ i, Measure (M' i)}
    {b : ↥(bigProjection M '' W) → ∀ i, (M' i) → J → ℝ}
    {a : ↥(bigProjection M '' W) → N → J → ℝ} {z : ∀ i, N → (M' i)}

    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {p : Measure X} [IsProbabilityMeasure p] [p.IsOpenPosMeasure] {c : N → X}
    {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    (V : D → X → X) (Level : Subgroup D → Prop)
    {Z T : ℕ → Type*} [∀ n, Group (Z n)] [∀ n, TopologicalSpace (Z n)]
    [∀ n, Group (T n)] [∀ n, TopologicalSpace (T n)] [∀ n, IsTopologicalGroup (T n)]
    [∀ n, CompactSpace (T n)] [∀ n, T2Space (T n)] [∀ n, SecondCountableTopology (T n)]
    (R' : ∀ n, Z n → X → X) (q : ∀ n, Z n →* T n) {l : ℕ}
    {J' : NilPlace K A → Set (X → X)}
    {Y' : ↥(bigProjection M '' W) → NilPlace K A → Type*}
    [∀ t v, TopologicalSpace (Y' t v)] [∀ t v, MeasurableSpace (Y' t v)]
    [∀ t v, BorelSpace (Y' t v)] [∀ t v, CompactSpace (Y' t v)] [∀ t v, T2Space (Y' t v)]
    [∀ t, OpensMeasurableSpace (∀ v, Y' t v)] {η : ∀ t v, (M' v) → Y' t v}

theorem big_counting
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
    (e : ∀ v, C(O v,Y v)) (hπ : ∀ g v, π g v = e v (x v g))
    (hdel : BigDeleteData ℓ κ dx u U e)
    (k : Γ ≃ M) (σ : BigQuotient M → R)
    (hσ : Function.RightInverse σ (bigProjection M))
    (s : RestrictedProduct Y U cofinite → G) (hs : Continuous s)
    (hsect : ∀ t, s (j t) = i (σ t.val))
    (hH : ∀ t : ↥(bigProjection M '' W), ∀ γ, H (i ((k γ : R) * σ t.val)) = L t γ)
    (hη : ∀ t v, IsOpenEmbedding (η t v))
    (htrans : ∀ w z, ∃ g, R' 0 g w = z) (hlast : ∀ g w, R' l g w = w)
    (hR : ∀ n < l, ∀ g, MeasurePreserving (R' n g) p p)
    (hlev : LevelAction V Level)
    (hact : ∀ n < l, CentralAction V (R' n) (R' (n+1)) (q n))
    (hL : ∀ U, Level U → ∀ᶠ i in cofinite, ∀ F ∈ J' i, ∃ g ∈ U, F = V g)
    (ht : ∀ t, ∀ n < l, ∀ ψ ∈ phaseCharacters (T n), (∃ z, conj (ψ (q n z)) ≠ 1) →
      BigSharpPlaces ℓ κ M' ν p c (fun g v => η t v (z v g)) (L t) (R' n)
        (fun z => conj (ψ (q n z))) J' (Q t) (η t))
    {S : Set N} (hx : IsQuotientMap c)
    (hfib : ∀ g g', c g = c g' → ∃ γ : Γ, γ • g = g')
    (hd : IsFundamentalDomain Γ S ν) (hp : p = (ν.restrict S).map c)
    {C' : Type*} [TopologicalSpace C'] [CompactSpace C']
    {y : ↥(bigProjection M '' W) → N → C'}
    (hm : ∀ t, LocalMetricRatios (fun g (_ : Unit) => Real.log (L t g)) (fun g _ => y t g))
    (v : NilPlace K A) [∀ t, SecondCountableTopology (Y' t v)]
    {act : ∀ t, N × Y' t v → Y' t v}
    (ha : ∀ t, Continuous (act t)) (ha' : ∀ t g k, η t v (z v (g*k)) = act t (k,η t v (z v g)))
    {E : ∀ t, Set (Y' t v)} (hE : ∀ t, IsClosed (E t))
    (hzero : ∀ t, Q t v ((η t v) ⁻¹' E t) = 0)
    (hremove : ∀ t (γ : Γ), ¬ bigWindowKeep W k σ t γ → η t v (z v γ) ∈ E t) :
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
  letI : ∀ v, SecondCountableTopology ↥(M' v) := fun v =>
    (Topology.IsEmbedding.subtypeVal (p := fun x => x ∈ M' v)).secondCountableTopology
  letI : ∀ v, BorelSpace ↥(M' v) := fun v => Subtype.borelSpace (M' v : Set (O v))
  have hΓ : IsClosed (Γ : Set N) := Subgroup.isClosed_of_discrete
  have hj := big_section_finite i Δ hi hΔ j (fun t => σ t.val)
    (fun _ _ h => Subtype.ext (hσ.injective h)) s hs hsect
  refine big_pack_apply F U W hℓ hκ hz hc d f hw i Δ hi hΔ hmetric j π r hr he hj e hπ
    hdel (fun γ : Γ => γ.val) k σ hσ hH ?_
  intro t D' hD'
  exact big_arithmetic_rational F V Level R' q hℓ hκ hz hc (f t) (hη t) htrans hlast hR
    hlev hact hL
    (fun n hn ψ hψ hne => big_split_of_sharp_places ℓ κ M' (f t).pos
      (big_arithmetic_mass F (f t)) (ht t n hn ψ hψ hne))
    hΓ hx hfib hd hp (hm t) v (ha t) (ha' t) hD' (hE t)
    (hzero t) (bigWindowKeep W k σ t) (hremove t)

end Manin
