import Manin.BigArithmeticLaw
import Manin.BigProjectedCount
import Manin.BigWindowCount

/-! Theorem 10.1. Use the unweighted presentations on the full
group and on each fixed rational fiber. The geometric comparison with
the projection, the tails and the lattice estimates are separate. -/
namespace Manin
open MeasureTheory Set Filter Topology Asymptotics IsDedekindDomain
open scoped NumberField ENNReal

variable {K A : Type} [Field K] [NumberField K] [Fintype A]
    {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    {ℓ κ : J → ℝ} (F : ↥(bigCritical ℓ κ) → Type)
    [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    {α : ↥(bigCritical ℓ κ) → ℝ}
    {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [MeasurableMul G]
    {μ : Measure G} [μ.IsMulLeftInvariant] {H : G → ℝ}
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
    [DecidableEq ↥(bigProjection M '' W)]
    {N : Type*} [MeasurableSpace N] {ν : Measure N}
    {L : ↥(bigProjection M '' W) → N → ℝ}
    {Q : ↥(bigProjection M '' W) → ∀ i, Measure (B i)}
    {b : ↥(bigProjection M '' W) → ∀ i, B i → J → ℝ}
    {a : ↥(bigProjection M '' W) → N → J → ℝ} {z : ∀ i, N → B i}

theorem big_arithmetic_count {C : ℝ}
    (hℓ : ∀ j, 0 < ℓ j) (hκ : ∀ j, 0 < κ j)
    (hz : ∀ j, 2 ≤ Module.finrank ℚ (F j) → OrdinaryZetaPole (F j) (α j))
    (hc : ∀ j, 2 ≤ Module.finrank ℚ (F j) → ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      GRSEstimate (primeModulus (F j) S) (α j))
    (d : BigPlaceData ℓ κ F dx P u μ w H x)
    (f : ∀ t, BigPlaceData ℓ κ F db (Q t) (b t) ν (a t) (L t) z)
    (hw : W.Nonempty) (i : W → G) (D : ℝ → Finset W) (hD : ∀ s x, x ∈ D s ↔ H (i x) ≤ s)
    (j : ↥(bigProjection M '' W) → RestrictedProduct Y U cofinite)
    (π : G → RestrictedProduct Y U cofinite)
    (r : RestrictedProduct Y U cofinite → G → RestrictedProduct Y U cofinite)
    (hr : Continuous (Function.uncurry r))
    (he : ∀ y k, r (π (i y * k)) k = j (bigWindowProjection M W y))
    (hj : ∀ C, IsCompact C → (j ⁻¹' C).Finite)
    (Ω : Set G) (hk : IsCompact (closure Ω)) (ho : MeasurableSet Ω)
    (hf : μ Ω ≠ ∞) (hp : 0 < μ.real Ω)
    (hd : Pairwise fun x y => Disjoint (bigPackingTranslate i Ω x) (bigPackingTranslate i Ω y))
    (hC : 0 < C) (hdist : ∀ y, ∀ k ∈ Ω, H (i y * k) ≤ C * H (i y))
    (e : ∀ v, C(O v,Y v)) (hπ : ∀ g v, π g v = e v (x v g))
    (s₀ : Finset (NilPlace K A)) (hu : ∀ v ∉ s₀, IsCompact (U v))
    {p : NilPlace K A → ℝ} (hn : ∀ v, 0 ≤ p v) (hs : Summable p)
    (hplace : ∀ v, v ∉ s₀ →
      BigPlace μ (bigBall H) ((fun g => π g v) ⁻¹' (U v)ᶜ) (bigA ℓ κ) (p v))
    {Γ : Type*} (g : Γ → N) (k : Γ ≃ M) (σ : BigQuotient M → R)
    (hσ : Function.RightInverse σ (bigProjection M))
    [∀ t, DecidablePred (bigWindowKeep W k σ t)]
    {V : ↥(bigProjection M '' W) → ℝ → Finset Γ}
    (hH : ∀ t γ, H (i (bigWindowPoint W k σ t γ)) = L t (g γ.val))
    (hV : ∀ t s γ, γ ∈ V t s ↔ L t (g γ) ≤ s)
    (hcount : ∀ t, Tendsto (fun s => (((V t s).filter (bigWindowKeep W k σ t)).card : ℝ) /
      ν.real (bigBall (L t) s)) atTop (𝓝 1)) :
    let ρ := fun j => fullZetaResidue (F j)
    let ζ := fun j => bigPlaceZeta (K := K) (A := A) (F j)
    let I := fun v => (P v).real univ
    let I' := fun t v => (Q t v).real univ
    let c := fun t => bigCoefficient ℓ κ ρ ζ (I' t)
    (∀ t, 0 < c t ∧ HasProd (fun v => I' t v / I v) (c t / bigCoefficient ℓ κ ρ ζ I)) ∧
    Summable c ∧ 0 < ∑' t, c t ∧ (fun s => ((D s).card : ℝ)) ~[atTop]
      (fun s => (∑' t, c t) * bigScale (bigA ℓ κ) (bigB ℓ κ) s) := by
  intro ρ ζ I I' c
  letI := countable_heightOneSpectrum K
  letI : Nonempty ↥(bigProjection M '' W) := (hw.image _).to_subtype
  obtain ⟨m,hm,hmin⟩ := big_arithmetic_lower F d hℓ
  obtain ⟨h,ht⟩ := big_arithmetic_volume F hz hc d hℓ hκ
  letI : ∀ v, IsFiniteMeasure (P v) := fun v => by
    rw [d.tilt v]
    exact (d.localLaw v).finite
  letI : ∀ v, IsProbabilityMeasure (ProbabilityTheory.cond (P v) univ) := fun v =>
    ProbabilityTheory.cond_isProbabilityMeasure (by
      intro heq
      have hv : 0 < (P v).real univ := h.integral v
      simp [measureReal_def,heq] at hv)
  exact big_projected_count U ℓ κ μ i (bigWindowProjection M W) j π r Ω H D ρ ζ I I' ν L
    hℓ hκ hm hmin hD hr he hj hk ho hf hp hd hC hdist
    (fun j => big_residue_pos (hz j)) (fun j => big_place_zeta_pos (F j))
    h (fun t => (big_arithmetic_volume F hz hc (f t) hℓ hκ).1)
    (fun v => ProbabilityTheory.cond (P v) univ) e d.coord hπ ht s₀ hu hn hs hplace
    (big_window_limit_of_cosets W k σ hσ (L := fun t γ => L t (g γ)) hH hD hV hcount)

end Manin
