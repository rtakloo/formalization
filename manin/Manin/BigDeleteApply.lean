import Manin.BigArithmeticCount
import Manin.BigDeletePlace
import Manin.BigLocal

/-! Theorem 10.1. Removing each good place from the raw presentation
produces its own law for the remaining logarithmic height. The local
first-contact estimates on one cofinite listing give the summable bound
for projection outside the integral base. -/

namespace Manin
open MeasureTheory Set Filter Topology Asymptotics IsDedekindDomain
open scoped NumberField ENNReal

/-- Compatibility with the good local models. The field family E ranges
over the original boundary components, including noncritical components.
Only this one listing of good places is needed for the tail estimate. -/
def BigDeleteData {K A : Type} [Field K] [NumberField K]
    {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J] (ℓ κ : J → ℝ)
    {O : NilPlace K A → Type} [∀ i, Group (O i)] [∀ i, TopologicalSpace (O i)]
    [∀ i, MeasurableSpace (O i)] {Y : NilPlace K A → Type*} [∀ i, TopologicalSpace (Y i)]
    (dx : ∀ i, Measure (O i)) (u : ∀ i, O i → J → ℝ)
    (U : ∀ i, Set (Y i)) (e : ∀ v, C(O v,Y v)) : Prop :=
  ∃ (S : Finset (HeightOneSpectrum (𝓞 K))) (V : ℕ → HeightOneSpectrum (𝓞 K))
    (hcov : ∀ w, w ∉ S ↔ ∃ n, V n = w)
    (E : J → Type) (_ : ∀ j, Field (E j)) (_ : ∀ j, NumberField (E j))
    (_ : ∀ j, Algebra K (E j))
    (M : ∀ n, Subgroup (O (.inl (V n)))) (_ : ∀ n, MeasurableSpace (BigQuotient (M n)))
    (b : ∀ n, BigIntegralBase κ (M n))
    (C : ∀ n, ContactCell E hcov n → Set (O (.inl (V n)))) (dim : ℕ),
    Function.Injective V ∧
    (∀ n, dx (.inl (V n)) = (b n).dg) ∧
    (∀ n, u (.inl (V n)) = (b n).u) ∧
    (∀ n g, e (.inl (V n)) g ∈ U (.inl (V n)) ↔ bigProjection (M n) g ∈ (b n).U) ∧
    (∀ n, IsCompact (U (.inl (V n)))) ∧
    (∀ n i, MeasurableSet (C n i)) ∧
    (∀ n, Pairwise (fun i j => Disjoint (C n i) (C n j))) ∧
    (∀ n i, ∀ x ∈ C n i, (b n).u x = cellShift E hcov n i) ∧
    (∀ n j p, (fieldRow (E j) hcov).degree n p ≠ 1 → C n (some ⟨j,p⟩) = ∅) ∧
    (∀ n, C n none = ((b n).K : Set (O (.inl (V n))))) ∧
    (fun n => (b n).η.real (⋃ i, C n i)ᶜ) =O[atTop] (fun n => (placeNorm V n)⁻¹ ^ 2) ∧
    1 ≤ dim ∧
    BranchSums E hcov (fun _ => .trivial) C (fun n => (b n).η)
      (fun _ _ => 1) (fun _ => 1) dim ∧
    ∀ n j, j ∈ bigCritical ℓ κ → ∀ p, C n (some ⟨j,p⟩) ⊆ bigProjection (M n) ⁻¹' (b n).U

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

theorem big_delete_apply {C : ℝ}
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
    (hdel : BigDeleteData ℓ κ dx u U e)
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
  obtain ⟨S,V₀,hcov,E,_,_,_,M₀,_,b₀,C₀,dim,hV₀,hdx,hu,heU,hcompact,hm,hdis,hcell,
    hempty,hunit,ha,hdim,hb,hgood⟩ := hdel
  obtain ⟨ε,hε,_,hbad,_⟩ := big_local_comparison ℓ κ E hcov b₀ C₀ hℓ
    hm hdis hcell hempty hunit ha (fun _ => hdim) hb hgood
  let τ := nilPlaceEquiv A hV₀ hcov
  obtain ⟨p,hn,hs,hp'⟩ := big_tail_weights ℓ κ b₀ τ hV₀ hε hbad
  let hf₀ := Set.finite_range (fun t : ↥S ⊕ A => τ (.inl t))
  let s₀ := hf₀.toFinset
  have hlist (v : NilPlace K A) (hv : v ∉ s₀) : ∃ n, Sum.inl (V₀ n) = v := by
    obtain ⟨a,rfl⟩ := τ.surjective v
    rcases a with a | n
    · exact (hv (hf₀.mem_toFinset.mpr ⟨a,rfl⟩)).elim
    · exact ⟨n,rfl⟩
  refine big_arithmetic_count F U W hℓ hκ hz hc d f hw i D hD j π r hr he hj
    Ω hk ho hf hp hd hC hdist e hπ s₀ ?_ hn hs ?_ g k σ hσ hH hV hcount
  · intro v hv
    obtain ⟨n,rfl⟩ := hlist v hv
    exact hcompact n
  · intro v hv
    apply Classical.choice
    obtain ⟨n,rfl⟩ := hlist v hv
    refine ⟨big_deleted_place d (.inl (V₀ n)) (b₀ n) (π := fun g => π g (.inl (V₀ n)))
      (U := U (.inl (V₀ n))) hℓ (hdx n) (hu n) ?_ (hp' n).ge⟩
    intro y
    change π y (.inl (V₀ n)) ∈ U (.inl (V₀ n)) ↔ _
    rw [hπ]
    exact heU n _

end Manin
