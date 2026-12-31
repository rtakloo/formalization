import Manin.BigRawBlock
import Manin.NilPresentation
import Manin.FiniteCount
import Manin.PrimeListing
import Mathlib.Data.Finset.Sum

/-! Proposition 11.1. Keep the local zeta values and the full residues
fixed as the finite exceptional set grows to include the tested places.
The geometric presentation has no dependence on the choice of tests. -/

namespace Manin
open MeasureTheory IsDedekindDomain
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {A : Type}
    {S : Finset (HeightOneSpectrum (𝓞 K))} {V : ℕ → HeightOneSpectrum (𝓞 K)}

noncomputable def bigPlaceZeta (E : Type) [Field E] [NumberField E] [Algebra K E] :
    NilPlace K A → ℝ := Sum.elim (extensionZeta E) (fun _ => 1)

theorem big_place_zeta_pos (E : Type) [Field E] [NumberField E] [Algebra K E]
    (v : NilPlace K A) : 0 < bigPlaceZeta E v := by
  rcases v with v | a
  · exact extensionZeta_pos E v
  · exact zero_lt_one

theorem big_place_zeta (E : Type) [Field E] [NumberField E] [Algebra K E]
    (hV : Function.Injective V) (hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v)
    (i : (↥S ⊕ A) ⊕ ℕ) :
    bigPlaceZeta E (nilPlaceEquiv A hV hcov i) = bigFieldZeta E V i := by
  rcases i with (v | a) | n <;> rfl

omit [NumberField K] in
theorem big_places_support (hV : Function.Injective V) (hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v)
    {t : Finset (NilPlace K A)} (ht : t.toLeft ⊆ S) (n : ℕ) :
    nilPlaceEquiv A hV hcov (.inr n) ∉ t := by
  change Sum.inl (V n) ∉ t
  intro h
  exact (hcov (V n)).mpr ⟨n,rfl⟩ (ht (Finset.mem_toLeft.mpr h))

variable [Fintype A] {J : Type*}
    {X : NilPlace K A → Type} [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)]
    [∀ i, MeasurableSpace (X i)] {Y : Type*} [MeasurableSpace Y]

/-- The raw Haar and height conditions with a prescribed finite set and
listing. The coordinate equality concerns precisely the exceptional block. -/
def BigPlacePresentation (dx : ∀ i, Measure (X i)) (u : ∀ i, X i → J → ℝ)
    (dy : Measure Y) (w : Y → J → ℝ) (π : ∀ i, Y → X i)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (V : ℕ → HeightOneSpectrum (𝓞 K)) : Prop :=
  let g := fun n => (Sum.inl (V n) : NilPlace K A)
  let b : ↥S ⊕ A → NilPlace K A := Sum.elim (fun v => .inl v.val) Sum.inr
  ∃ (R : ∀ n, Set (X (g n))) (m : Measure ↥(restrictedSpace R))
    (p : ↥(restrictedSpace R) × (∀ j, X (b j)) → Y),
    (∀ n, IsOpen (R n)) ∧ (∀ n, dx (g n) (R n) = 1) ∧
    (∀ n a, m.map (bigInitialMul R n a) = m) ∧ m (bigStage R 0) = 1 ∧
    (∀ n x, 0 ≤ u (g n) x) ∧ (∀ n, ∀ x ∈ R n, u (g n) x = 0) ∧
    Measurable p ∧ dy = (m.prod (Measure.pi (fun j => dx (b j)))).map p ∧
    (∀ x, w (p x) = (∑' n, u (g n) (x.1.val n)) + ∑ j, u (b j) (x.2 j)) ∧
    ∀ x j, π (b j) (p x) = x.2 j

variable [Fintype J] [Nonempty J] [DecidableEq J]
    (ℓ κ : J → ℝ) (F : ↥(bigCritical ℓ κ) → Type) [∀ j, Field (F j)]
    [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]

def BigPlaceEstimate (μ : ∀ i, Measure (X i)) (u : ∀ i, X i → J → ℝ)
    (hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ LocalEstimate (placeNorm V) ε (fun j => fieldRow (F j) hcov)
    (fun n => μ (.inl (V n))) (fun n x => bigHeightProjection ℓ κ (u (.inl (V n)) x))
    (fun _ _ => 1)

variable {dx μ : ∀ i, Measure (X i)} {u : ∀ i, X i → J → ℝ}
    {dy : Measure Y} {w : Y → J → ℝ} {π : ∀ i, Y → X i}

theorem big_places_block (hV : Function.Injective V) (hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v)
    {t : Finset (NilPlace K A)} (ht : t.toLeft ⊆ S)
    (hc : ∀ j, OrdinaryClassInput (primeModulus (F j) S))
    (hg : BigPlacePresentation dx u dy w π S V)
    (he : BigPlaceEstimate ℓ κ F μ u hcov) :
    BigRawBlock ℓ κ F K A (fun j => fullZetaResidue (F j)) (fun j => bigPlaceZeta (F j))
      dx μ u dy w π t := by
  obtain ⟨R,m,p,ho,hm,hinv,hbox,hn,h0,hp,hy,hsum,hcoord⟩ := hg
  obtain ⟨ε,hε,he⟩ := he
  exact ⟨S,V,nilPlaceEquiv A hV hcov,hcov,R,m,p,ε,hV,big_places_support hV hcov ht,
    fun j => finite_field_count_input (hc j),fun j => big_place_zeta (F j) hV hcov,
    ho,hm,hinv,hbox,hn,h0,hε,he,hp,hy,hsum,hcoord⟩

/-- It suffices to have compatible data on a cofinal family. In particular
the listing need not be chosen uniformly across the exceptional sets. -/
theorem big_places_of_cofinal
    (h : ∀ T : Finset (HeightOneSpectrum (𝓞 K)),
      ∃ (S : Finset (HeightOneSpectrum (𝓞 K))) (V : ℕ → HeightOneSpectrum (𝓞 K))
        (hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v), T ⊆ S ∧ Function.Injective V ∧
        (∀ j, OrdinaryClassInput (primeModulus (F j) S)) ∧
        BigPlacePresentation dx u dy w π S V ∧ BigPlaceEstimate ℓ κ F μ u hcov)
    (t : Finset (NilPlace K A)) :
    BigRawBlock ℓ κ F K A (fun j => fullZetaResidue (F j)) (fun j => bigPlaceZeta (F j))
      dx μ u dy w π t := by
  obtain ⟨S,V,hcov,ht,hV,hc,hg,he⟩ := h t.toLeft
  exact big_places_block ℓ κ F hV hcov ht hc hg he

theorem big_places (S₀ : Finset (HeightOneSpectrum (𝓞 K)))
    (hc : ∀ S, S₀ ⊆ S → ∀ j, OrdinaryClassInput (primeModulus (F j) S))
    (hg : ∀ S, S₀ ⊆ S → ∀ V : ℕ → HeightOneSpectrum (𝓞 K), Function.Injective V →
      (∀ v, v ∉ S ↔ ∃ n, V n = v) → BigPlacePresentation dx u dy w π S V)
    (he : ∀ S, S₀ ⊆ S → ∀ V : ℕ → HeightOneSpectrum (𝓞 K), Function.Injective V →
      ∀ hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v, BigPlaceEstimate ℓ κ F μ u hcov)
    (t : Finset (NilPlace K A)) :
    BigRawBlock ℓ κ F K A (fun j => fullZetaResidue (F j)) (fun j => bigPlaceZeta (F j))
      dx μ u dy w π t := by
  classical
  refine big_places_of_cofinal ℓ κ F ?_ t
  intro T
  let S := S₀ ∪ T
  have hS : S₀ ⊆ S := Finset.subset_union_left
  obtain ⟨V,hV,hcov⟩ := exists_primeListing S
  exact ⟨S,V,hcov,Finset.subset_union_right,hV,hc S hS,hg S hS V hV hcov,he S hS V hV hcov⟩

end Manin
