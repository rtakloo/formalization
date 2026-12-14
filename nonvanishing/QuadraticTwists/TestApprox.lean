import QuadraticTwists.ClipPolynomial
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # Uniform approximation of continuous local tests for Corollary 1.5 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Transfer
open Finset Sieve

/-- A single expansion is used across all weights and all basis elements. -/
def Approximable (P : Finset ℕ) (g : ∀ F : Population, Fin F.d → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (S : Finset ℕ) (c : ℕ → ℝ), (∀ s ∈ S, LocalIndex P s) ∧
    ∀ (F : Population) (i : Fin F.d), |g F i - ∑ s ∈ S, c s * eigen F i s| ≤ ε

abbrev Cube (P : Finset ℕ) := ↥P → Set.Icc (-2:ℝ) 2

def coords (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (D : Ramanujan)
    (F : Population) (i : Fin F.d) : Cube P :=
  fun p => ⟨eigen F i p.val,abs_le.mp (D F i p.val (hp _ p.property))⟩

theorem HeckeSpan.mono {P Q : Finset ℕ} {g : ∀ F : Population, Fin F.d → ℝ}
    (hg : HeckeSpan P g) (hp : P ⊆ Q) : HeckeSpan Q g := by
  obtain ⟨S,c,hs,he⟩ := hg
  exact ⟨S,c,fun s h => ⟨(hs s h).1,fun p h₁ h₂ => hp ((hs s h).2 p h₁ h₂)⟩,he⟩

variable {X : Type} [TopologicalSpace X]

/-- Continuous functions whose pullback along the coordinate map has a
finite Hecke expansion. Multiplication uses the full Hecke relation. -/
def testAlgebra (H : SecondStart.Hecke) (P : Finset ℕ)
    (u : ∀ F : Population, Fin F.d → X) : Subalgebra ℝ C(X,ℝ) where
  carrier := {g | HeckeSpan P (fun F i => g (u F i))}
  add_mem' := fun {_ _} hf hg => HeckeSpan.add hf hg
  mul_mem' := fun {_ _} hf hg => HeckeSpan.mul H hf hg
  algebraMap_mem' := fun c => HeckeSpan.constant c

theorem approximate_pullback [CompactSpace X] (H : SecondStart.Hecke) (P : Finset ℕ)
    (u : ∀ F : Population, Fin F.d → X)
    (hs : ∀ x y : X, x ≠ y → ∃ g : C(X,ℝ),
      HeckeSpan P (fun F i => g (u F i)) ∧ g x ≠ g y)
    (G : X → ℝ) (hg : Continuous G) :
    Approximable P (fun F i => G (u F i)) := by
  have hsep : (testAlgebra H P u).SeparatesPoints := by
    intro x y hxy
    obtain ⟨g,hh,hg⟩ := hs x y hxy
    exact ⟨_,⟨g,hh,rfl⟩,hg⟩
  intro ε he
  obtain ⟨g,hg'⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints _ hsep G hg ε he
  have hspan : HeckeSpan P (fun F i => g.val (u F i)) := g.property
  obtain ⟨S,c,hS,hc⟩ := hspan
  refine ⟨S,c,hS,?_⟩
  intro F i
  rw [← hc F i,abs_sub_comm,← Real.norm_eq_abs]
  exact (hg' (u F i)).le


theorem cube_sep (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (D : Ramanujan)
    (x y : Cube P) (hxy : x ≠ y) : ∃ g : C(Cube P,ℝ),
      HeckeSpan P (fun F i => g (coords P hp D F i)) ∧ g x ≠ g y := by
  rw [Ne,funext_iff,not_forall] at hxy
  obtain ⟨p,hp'⟩ := hxy
  refine ⟨⟨fun x => (x p).val,continuous_subtype_val.comp (continuous_apply p)⟩,
    ?_,fun he => hp' (Subtype.ext he)⟩
  apply HeckeSpan.single (n := p.val)
  have h := hp p.val p.property
  refine ⟨h.pos,?_⟩
  intro q hq hd
  rcases (Nat.dvd_prime h).mp hd with he|he
  · exact (hq.ne_one he).elim
  · exact he.symm ▸ p.property

/-- General continuous functions on the local cube. This includes
constant tests when there are no local places. -/
theorem approximate_cube (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (D : Ramanujan) (H : SecondStart.Hecke) (G : Cube P → ℝ) (hg : Continuous G) :
    Approximable P (fun F i => G (coords P hp D F i)) :=
  approximate_pullback H P (coords P hp D) (cube_sep P hp D) G hg

/-- Include the transfer observable as one extra bounded coordinate.
No disjointness assumption between the two prime sets is required. -/
theorem approximate_joint (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (D : Ramanujan) (H : SecondStart.Hecke) (N : ℕ)
    (G : Cube P × ℝ → ℝ) (hg : Continuous G) :
    Approximable (P ∪ places N) (fun F i => G (coords P hp D F i, observable F N i)) := by
  obtain ⟨M,_,hm⟩ := observable_bound H D N
  let I := Set.Icc (-M) M
  let u : ∀ F : Population, Fin F.d → Cube P × I :=
    fun F i => (coords P hp D F i, ⟨observable F N i,abs_le.mp (hm F i)⟩)
  let v : Cube P × I → Cube P × ℝ := fun x => (x.1, x.2.val)
  have hv : Continuous v := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  refine approximate_pullback H (P ∪ places N) u ?_ (G ∘ v) (hg.comp hv)
  intro x y hxy
  by_cases hx : x.1 = y.1
  · refine ⟨⟨fun z => z.2.val,continuous_subtype_val.comp continuous_snd⟩,
      (observable_span N).mono subset_union_right,?_⟩
    exact fun he => hxy (Prod.ext hx (Subtype.ext he))
  · obtain ⟨g,hg',hne⟩ := cube_sep P hp D x.1 y.1 hx
    exact ⟨⟨fun z => g z.1,g.continuous.comp continuous_fst⟩,hg'.mono subset_union_left,hne⟩

theorem approximate_clip (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (D : Ramanujan) (H : SecondStart.Hecke) (G : Cube P → ℝ) (hg : Continuous G) (N : ℕ) :
    Approximable (P ∪ places N)
      (fun F i => G (coords P hp D F i) * max (observable F N i) 0) :=
  approximate_joint P hp D H N (fun z => G z.1 * max z.2 0)
    ((hg.comp continuous_fst).mul (continuous_snd.max continuous_const))

end QuadraticTwists.Arithmetic.Transfer
