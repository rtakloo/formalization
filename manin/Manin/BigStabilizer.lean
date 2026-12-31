import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.Data.Nat.Find

/-! §10, construction of the quotient. Work with regular functions viewed as
functions on points. Local finiteness is imposed on individual orbit spans.
The dimension and descent inputs concern only finite-type stable algebras. -/

namespace Manin

variable {F N : Type*} [Field F] [Group N]

noncomputable def bigTranslate (F : Type*) [Field F] (g : N) : (N → F) →ₐ[F] (N → F) where
  toFun f x := f (x * g)
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def BigStable (A : Subalgebra F (N → F)) : Prop :=
  ∀ g : N, A ≤ A.comap (bigTranslate F g)

def BigStage (A B : Subalgebra F (N → F)) : Prop :=
  B ≤ A ∧ B.FG ∧ BigStable B

def BigLocallyFinite (A : Subalgebra F (N → F)) : Prop :=
  ∀ f ∈ A, (Submodule.span F (Set.range fun g : N => bigTranslate F g f)).FG

noncomputable def bigStabilizer (A : Subalgebra F (N → F)) : Subgroup N where
  carrier := {g | ∀ f ∈ A, ∀ x : N, f (g * x) = f x}
  one_mem' := by intro f _ x; rw [one_mul]
  mul_mem' := by
    intro g h hg hh f hf x
    rw [mul_assoc,hg f hf,hh f hf]
  inv_mem' := by
    intro g hg f hf x
    simpa using (hg f hf (g⁻¹ * x)).symm

variable {A B C : Subalgebra F (N → F)}

theorem big_stabilizer_iff (ha : BigStable A) (g : N) :
    g ∈ bigStabilizer A ↔ ∀ f ∈ A, f g = f 1 := by
  constructor
  · intro h f hf
    simpa using h f hf 1
  · intro h f hf x
    have he := h (bigTranslate F x f) (ha x hf)
    change f (g * x) = f (1 * x) at he
    rwa [one_mul] at he

theorem big_stabilizer_anti (h : B ≤ C) : bigStabilizer C ≤ bigStabilizer B :=
  fun _ hg f hf => hg f (h hf)

theorem big_stage_sup (hb : BigStage A B) (hc : BigStage A C) :
    BigStage A (B ⊔ C) := by
  refine ⟨sup_le hb.1 hc.1,?_,?_⟩
  · obtain ⟨s,hs,hb'⟩ := Subalgebra.fg_def.mp hb.2.1
    obtain ⟨t,ht,hc'⟩ := Subalgebra.fg_def.mp hc.2.1
    exact Subalgebra.fg_def.mpr ⟨s ∪ t,hs.union ht,by rw [Algebra.adjoin_union,hb',hc']⟩
  · intro g
    apply sup_le
    · intro f hf
      change bigTranslate F g f ∈ B ⊔ C
      have h : bigTranslate F g f ∈ B := hb.2.2 g hf
      exact (show B ≤ B ⊔ C from le_sup_left) h
    · intro f hf
      change bigTranslate F g f ∈ B ⊔ C
      have h : bigTranslate F g f ∈ C := hc.2.2 g hf
      exact (show C ≤ B ⊔ C from le_sup_right) h

theorem big_stage_exhaust (ha : BigStable A) (hl : BigLocallyFinite A)
    {f : N → F} (hf : f ∈ A) : ∃ B, BigStage A B ∧ f ∈ B := by
  let S := Set.range fun g : N => bigTranslate F g f
  refine ⟨Algebra.adjoin F S,⟨?_,?_,?_⟩,?_⟩
  · apply Algebra.adjoin_le
    rintro _ ⟨g,rfl⟩
    exact ha g hf
  · obtain ⟨s,hs⟩ := hl f hf
    change Submodule.span F (s : Set (N → F)) = Submodule.span F S at hs
    refine ⟨s,?_⟩
    rw [← Algebra.adjoin_span F (s := (s : Set (N → F))),hs,Algebra.adjoin_span]
  · intro g
    apply Algebra.adjoin_le
    rintro _ ⟨t,rfl⟩
    change bigTranslate F g (bigTranslate F t f) ∈ Algebra.adjoin F S
    apply Algebra.subset_adjoin
    refine ⟨g * t,?_⟩
    funext x
    exact congrArg f (mul_assoc x g t).symm
  · apply Algebra.subset_adjoin
    exact ⟨1,funext fun x => congrArg f (mul_one x)⟩

theorem big_stage_minimal (A : Subalgebra F (N → F)) (dim : Subgroup N → ℕ) :
    ∃ B, BigStage A B ∧ ∀ C, BigStage A C →
      dim (bigStabilizer B) ≤ dim (bigStabilizer C) := by
  classical
  have h : ∃ n : ℕ, ∃ B, BigStage A B ∧ dim (bigStabilizer B) = n :=
    ⟨_,⊥,⟨bot_le,Subalgebra.fg_bot,fun _ => bot_le⟩,rfl⟩
  obtain ⟨B,hb,hd⟩ := Nat.find_spec h
  refine ⟨B,hb,fun C hc => ?_⟩
  rw [hd]
  exact Nat.find_min' h ⟨C,hc,rfl⟩

/-- Proper containment of stabilizers has strictly smaller dimension for
connected algebraic subgroups. Under this geometric input a minimal stage
has the stabilizer of the whole algebra. -/
theorem big_stabilizer_minimal (ha : BigStable A) (hl : BigLocallyFinite A)
    (dim : Subgroup N → ℕ)
    (hd : ∀ B C, BigStage A B → BigStage A C → B ≤ C →
      bigStabilizer C < bigStabilizer B → dim (bigStabilizer C) < dim (bigStabilizer B)) :
    ∃ B, BigStage A B ∧ bigStabilizer B = bigStabilizer A ∧
      ∀ C, BigStage A C → B ≤ C → bigStabilizer C = bigStabilizer B := by
  obtain ⟨B,hb,hmin⟩ := big_stage_minimal A dim
  have he (C) (hc : BigStage A C) (h : B ≤ C) : bigStabilizer C = bigStabilizer B := by
    exact (big_stabilizer_anti h).eq_or_lt.resolve_right
      (fun hlt => (not_lt_of_ge (hmin C hc)) (hd B C hb hc h hlt))
  refine ⟨B,hb,le_antisymm ?_ (big_stabilizer_anti hb.1),he⟩
  intro g hg f hf
  obtain ⟨C,hc,hf'⟩ := big_stage_exhaust ha hl hf
  have hg' : g ∈ bigStabilizer (B ⊔ C) := (he _ (big_stage_sup hb hc) le_sup_left).symm ▸ hg
  exact hg' f ((show C ≤ B ⊔ C from le_sup_right) hf')

/-- The affine homogeneous-space input is descent of invariant regular
functions for each finite stage. The ambient regular algebra is O. -/
theorem big_stabilization {O : Subalgebra F (N → F)} (ho : A ≤ O)
    (ha : BigStable A) (hl : BigLocallyFinite A) (dim : Subgroup N → ℕ)
    (hd : ∀ B C, BigStage A B → BigStage A C → B ≤ C →
      bigStabilizer C < bigStabilizer B → dim (bigStabilizer C) < dim (bigStabilizer B))
    (hdesc : ∀ B, BigStage A B → ∀ f ∈ O,
      (∀ g ∈ bigStabilizer B, ∀ x : N, f (g * x) = f x) → f ∈ B) :
    A.FG ∧ ∀ f ∈ O, f ∈ A ↔ ∀ g ∈ bigStabilizer A, ∀ x : N, f (g * x) = f x := by
  obtain ⟨B,hb,he,_⟩ := big_stabilizer_minimal ha hl dim hd
  have hd' (f) (hf : f ∈ O) (hi : ∀ g ∈ bigStabilizer A, ∀ x : N, f (g * x) = f x) :
      f ∈ B := hdesc B hb f hf (by rw [he]; exact hi)
  have hAB : A ≤ B := fun f hf => hd' f (ho hf) (fun _ hg => hg f hf)
  exact ⟨(le_antisymm hb.1 hAB) ▸ hb.2.1,
    fun f hf => ⟨fun ha' _ hg => hg f ha',fun hi => hb.1 (hd' f hf hi)⟩⟩

end Manin
