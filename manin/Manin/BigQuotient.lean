import Manin.BigStabilizer
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.Data.Quot

/-! §10. The quotient by left multiplication has fibers M g, called
right cosets in Mathlib. No normality or group structure on the quotient
is used. The section obtained by choice is set-theoretic. Statements
about regular functions apply to any section with the stated regularity. -/

namespace Manin

variable {N F : Type*} [Group N] [Field F]

abbrev BigQuotient (M : Subgroup N) := Quotient (QuotientGroup.rightRel M)

noncomputable def bigProjection (M : Subgroup N) : N → BigQuotient M :=
  Quotient.mk (QuotientGroup.rightRel M)

theorem big_projection_eq (M : Subgroup N) (x y : N) :
    bigProjection M x = bigProjection M y ↔ y * x⁻¹ ∈ M := by
  exact ⟨fun h => QuotientGroup.rightRel_apply.mp (Quotient.exact h),
    fun h => Quotient.sound (QuotientGroup.rightRel_apply.mpr h)⟩

theorem big_projection_mul (M : Subgroup N) (m : M) (x : N) :
    bigProjection M ((m : N) * x) = bigProjection M x := by
  symm
  apply (big_projection_eq M _ _).mpr
  simp

theorem big_section (M : Subgroup N) :
    ∃ σ : BigQuotient M → N, Function.RightInverse σ (bigProjection M) ∧
      σ (bigProjection M 1) = 1 := by
  classical
  refine ⟨fun y => if y = bigProjection M 1 then 1 else y.out, ?_, by simp⟩
  intro y
  change bigProjection M (if y = bigProjection M 1 then 1 else y.out) = y
  by_cases h : y = bigProjection M 1
  · rw [if_pos h]; exact h.symm
  · rw [if_neg h]; exact Quotient.out_eq y

variable {M : Subgroup N}

noncomputable def bigFactor (σ : BigQuotient M → N)
    (hs : Function.RightInverse σ (bigProjection M)) (g : N) : M :=
  ⟨g * (σ (bigProjection M g))⁻¹,(big_projection_eq M _ _).mp (hs _)⟩

theorem big_factor_mul (σ : BigQuotient M → N)
    (hs : Function.RightInverse σ (bigProjection M)) (m : M) (y : BigQuotient M) :
    bigFactor σ hs ((m : N) * σ y) = m := by
  apply Subtype.ext
  change (m : N) * σ y * (σ (bigProjection M ((m : N) * σ y)))⁻¹ = m
  rw [big_projection_mul,hs y,mul_inv_cancel_right]

noncomputable def bigProduct (σ : BigQuotient M → N)
    (hs : Function.RightInverse σ (bigProjection M)) : (M × BigQuotient M) ≃ N where
  toFun p := p.1.val * σ p.2
  invFun g := (bigFactor σ hs g,bigProjection M g)
  left_inv := by
    rintro ⟨m,y⟩
    exact Prod.ext (big_factor_mul σ hs m y) ((big_projection_mul M m _).trans (hs y))
  right_inv := by
    intro g
    change g * (σ (bigProjection M g))⁻¹ * σ (bigProjection M g) = g
    rw [inv_mul_cancel_right]

theorem big_fiber_translate (σ : BigQuotient M → N) (m : M) (y y' : BigQuotient M) :
    (m : N) * σ y' = ((m : N) * σ y) * ((σ y)⁻¹ * σ y') := by
  rw [← mul_assoc,mul_inv_cancel_right]

variable {A O : Subalgebra F (N → F)}

theorem big_stabilizer_fiber (ha : BigStable A) (x y : N) :
    bigProjection (bigStabilizer A) x = bigProjection (bigStabilizer A) y ↔
      ∀ f ∈ A, f x = f y := by
  rw [big_projection_eq]
  constructor
  · intro h f hf
    simpa using (h f hf x).symm
  · intro h
    apply (big_stabilizer_iff ha _).mpr
    intro f hf
    have e := h (bigTranslate F x⁻¹ f) (ha _ hf)
    change f (x * x⁻¹) = f (y * x⁻¹) at e
    simpa using e.symm

theorem big_quotient_descent (ha : BigStable A) {f : N → F} (hf : f ∈ A) :
    ∃ φ : BigQuotient (bigStabilizer A) → F,
      ∀ x, f x = φ (bigProjection (bigStabilizer A) x) := by
  obtain ⟨σ,hs,_⟩ := big_section (bigStabilizer A)
  exact ⟨fun y => f (σ y),fun x => (big_stabilizer_fiber ha _ _).mp (hs _).symm f hf⟩

theorem big_quotient_regular (ha : BigStable A)
    (hdesc : ∀ f ∈ O, f ∈ A ↔ ∀ g ∈ bigStabilizer A, ∀ x : N, f (g * x) = f x)
    {f : N → F} (hf : f ∈ O) :
    f ∈ A ↔ ∃ φ : BigQuotient (bigStabilizer A) → F,
      ∀ x, f x = φ (bigProjection (bigStabilizer A) x) := by
  refine ⟨big_quotient_descent ha,?_⟩
  rintro ⟨φ,hφ⟩
  apply (hdesc f hf).mpr
  intro g hg x
  rw [hφ (g * x),hφ x,big_projection_mul (bigStabilizer A) ⟨g,hg⟩ x]

theorem big_stabilizer_ne_bot
    (hdesc : ∀ f ∈ O, f ∈ A ↔ ∀ g ∈ bigStabilizer A, ∀ x : N, f (g * x) = f x)
    (hproper : ¬ O ≤ A) : bigStabilizer A ≠ ⊥ := by
  intro h
  apply hproper
  intro f hf
  apply (hdesc f hf).mpr
  intro g hg x
  rw [h,Subgroup.mem_bot] at hg
  rw [hg,one_mul]

theorem big_stabilizer_top (h : ∀ f ∈ A, ∀ x y, f x = f y) :
    bigStabilizer A = ⊤ := by
  exact top_unique (fun _ _ f hf x => h f hf _ x)

noncomputable def bigSharp (σ : BigQuotient M → N)
    (hs : Function.RightInverse σ (bigProjection M)) (f : M → F) (g : N) : F :=
  f (bigFactor σ hs g)

omit [Field F] in
theorem big_sharp_mul (σ : BigQuotient M → N)
    (hs : Function.RightInverse σ (bigProjection M)) (f : M → F) (m : M) (y : BigQuotient M) :
    bigSharp σ hs f ((m : N) * σ y) = f m := by
  rw [bigSharp,big_factor_mul]

theorem big_sharp_not_mem (σ : BigQuotient (bigStabilizer A) → N)
    (hs : Function.RightInverse σ (bigProjection (bigStabilizer A)))
    {f : bigStabilizer A → F} (hf : ∃ m, f m ≠ f 1) : bigSharp σ hs f ∉ A := by
  obtain ⟨m,hm⟩ := hf
  let y := bigProjection (bigStabilizer A) 1
  intro h
  apply hm
  calc
    f m = bigSharp σ hs f ((m : N) * σ y) := (big_sharp_mul σ hs f m y).symm
    _ = bigSharp σ hs f (σ y) := m.property _ h _
    _ = f 1 := by simpa using big_sharp_mul σ hs f 1 y

/-- For a regular lift of a nontrivial additive character of the subgroup,
the defining no-pole condition on the critical set must fail somewhere.
The order can take values in the extended integers to include zero. -/
theorem big_sharp_pole {J Γ : Type*} [LinearOrder Γ] [Zero Γ] (I : Set J)
    (ord : J → (N → F) → Γ)
    (hord : ∀ h ∈ O, (∀ j ∈ I, 0 ≤ ord j h) → h ∈ A)
    (σ : BigQuotient (bigStabilizer A) → N)
    (hs : Function.RightInverse σ (bigProjection (bigStabilizer A)))
    {f : bigStabilizer A →* Multiplicative F} (hf : f ≠ 1)
    (hreg : bigSharp σ hs (fun m => (f m).toAdd) ∈ O) :
    ∃ j ∈ I, ord j (bigSharp σ hs (fun m => (f m).toAdd)) < 0 := by
  obtain ⟨m,hm⟩ := DFunLike.exists_ne hf
  have hn : (f m).toAdd ≠ (f 1).toAdd := by
    rw [map_one]
    exact hm
  by_contra h
  apply big_sharp_not_mem σ hs (f := fun z => (f z).toAdd) ⟨m,hn⟩
  exact hord _ hreg (fun j hj => le_of_not_gt (fun hlt => h ⟨j,hj,hlt⟩))

end Manin
