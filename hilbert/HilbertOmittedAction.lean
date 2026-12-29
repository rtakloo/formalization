import HilbertFiniteCylinder

/-! §24. Removing unindexed components of a point on the cylinder
changes it by right multiplication by a compact integral element.
This applies to matrix coefficients when the right vector is fixed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter
open scoped Classical InnerProductSpace
variable {F : Type} [Field F] [NumberField F] (T : Finset (FinitePlace F))

def finiteTruncate (x : FinitePGL F) : FinitePGL F :=
  ⟨fun w => if w ∈ T then x w else 1,by
    refine eventually_cofinite.mpr (T.finite_toSet.subset ?_)
    intro w hw
    by_contra hn
    apply hw
    change w ∉ T at hn
    simp only [if_neg hn]
    exact (integralPGL (fieldAt w)).one_mem⟩

theorem truncate_inside (x : FinitePGL F) (w : FinitePlace F) (hw : w ∈ T) :
    finiteTruncate T x w = x w := if_pos hw

theorem truncate_outside (x : FinitePGL F) (w : FinitePlace F) (hw : w ∉ T) :
    finiteTruncate T x w = 1 := if_neg hw

def omittedUnits : Subgroup (FinitePGL F) := finiteCylinder T ⊓ (finiteProjection T).ker

theorem truncate_difference {x : FinitePGL F} (hx : x ∈ finiteCylinder T) :
    (finiteTruncate T x)⁻¹ * x ∈ omittedUnits T := by
  constructor
  · apply (finiteCylinder T).mul_mem _ hx
    apply (finiteCylinder T).inv_mem
    intro w hw
    rw [truncate_outside T x w hw]
    exact (integralPGL (fieldAt w)).one_mem
  change finiteProjection T ((finiteTruncate T x)⁻¹ * x) = 1
  rw [map_mul,map_inv,inv_mul_eq_one]
  funext w
  exact truncate_inside T x w.val w.property

theorem omitted_invariant {B : Type} (b : FinitePGL F → B)
    (hi : ∀ x, ∀ k ∈ omittedUnits T, b (x*k) = b x)
    (x : FinitePGL F) (hx : x ∈ finiteCylinder T) : b x = b (finiteTruncate T x) := by
  simpa using hi (finiteTruncate T x) _ (truncate_difference T hx)

theorem omitted_coefficient {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (ρ : FinitePGL F → X → X) (mul : ∀ a b v, ρ (a*b) v = ρ a (ρ b v))
    (u v : X) (fixed : ∀ k ∈ omittedUnits T, ρ k v = v)
    (x : FinitePGL F) (hx : x ∈ finiteCylinder T) :
    ⟪u,ρ x v⟫_ℂ = ⟪u,ρ (finiteTruncate T x) v⟫_ℂ :=
  omitted_invariant T (fun y => ⟪u,ρ y v⟫_ℂ)
    (fun y k hk => by dsimp only; rw [mul,fixed k hk]) x hx

theorem omitted_compact : IsCompact (omittedUnits T : Set (FinitePGL F)) := by
  let B := fun w : FinitePlace F => if w ∈ T then ({1} : Set (LocalPGL (fieldAt w))) else unitAt w
  have hb (w : FinitePlace F) : IsCompact (B w) := by
    unfold B
    split
    · exact isCompact_singleton
    exact integralPGL_compact w
  have eq : (omittedUnits T : Set (FinitePGL F)) = {x : FinitePGL F | ∀ w, x w ∈ B w} := by
    ext x
    change (x ∈ finiteCylinder T ∧ finiteProjection T x = 1) ↔ ∀ w, x w ∈ B w
    constructor
    · rintro ⟨hx,he⟩ w
      unfold B
      split
      · rename_i hw
        exact congrFun he ⟨w,hw⟩
      exact hx _ ‹_›
    intro hx
    refine ⟨fun w hw => ?_,?_⟩
    · simpa only [B,if_neg hw] using hx w
    funext w
    exact (show x w.val = 1 by simpa only [B,if_pos w.property,Set.mem_singleton_iff] using hx w.val)
  rw [eq]
  exact restricted_box_compact unitAt T B hb (fun w hw => by simp [B,hw])

end QuadraticTwists.Hilbert.Hecke
