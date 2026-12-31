import Manin.BigQuotient
import Mathlib.Data.Finset.Card
import Mathlib.Topology.Instances.Real.Lemmas

/-! Theorem 10.1. Identify the rational points in a fiber of an open
set with the subgroup points that remain after deletion in Proposition
11.2. The section need not take values in the open set. -/

namespace Manin
open Filter Topology

section General

variable {X T Γ G : Type*} [DecidableEq T]
    {A : ℝ → Finset X} {W : T → ℝ → Finset Γ} {i : X → G}
    {H : G → ℝ} {L : T → Γ → ℝ} {q : X → T}
    {keep : T → Γ → Prop} [∀ t, DecidablePred (keep t)]

/-- The parameterization concerns the whole fiber and is independent of
the cutoff. Compatibility of the two heights restricts it to each ball. -/
theorem big_window_count (φ : ∀ t, {γ // keep t γ} → X)
    (hq : ∀ t γ, q (φ t γ) = t) (hinj : ∀ t, Function.Injective (φ t))
    (hcover : ∀ t x, q x = t → ∃ γ, φ t γ = x)
    (hH : ∀ t γ, H (i (φ t γ)) = L t γ.val)
    (hA : ∀ B x, x ∈ A B ↔ H (i x) ≤ B)
    (hW : ∀ t B γ, γ ∈ W t B ↔ L t γ ≤ B) (t : T) (B : ℝ) :
    ((A B).filter fun x => q x = t).card = ((W t B).filter (keep t)).card := by
  let p (γ : Γ) (h : γ ∈ (W t B).filter (keep t)) : {γ // keep t γ} :=
    ⟨γ,(Finset.mem_filter.mp h).2⟩
  symm
  refine Finset.card_bij (fun γ h => φ t (p γ h)) ?_ ?_ ?_
  · intro γ h
    refine Finset.mem_filter.mpr ⟨(hA B _).mpr ?_,hq t _⟩
    rw [hH]
    exact (hW t B γ).mp (Finset.mem_filter.mp h).1
  · intro γ h δ k he
    exact congrArg Subtype.val (hinj t he)
  · intro x hx
    obtain ⟨ha,hxt⟩ := Finset.mem_filter.mp hx
    obtain ⟨γ,hγ⟩ := hcover t x hxt
    have hv : L t γ.val ≤ B := by
      rw [← hH t γ,hγ]
      exact (hA B x).mp ha
    exact ⟨γ.val,Finset.mem_filter.mpr ⟨(hW t B _).mpr hv,γ.property⟩,hγ⟩

end General

section Cosets

variable {N Γ : Type*} [Group N] {M : Subgroup N}

noncomputable def bigWindowProjection (M : Subgroup N) (W : Set N) (x : W) :
    ↥(bigProjection M '' W) :=
  ⟨bigProjection M x.val,x.val,x.property,rfl⟩

variable (W : Set N) (e : Γ ≃ M) (σ : BigQuotient M → N)

/-- Take e to be the identity when the subgroup itself indexes the
rational points, or the identification of the diagonal lattice with M. -/
def bigWindowKeep (t : ↥(bigProjection M '' W)) (γ : Γ) : Prop :=
  (e γ : N) * σ t.val ∈ W

noncomputable def bigWindowPoint (t : ↥(bigProjection M '' W))
    (γ : {γ // bigWindowKeep W e σ t γ}) : W :=
  ⟨(e γ.val : N) * σ t.val,γ.property⟩

theorem big_window_point_injective (t : ↥(bigProjection M '' W)) :
    Function.Injective (bigWindowPoint W e σ t) := by
  intro γ δ h
  apply Subtype.ext
  apply e.injective
  apply Subtype.ext
  exact mul_right_cancel (b := σ t.val) (congrArg Subtype.val h)

variable (hs : Function.RightInverse σ (bigProjection M))

include hs in
theorem big_window_projection_point (t : ↥(bigProjection M '' W))
    (γ : {γ // bigWindowKeep W e σ t γ}) :
    bigWindowProjection M W (bigWindowPoint W e σ t γ) = t := by
  apply Subtype.ext
  exact (big_projection_mul M (e γ.val) (σ t.val)).trans (hs t.val)

include hs in
theorem big_window_cover (t : ↥(bigProjection M '' W)) (x : W)
    (hx : bigWindowProjection M W x = t) :
    ∃ γ, bigWindowPoint W e σ t γ = x := by
  have hx' : bigProjection M x.val = t.val := congrArg Subtype.val hx
  let m : M := bigFactor σ hs x.val
  have he : (e (e.symm m) : N) * σ t.val = x.val := by
    rw [e.apply_symm_apply,← hx']
    change x.val * (σ (bigProjection M x.val))⁻¹ * σ (bigProjection M x.val) = x.val
    exact inv_mul_cancel_right _ _
  have hk : bigWindowKeep W e σ t (e.symm m) := by
    rw [bigWindowKeep,he]
    exact x.property
  exact ⟨⟨e.symm m,hk⟩,Subtype.ext he⟩

include hs in
theorem big_window_keep_nonempty (t : ↥(bigProjection M '' W)) :
    ∃ γ, bigWindowKeep W e σ t γ := by
  obtain ⟨x,hx,hp⟩ := t.property
  obtain ⟨γ,_⟩ := big_window_cover W e σ hs t ⟨x,hx⟩ (Subtype.ext hp)
  exact ⟨γ.val,γ.property⟩

variable {G : Type*} [DecidableEq ↥(bigProjection M '' W)]
    [∀ t, DecidablePred (bigWindowKeep W e σ t)]
    {A : ℝ → Finset W} {U : ↥(bigProjection M '' W) → ℝ → Finset Γ}
    {i : W → G} {H : G → ℝ} {L : ↥(bigProjection M '' W) → Γ → ℝ}
    (hH : ∀ t γ, H (i (bigWindowPoint W e σ t γ)) = L t γ.val)
    (hA : ∀ B x, x ∈ A B ↔ H (i x) ≤ B)
    (hU : ∀ t B γ, γ ∈ U t B ↔ L t γ ≤ B)

include hs hH hA hU

theorem big_window_count_of_cosets (t : ↥(bigProjection M '' W)) (B : ℝ) :
    ((A B).filter fun x => bigWindowProjection M W x = t).card =
      ((U t B).filter (bigWindowKeep W e σ t)).card :=
  big_window_count (bigWindowPoint W e σ) (big_window_projection_point W e σ hs)
    (big_window_point_injective W e σ) (big_window_cover W e σ hs) hH hA hU t B

theorem big_window_limit_of_cosets {V : ↥(bigProjection M '' W) → ℝ → ℝ}
    (h : ∀ t, Tendsto (fun B => (((U t B).filter (bigWindowKeep W e σ t)).card : ℝ) / V t B)
      atTop (𝓝 1)) (t : ↥(bigProjection M '' W)) :
    Tendsto (fun B => (((A B).filter fun x => bigWindowProjection M W x = t).card : ℝ) / V t B)
      atTop (𝓝 1) := by
  simp_rw [big_window_count_of_cosets W e σ hs hH hA hU t]
  exact h t

end Cosets
end Manin
