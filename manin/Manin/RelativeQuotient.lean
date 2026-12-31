import Mathlib.Topology.Algebra.Group.Basic

/-! Section 9. The left quotient of the mixed group by its rational
lattice has the same points and quotient topology as the unipotent quotient. -/
namespace Manin

variable {T N G X : Type*} [Group T] [Group N] [Group G]
    [TopologicalSpace T] [TopologicalSpace N] [TopologicalSpace G] [TopologicalSpace X]
    (e : T × N ≃ₜ G) {c : T → N → N} {Γ : Subgroup N} {Δ : Subgroup G}
    {p : G → X} {q : N → X}

theorem relative_mixed_conjugate
    (hmul : ∀ a n b m, e (a,n) * e (b,m) = e (a*b, c b n*m))
    (hlattice : ∀ a n, e (a,n) ∈ Δ ↔ n ∈ Γ) (b : T) {n : N} (hn : n ∈ Γ) :
    c b n ∈ Γ := by
  have h := Δ.mul_mem ((hlattice 1 n).mpr hn) ((hlattice b 1).mpr Γ.one_mem)
  rw [hmul,mul_one] at h
  exact (hlattice _ _).mp h

theorem relative_mixed_quotient
    (hmul : ∀ a n b m, e (a,n) * e (b,m) = e (a*b, c b n*m))
    (h1 : ∀ n, c 1 n = n) (hlattice : ∀ a n, e (a,n) ∈ Δ ↔ n ∈ Γ)
    (hpq : ∀ a n, p (e (a,n)) = q n)
    (hopen : IsOpenMap q) (hc : Continuous q) (hs : Function.Surjective q)
    (hinv : ∀ (w : Γ) n, q (w • n) = q n)
    (hfiber : ∀ n m, q n = q m → ∃ w : Γ, w • n = m) :
    IsOpenMap p ∧ Continuous p ∧ Function.Surjective p ∧
    (∀ (δ : Δ) g, p (δ • g) = p g) ∧
    (∀ g g', p g = p g' → ∃ δ : Δ, δ • g = g') := by
  have hp : p = q ∘ Prod.snd ∘ e.symm := by
    funext g
    obtain ⟨⟨a,n⟩,rfl⟩ := e.surjective g
    rw [Function.comp_apply,Function.comp_apply,e.symm_apply_apply]
    exact hpq a n
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [hp]
    exact hopen.comp (isOpenMap_snd.comp e.symm.isOpenMap)
  · rw [hp]
    exact hc.comp (continuous_snd.comp e.symm.continuous)
  · intro x
    obtain ⟨n,rfl⟩ := hs x
    exact ⟨e (1,n),hpq 1 n⟩
  · intro δ g
    obtain ⟨⟨a,n⟩,he⟩ := e.surjective (δ : G)
    obtain ⟨⟨b,m⟩,rfl⟩ := e.surjective g
    have hn : n ∈ Γ := (hlattice a n).mp (by rw [he]; exact δ.property)
    have hw := relative_mixed_conjugate e hmul hlattice b hn
    change p ((δ : G) * e (b,m)) = p (e (b,m))
    rw [← he,hmul,hpq,hpq]
    exact hinv ⟨c b n,hw⟩ m
  · intro g g' h
    obtain ⟨⟨a,n⟩,rfl⟩ := e.surjective g
    obtain ⟨⟨b,m⟩,rfl⟩ := e.surjective g'
    rw [hpq,hpq] at h
    obtain ⟨w,hw⟩ := hfiber n m h
    change (w : N) * n = m at hw
    refine ⟨⟨e (b,(w : N)) * (e (a,1))⁻¹, Δ.mul_mem ((hlattice _ _).mpr w.property)
      (Δ.inv_mem ((hlattice _ _).mpr Γ.one_mem))⟩,?_⟩
    change e (b,(w : N)) * (e (a,1))⁻¹ * e (a,n) = e (b,m)
    have he : e (a,n) = e (a,1) * e (1,n) := by rw [hmul,h1,mul_one,one_mul]
    rw [he,mul_assoc,inv_mul_cancel_left,hmul,h1,mul_one,hw]

end Manin
