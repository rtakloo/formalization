import Manin.BigCritical
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.SetTheory.Cardinal.Finite

/-! §12.2, Corollary on relative cells. In the orbit-sum basis a coefficient
downstairs is repeated on all geometric primes in an orbit. The acting group
need not itself be finite. -/
namespace Manin

variable {Γ I J : Type*} [Group Γ] [MulAction Γ I] {p : I → J}

/-- An invariant coefficient on geometric boundary primes descends uniquely
along a surjection whose fibers are the orbits. -/
theorem schubert_coefficient (hp : Function.Surjective p)
    (horb : ∀ i i', p i = p i' ↔ MulAction.orbitRel Γ I i i')
    {a : I → ℝ} (ha : ∀ g : Γ, ∀ i, a (g • i) = a i) :
    ∃! b : J → ℝ, ∀ i, b (p i) = a i := by
  let r := Function.surjInv hp
  have hr : ∀ j, p (r j) = j := Function.surjInv_eq hp
  refine ⟨fun j => a (r j), ?_, ?_⟩
  · intro i
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp ((horb _ _).mp (hr (p i))))
    exact (congrArg a hg.symm).trans (ha g i)
  · intro b hb
    funext j
    simpa only [hr] using hb (r j)

/-- The given indexing of rational boundary primes identifies them with the
actual orbit quotient. -/
noncomputable def schubertOrbitEquiv (hp : Function.Surjective p)
    (horb : ∀ i i', p i = p i' ↔ MulAction.orbitRel Γ I i i') :
    MulAction.orbitRel.Quotient Γ I ≃ J :=
  Equiv.ofBijective
    (Quotient.lift (s := MulAction.orbitRel Γ I) p (fun i i' h => (horb i i').mpr h)) (by
      constructor
      · intro x y
        induction x using Quotient.inductionOn with
        | _ i =>
          induction y using Quotient.inductionOn with
          | _ i' =>
            intro h
            exact Quotient.sound ((horb i i').mp h)
      · intro j
        obtain ⟨i, rfl⟩ := hp j
        exact ⟨Quotient.mk _ i, rfl⟩)

variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  {L K : I → ℝ} {ℓ κ : J → ℝ}

/-- Repetitions of the coefficients preserve the largest ratio. -/
theorem schubert_bigA (hp : Function.Surjective p)
    (hℓ : ∀ i, ℓ (p i) = L i) (hκ : ∀ i, κ (p i) = K i) :
    bigA L K = bigA ℓ κ := by
  apply le_antisymm
  · rw [bigA, Finset.sup'_le_iff]
    intro i _
    simpa only [hℓ, hκ] using big_ratio_le ℓ κ (p i)
  · rw [bigA, Finset.sup'_le_iff]
    intro j _
    obtain ⟨i, rfl⟩ := hp j
    rw [hℓ, hκ]
    exact big_ratio_le L K i

theorem schubert_critical_iff (hp : Function.Surjective p)
    (hℓ : ∀ i, ℓ (p i) = L i) (hκ : ∀ i, κ (p i) = K i) (i : I) :
    i ∈ bigCritical L K ↔ p i ∈ bigCritical ℓ κ := by
  rw [mem_bigCritical, mem_bigCritical, hℓ, hκ, schubert_bigA hp hℓ hκ]

/-- The orbits represented by critical geometric boundary primes. -/
noncomputable def schubertCriticalOrbits (Γ : Type*) [Group Γ] [MulAction Γ I]
    (L K : I → ℝ) : Set (MulAction.orbitRel.Quotient Γ I) :=
  {o | ∃ i ∈ bigCritical L K, Quotient.mk (MulAction.orbitRel Γ I) i = o}

noncomputable def schubertCriticalOrbitEquiv (hp : Function.Surjective p)
    (horb : ∀ i i', p i = p i' ↔ MulAction.orbitRel Γ I i i')
    (hℓ : ∀ i, ℓ (p i) = L i) (hκ : ∀ i, κ (p i) = K i) :
    ↥(schubertCriticalOrbits Γ L K) ≃ ↥(bigCritical ℓ κ) := by
  refine (schubertOrbitEquiv hp horb).subtypeEquiv ?_
  intro o
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact (schubert_critical_iff hp hℓ hκ i).mp hi
  · induction o using Quotient.inductionOn with
    | _ i =>
      intro hi
      exact ⟨i, (schubert_critical_iff hp hℓ hκ i).mpr hi, rfl⟩

theorem schubert_bigB (hp : Function.Surjective p)
    (horb : ∀ i i', p i = p i' ↔ MulAction.orbitRel Γ I i i')
    (hℓ : ∀ i, ℓ (p i) = L i) (hκ : ∀ i, κ (p i) = K i) :
    bigB ℓ κ = Nat.card ↥(schubertCriticalOrbits Γ L K) := by
  rw [Nat.card_congr (schubertCriticalOrbitEquiv hp horb hℓ hκ),
    Nat.card_eq_fintype_card, Fintype.card_coe, bigB]

/-- Simultaneous descent of the big and anticanonical coefficients, with
positivity, threshold and the arithmetic number of critical primes. -/
theorem schubert_descent (hp : Function.Surjective p)
    (horb : ∀ i i', p i = p i' ↔ MulAction.orbitRel Γ I i i')
    (hL : ∀ g : Γ, ∀ i, L (g • i) = L i) (hK : ∀ g : Γ, ∀ i, K (g • i) = K i)
    (hLp : ∀ i, 0 < L i) (hKp : ∀ i, 0 < K i) :
    ∃ ℓ κ : J → ℝ, (∀ i, ℓ (p i) = L i) ∧ (∀ i, κ (p i) = K i) ∧
      (∀ j, 0 < ℓ j) ∧ (∀ j, 0 < κ j) ∧ bigA L K = bigA ℓ κ ∧
      bigB ℓ κ = Nat.card ↥(schubertCriticalOrbits Γ L K) := by
  obtain ⟨ℓ, hℓ, _⟩ := schubert_coefficient hp horb hL
  obtain ⟨κ, hκ, _⟩ := schubert_coefficient hp horb hK
  refine ⟨ℓ, κ, hℓ, hκ, ?_, ?_, schubert_bigA hp hℓ hκ, schubert_bigB hp horb hℓ hκ⟩
  · intro j
    obtain ⟨i, rfl⟩ := hp j
    rw [hℓ]
    exact hLp i
  · intro j
    obtain ⟨i, rfl⟩ := hp j
    rw [hκ]
    exact hKp i

end Manin
