import Manin.EntropyCanonicalStageViews
import Manin.UnitaryMarkFixed

/-! A prime-only instance of the unrestricted block law in §§28–30.
The right-K-coset contact factors are not present in this law. -/

namespace Manin

open NumberField
open scoped Classical

variable {ι α : Type} [Fintype ι] [Fintype α] {K : ι → Type}
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] {S : Finset ℕ} {B : ℕ}

/-- Restrict a fixed grid of windows to one stage without changing its primes or places. -/
def primeStageWindow (w : UnitaryMarkWindows K S (Fin B × α)) (b : Fin B) :
    UnitaryMarkWindows K S α where
  label a := w.label (b, a)
  window a := w.window (b, a)
  eligible a p hp := w.eligible (b, a) p hp
  separate a c hac := w.separate (b, a) (b, c) (by
    intro he
    exact hac (congrArg Prod.snd he))
  place a p := w.place (b, a) p
  linear a p := w.linear (b, a) p
  labeled a p := w.labeled (b, a) p

omit [Fintype α] in
/-- Different stages of the same grid cannot choose the same rational prime. -/
theorem prime_stage_windows_disjoint (w : UnitaryMarkWindows K S (Fin B × α))
    {b c : Fin B} (hbc : b ≠ c) (a a' : α) :
    Disjoint ((primeStageWindow w b).window a) ((primeStageWindow w c).window a') := by
  exact w.separate (b, a) (c, a') (by
    intro he
    exact hbc (congrArg Prod.fst he))

theorem prime_stage_selected_disjoint (w : UnitaryMarkWindows K S (Fin B × α))
    {b c : Fin B} (hbc : b ≠ c)
    (x : UnitaryMarkChoice (primeStageWindow w b))
    (y : UnitaryMarkChoice (primeStageWindow w c)) :
    Disjoint (unitaryMarkPrimes (primeStageWindow w b) x)
      (unitaryMarkPrimes (primeStageWindow w c) y) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨a, ha⟩ := (unitary_mem_mark_primes (primeStageWindow w b) x).mp hp
  obtain ⟨a', ha'⟩ := (unitary_mem_mark_primes (primeStageWindow w c) y).mp hq
  have hp' : p ∈ (primeStageWindow w b).window a := by
    rw [← ha]
    exact (x a).property
  have hq' : p ∈ (primeStageWindow w c).window a' := by
    rw [← ha']
    exact (y a').property
  exact Finset.disjoint_left.mp (prime_stage_windows_disjoint w hbc a a') hp' hq'

/-- Canonical stages are numbered 1 through B; the global grid uses zero-based `Fin B`. -/
def primeStageOrdinal (hB : 0 < B) (d : ℕ) : Fin B :=
  ⟨(d - 1) % B, Nat.mod_lt _ hB⟩

theorem prime_stage_ordinal (hB : 0 < B) (b : Fin B) :
    primeStageOrdinal hB (b.val + 1) = b := by
  apply Fin.ext
  simp [primeStageOrdinal, Nat.mod_eq_of_lt b.isLt]

abbrev PrimeStageBlock (w : UnitaryMarkWindows K S (Fin B × α))
    (hB : 0 < B) (d : ℕ) : Type :=
  UnitaryMarkChoice (primeStageWindow w (primeStageOrdinal hB d))

noncomputable def primeStageWeight (w : UnitaryMarkWindows K S (Fin B × α))
    (hB : 0 < B) (d : ℕ) (x : PrimeStageBlock w hB d) : ℝ :=
  unitaryMarkProbability (primeStageWindow w (primeStageOrdinal hB d)) x

theorem prime_stage_weight_nonneg (w : UnitaryMarkWindows K S (Fin B × α))
    (hB : 0 < B) (d : ℕ) (x : PrimeStageBlock w hB d) :
    0 ≤ primeStageWeight w hB d x :=
  unitary_mark_probability_nonneg _ x

theorem prime_stage_weight_one (w : UnitaryMarkWindows K S (Fin B × α))
    (hB : 0 < B) (hw : ∀ b : Fin B, ∀ a : α, (w.window (b, a)).Nonempty)
    (d : ℕ) :
    (∑ x : PrimeStageBlock w hB d, primeStageWeight w hB d x) = 1 := by
  exact unitary_mark_probability_sum _ (fun a => hw _ a)

theorem prime_stage_probability_transport (w : UnitaryMarkWindows K S (Fin B × α))
    {i j : Fin B} (h : i = j) (x : UnitaryMarkChoice (primeStageWindow w i)) :
    unitaryMarkProbability (primeStageWindow w i) x =
      unitaryMarkProbability (primeStageWindow w j) (h ▸ x) := by
  cases h
  rfl

/-- At canonical ordinal `b+1`, the weight is exactly the fixed stage's
reciprocal-prime weight, without a collision restriction or renormalization. -/
theorem prime_stage_weight_at (w : UnitaryMarkWindows K S (Fin B × α))
    (hB : 0 < B) (b : Fin B)
    (x : PrimeStageBlock w hB (b.val + 1)) :
    primeStageWeight w hB (b.val + 1) x =
      unitaryMarkProbability (primeStageWindow w b)
        (prime_stage_ordinal hB b ▸ x) := by
  unfold primeStageWeight
  exact prime_stage_probability_transport w (prime_stage_ordinal hB b) x

/-- This is an actual reciprocal-prime law, with the grid's fixed eligible windows. -/
theorem prime_stage_laws (w : UnitaryMarkWindows K S (Fin B × α))
    (hB : 0 < B) (hw : ∀ b : Fin B, ∀ a : α, (w.window (b, a)).Nonempty)
    {T : ℕ} (hT : 0 < T) :
    Replay.Canonical.Laws (primeStageWeight w hB) T := by
  refine ⟨hT, ?_, ?_⟩
  · intro d x
    exact prime_stage_weight_nonneg w hB d x
  · intro d
    exact prime_stage_weight_one w hB hw d

/-- The prime-only common sample starts with a unit seed. -/
def primeStageSeed : Replay.Canonical.Seed Unit Unit Unit Unit where
  e := fun _ => 1
  pos := by intro _; norm_num
  norm := by simp
  init := fun _ => ((), (), ())

theorem prime_stage_pool_nonneg (w : UnitaryMarkWindows K S (Fin B × α))
    (hB : 0 < B) (hw : ∀ b : Fin B, ∀ a : α, (w.window (b, a)).Nonempty)
    {T : ℕ} (hT : 0 < T)
    (x : Replay.Pool Unit (PrimeStageBlock w hB) T 0 B) :
    0 ≤ Replay.poolMass (primeStageWeight w hB) primeStageSeed.e x := by
  exact Replay.Canonical.pool_nn (l := prime_stage_laws w hB hw hT)
    (a := primeStageSeed) x

theorem prime_stage_pool_one (w : UnitaryMarkWindows K S (Fin B × α))
    (hB : 0 < B) (hw : ∀ b : Fin B, ∀ a : α, (w.window (b, a)).Nonempty)
    {T : ℕ} (hT : 0 < T) :
    (∑ x : Replay.Pool Unit (PrimeStageBlock w hB) T 0 B,
      Replay.poolMass (primeStageWeight w hB) primeStageSeed.e x) = 1 := by
  exact Replay.Canonical.pool_one (l := prime_stage_laws w hB hw hT)
    (a := primeStageSeed)

end Manin

#print axioms Manin.prime_stage_windows_disjoint
#print axioms Manin.prime_stage_selected_disjoint
#print axioms Manin.prime_stage_ordinal
#print axioms Manin.prime_stage_weight_nonneg
#print axioms Manin.prime_stage_weight_one
#print axioms Manin.prime_stage_probability_transport
#print axioms Manin.prime_stage_weight_at
#print axioms Manin.prime_stage_laws
#print axioms Manin.prime_stage_pool_nonneg
#print axioms Manin.prime_stage_pool_one
