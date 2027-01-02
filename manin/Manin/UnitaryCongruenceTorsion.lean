import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Filtration

/-! §28, arXiv:2612.37749v1, lines 6644–6649. At an unramified place of odd
residue characteristic the rational prime generates the maximal ideal.
The first congruence condition is imposed on the matrix in a lattice basis. -/
namespace Manin

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {p n a : ℕ}

private lemma binomial_remainder {S : Type*} [Ring S] [Algebra R S] (s : R) (A : S)
    (hn : 2 ≤ n) :
    ∃ B : S, (1 + s • A) ^ n =
      1 + s • ((n : R) • A + s • ((n.choose 2 : R) • A ^ 2 + s • B)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  have he : n = m + 2 := by omega
  let f := fun i : ℕ ↦ (s • A) ^ i * (n.choose i : S)
  have h : (1 + s • A) ^ n = ∑ i ∈ Finset.range (n + 1), f i := by
    rw [add_comm, (Commute.one_right _).add_pow]
    simp only [f, one_pow, mul_one]
  refine ⟨∑ i ∈ Finset.range m, s ^ i • (A ^ (i + 3) * (n.choose (i + 3) : S)), ?_⟩
  rw [h, he, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ', ← he]
  have hc (x : S) (j : ℕ) : x * (j : S) = (j : R) • x := by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_comm]
  simp only [f, Nat.zero_add, Nat.add_assoc, Nat.reduceAdd, pow_zero, Nat.choose_zero_right,
    Nat.cast_one, mul_one, pow_one,
    Nat.choose_one_right, smul_pow, smul_mul_assoc, hc, smul_add, Finset.smul_sum, one_smul,
    ← mul_smul, pow_add, pow_succ', mul_assoc, mul_left_comm, mul_comm, add_assoc,
    add_left_comm, add_comm]

private lemma congruence_power {S : Type*} [Ring S] [Algebra R S] (A : S)
    (hp : p.Prime) (hp₂ : 2 < p) (ha : 0 < a) (hn : n.Prime) :
    ∃ (b : ℕ) (c : ℕ) (B : S), 0 < b ∧ p.Coprime c ∧
      (1 + (p : R) ^ a • A) ^ n = 1 + (p : R) ^ b • ((c : R) • A + (p : R) • B) := by
  obtain ⟨B, hB⟩ := binomial_remainder ((p : R) ^ a) A hn.two_le
  obtain ⟨t, ht⟩ := dvd_pow_self (p : R) ha.ne'
  rw [hB]
  by_cases h : p ∣ n
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hn).mp h
    obtain ⟨u, hu⟩ := hp.dvd_choose_self (by decide : 2 ≠ 0) hp₂
    refine ⟨a + 1, 1, t • ((u : R) • A ^ 2 + t • B), Nat.succ_pos _,
      Nat.coprime_one_right _, ?_⟩
    rw [hu, Nat.cast_mul, Nat.cast_one, one_smul, pow_succ (p : R) a, mul_smul ((p : R) ^ a)]
    apply congrArg (fun z ↦ 1 + (p : R) ^ a • z)
    rw [ht]
    simp only [mul_smul, smul_add, smul_comm t (p : R)]
  · refine ⟨a, n, t • ((n.choose 2 : R) • A ^ 2 + (p : R) ^ a • B),
      ha, hp.coprime_iff_not_dvd.mpr h, ?_⟩
    rw [← mul_smul, ← ht]

variable [IsDomain R]

private lemma deeper_of_prime_power_eq_one (hp : p.Prime) (hp₂ : 2 < p)
    (hπ : Irreducible (p : R)) (hn : n.Prime) (ha : 0 < a)
    {A : Matrix ι ι R} (h : (1 + (p : R) ^ a • A) ^ n = 1) :
    ∃ B : Matrix ι ι R, 1 + (p : R) ^ a • A = 1 + (p : R) ^ (a + 1) • B := by
  obtain ⟨b, c, C, _, hc, he⟩ := congruence_power (R := R) A hp hp₂ ha hn
  have hz : (c : R) • A + (p : R) • C = 0 := by
    rw [he, add_eq_left] at h
    ext i j
    have h' := congrArg (fun D : Matrix ι ι R ↦ D i j) h
    simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h'
    exact (mul_eq_zero.mp h').resolve_left (pow_ne_zero _ hπ.ne_zero)
  have hd (i j : ι) : (p : R) ∣ A i j := by
    apply (hc.cast (R := R)).dvd_of_dvd_mul_left
    have h' := congrArg (fun D : Matrix ι ι R ↦ D i j) hz
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h'
    rw [eq_neg_of_add_eq_zero_left h', dvd_neg]
    exact dvd_mul_right _ _
  choose B hB using hd
  refine ⟨B, ?_⟩
  have hA : A = (p : R) • B := Matrix.ext hB
  rw [hA, pow_succ, mul_smul]

private lemma eq_one_of_prime_power_eq_one [IsDiscreteValuationRing R]
    (hp : p.Prime) (hp₂ : 2 < p) (hπ : Irreducible (p : R)) (hn : n.Prime)
    {X : Matrix ι ι R} (hX : ∃ A, X = 1 + (p : R) • A) (h : X ^ n = 1) : X = 1 := by
  have hdepth (a : ℕ) : ∃ A, X = 1 + (p : R) ^ (a + 1) • A := by
    induction a with
    | zero => simpa using hX
    | succ a ih =>
      obtain ⟨A, hA⟩ := ih
      rw [hA]
      exact deeper_of_prime_power_eq_one hp hp₂ hπ hn (Nat.succ_pos _) (hA ▸ h)
  have ht : Ideal.span ({(p : R)} : Set R) ≠ ⊤ :=
    mt Ideal.span_singleton_eq_top.mp hπ.not_isUnit
  apply sub_eq_zero.mp
  ext i j
  change (X - 1) i j ∈ (⊥ : Ideal R)
  rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing _ ht, Ideal.mem_iInf]
  intro a
  obtain ⟨A, hA⟩ := hdepth a
  rw [hA, add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  exact (pow_dvd_pow _ (Nat.le_succ _)).trans (dvd_mul_right _ _)

/-- A matrix reducing to the identity over an odd unramified DVR has no nontrivial
finite order. The uniformizer hypothesis says that the rational prime generates the
maximal ideal. -/
theorem unitary_first_congruence_eq_one [IsDiscreteValuationRing R]
    (hp : p.Prime) (hp₂ : 2 < p) (hπ : Irreducible (p : R))
    {X : Matrix ι ι R} (hX : ∃ A, X = 1 + (p : R) • A) (h : IsOfFinOrder X) : X = 1 := by
  obtain ⟨n, hn, he⟩ := h.exists_pow_eq_one
  clear h
  induction n using Nat.strong_induction_on generalizing X with
  | h n ih =>
    by_cases hn₁ : n = 1
    · simpa [hn₁] using he
    obtain ⟨q, hq, k, hk⟩ := Nat.exists_prime_and_dvd hn₁
    rw [hk, pow_mul] at he
    have hk₀ : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp [hk] at hn)
    have hk₁ : k < n := by rw [hk]; exact lt_mul_of_one_lt_left hk₀ hq.one_lt
    apply eq_one_of_prime_power_eq_one hp hp₂ hπ hq hX
    apply ih k hk₁ (X := X ^ q) _ hk₀ he
    obtain ⟨A, rfl⟩ := hX
    obtain ⟨B, hB⟩ := binomial_remainder (p : R) A hq.two_le
    exact ⟨_, hB⟩

/-- A finite group acting on a local lattice in a chosen basis acts trivially if its
matrices reduce to the identity. -/
theorem unitary_finite_lattice_action_eq_one [IsDiscreteValuationRing R]
    (hp : p.Prime) (hp₂ : 2 < p) (hπ : Irreducible (p : R))
    {G : Type*} [Group G] [Finite G] (ρ : G →* Matrix ι ι R)
    (hρ : ∀ g i j, (ρ g - 1) i j ∈ IsLocalRing.maximalIdeal R) (g : G) : ρ g = 1 := by
  apply unitary_first_congruence_eq_one hp hp₂ hπ _ (ρ.isOfFinOrder (isOfFinOrder_of_finite g))
  have hd (i j : ι) : (p : R) ∣ (ρ g - 1) i j := by
    simpa only [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] using hρ g i j
  choose A hA using hd
  exact ⟨A, sub_eq_iff_eq_add'.mp (Matrix.ext hA)⟩

end Manin
