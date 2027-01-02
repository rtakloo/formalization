import Manin.PGL2BlowupSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Padics.RingHoms

/-! The elementary lattice and probability reductions in the direct cusp
argument of Proposition 36.2. The geometric contact law and comparison with
the actual adelic adjoint minimum are separate, explicit inputs. -/

namespace Manin

/-- A choice of the nonvertical lines at the primes of `a₁` can be encoded by
one residue `t` modulo squarefree `a₁`. The primes of `a₂` select the vertical
line. This is the resulting integral column lattice. -/
def pgl2CuspColumnLattice (a₁ a₂ : ℕ) (t : ℤ) (v : ℤ × ℤ) : Prop :=
  (a₂ : ℤ) ∣ v.1 ∧ (a₁ : ℤ) ∣ v.2 - t * v.1

/-- For a squarefree modulus, divisibility is detected at every prime factor. -/
theorem pgl2_cusp_squarefree_dvd_of_prime_dvd {n : ℕ} {z : ℤ}
    (hsq : Squarefree n) (h : ∀ p ∈ n.primeFactors, (p : ℤ) ∣ z) :
    (n : ℤ) ∣ z := by
  have hpair : ((n.primeFactors : Finset ℕ) : Set ℕ).Pairwise
      (fun p q => IsRelPrime p q) := by
    intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq)
  have hdiv : (∏ p ∈ n.primeFactors, p) ∣ z.natAbs := by
    apply Finset.prod_dvd_of_isRelPrime hpair
    intro p hp
    simpa using (Int.natAbs_dvd_natAbs.mpr (h p hp))
  rw [Nat.prod_primeFactors_of_squarefree hsq] at hdiv
  exact Int.natAbs_dvd_natAbs.mp (by simpa using hdiv)

/-- Local divisibility conditions recover the explicit column lattice for
squarefree norm factors and one global slope `t`. Choosing `t` from the
geometric lines by CRT is a separate input. -/
theorem pgl2_cusp_local_lines_iff_lattice (a₁ a₂ : ℕ) (t x y : ℤ)
    (h₁ : Squarefree a₁) (h₂ : Squarefree a₂) :
    pgl2CuspColumnLattice a₁ a₂ t (x, y) ↔
      (∀ p ∈ a₁.primeFactors, (p : ℤ) ∣ y - t * x) ∧
      (∀ p ∈ a₂.primeFactors, (p : ℤ) ∣ x) := by
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨fun p hp =>
        (show (p : ℤ) ∣ a₁ from by exact_mod_cast Nat.dvd_of_mem_primeFactors hp).trans hy,
      fun p hp =>
        (show (p : ℤ) ∣ a₂ from by exact_mod_cast Nat.dvd_of_mem_primeFactors hp).trans hx⟩
  · rintro ⟨hy, hx⟩
    exact ⟨pgl2_cusp_squarefree_dvd_of_prime_dvd h₂ hx,
      pgl2_cusp_squarefree_dvd_of_prime_dvd h₁ hy⟩

/-- The primewise column-line conditions in `ZMod p` are exactly the model
lattice conditions for a fixed global slope and squarefree norm factors. -/
theorem pgl2_cusp_zmod_lines_iff_lattice (a₁ a₂ : ℕ) (t x y : ℤ)
    (h₁ : Squarefree a₁) (h₂ : Squarefree a₂) :
    pgl2CuspColumnLattice a₁ a₂ t (x, y) ↔
      (∀ p ∈ a₁.primeFactors,
        (y : ZMod p) = (t : ZMod p) * (x : ZMod p)) ∧
      (∀ p ∈ a₂.primeFactors, (x : ZMod p) = 0) := by
  rw [pgl2_cusp_local_lines_iff_lattice a₁ a₂ t x y h₁ h₂]
  constructor
  · rintro ⟨hy, hx⟩
    refine ⟨?_, ?_⟩
    · intro p hp
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (y - t * x) p).mpr (hy p hp)
      simpa only [Int.cast_sub, Int.cast_mul, sub_eq_zero] using h
    · intro p hp
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mpr (hx p hp)
  · rintro ⟨hy, hx⟩
    refine ⟨?_, ?_⟩
    · intro p hp
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (y - t * x) p).mp
      simpa only [Int.cast_sub, Int.cast_mul, sub_eq_zero] using hy p hp
    · intro p hp
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp (hx p hp)

/-- Chinese remainder selection of one slope for arbitrary residues at the
distinct prime factors of a squarefree norm. Geometric line labels and
their Haar law are not inputs to this arithmetic statement. -/
theorem pgl2_cusp_squarefree_crt_slopes (a₁ : ℕ) (hsq : Squarefree a₁)
    (slope : ℕ → ℕ) :
    ∃ t : ℤ, 0 ≤ t ∧ t < a₁ ∧
      ∀ p ∈ a₁.primeFactors, (t : ZMod p) = (slope p : ZMod p) := by
  have hs : ∀ p ∈ a₁.primeFactors, (id p : ℕ) ≠ 0 := by
    intro p hp
    exact (Nat.pos_of_mem_primeFactors hp).ne'
  have hpair : Set.Pairwise (a₁.primeFactors : Set ℕ)
      (fun p q => (id p).Coprime (id q)) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq
  let c := Nat.chineseRemainderOfFinset slope id a₁.primeFactors hs hpair
  have hlt : c.1 < a₁ := by
    simpa only [id_eq, Nat.prod_primeFactors_of_squarefree hsq] using
      (Nat.chineseRemainderOfFinset_lt_prod slope id hs hpair)
  refine ⟨(c.1 : ℤ), by positivity, by exact_mod_cast hlt, ?_⟩
  intro p hp
  simpa only [Int.cast_natCast] using
    (ZMod.natCast_eq_natCast_iff c.1 (slope p) p).mpr (c.2 p hp)

/-- The prime-factor residues determine a unique slope representative below
the squarefree norm. This also covers the empty prime support `a₁ = 1`. -/
theorem pgl2_cusp_squarefree_slopes_injective (a₁ : ℕ) (hsq : Squarefree a₁)
    {t u : ℕ} (ht : t < a₁) (hu : u < a₁)
    (he : ∀ p ∈ a₁.primeFactors, (t : ZMod p) = (u : ZMod p)) : t = u := by
  have hd : (a₁ : ℤ) ∣ (u : ℤ) - (t : ℤ) :=
    pgl2_cusp_squarefree_dvd_of_prime_dvd hsq (by
      intro p hp
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((u : ℤ) - (t : ℤ)) p).mp
      simpa only [Int.cast_sub, Int.cast_natCast, sub_eq_zero] using (he p hp).symm)
  exact (Nat.modEq_iff_dvd.mpr hd).eq_of_lt_of_lt ht hu

/-- Arbitrary finite-field slope labels at the squarefree `a₁` primes have
one integer CRT representative whose column lattice has exactly those local
line conditions, together with the vertical `a₂` conditions. -/
theorem pgl2_cusp_crt_lines_lattice (a₁ a₂ : ℕ)
    (h₁ : Squarefree a₁) (h₂ : Squarefree a₂) (slope : ℕ → ℕ) :
    ∃ t : ℤ, 0 ≤ t ∧ t < a₁ ∧ ∀ x y : ℤ,
      pgl2CuspColumnLattice a₁ a₂ t (x, y) ↔
        (∀ p ∈ a₁.primeFactors,
          (y : ZMod p) = (slope p : ZMod p) * (x : ZMod p)) ∧
        (∀ p ∈ a₂.primeFactors, (x : ZMod p) = 0) := by
  obtain ⟨t, ht0, hlt, ht⟩ := pgl2_cusp_squarefree_crt_slopes a₁ h₁ slope
  refine ⟨t, ht0, hlt, ?_⟩
  intro x y
  rw [pgl2_cusp_zmod_lines_iff_lattice a₁ a₂ t x y h₁ h₂]
  constructor
  · rintro ⟨hy, hx⟩
    exact ⟨fun p hp => by simpa only [ht p hp] using hy p hp, hx⟩
  · rintro ⟨hy, hx⟩
    exact ⟨fun p hp => by simpa only [ht p hp] using hy p hp, hx⟩

theorem pgl2_cusp_vertical (a₁ a₂ : ℕ) (t y : ℤ)
    (h : pgl2CuspColumnLattice a₁ a₂ t (0, y)) : (a₁ : ℤ) ∣ y := by
  simpa [pgl2CuspColumnLattice] using h.2

/-- Explicit column basis; its determinant is the product of the two norms. -/
def pgl2CuspBasis (a₁ a₂ : ℕ) (t : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(a₂ : ℤ), 0; t * (a₂ : ℤ), (a₁ : ℤ)]

def pgl2CuspBasisMap (a₁ a₂ : ℕ) (t : ℤ) :
    (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) :=
  Matrix.toLin' (pgl2CuspBasis a₁ a₂ t)

theorem pgl2_cusp_basis_det (a₁ a₂ : ℕ) (t : ℤ) :
    (pgl2CuspBasis a₁ a₂ t).det = (a₁ : ℤ) * a₂ := by
  simp [pgl2CuspBasis, Matrix.det_fin_two]
  ring

theorem pgl2_cusp_basis_injective {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (t : ℤ) : Function.Injective (pgl2CuspBasisMap a₁ a₂ t) := by
  intro x y h
  have h0 := congrFun h (0 : Fin 2)
  have h1 := congrFun h (1 : Fin 2)
  simp [pgl2CuspBasisMap, pgl2CuspBasis, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have ha₂' : (a₂ : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha₂)
  have ha₁' : (a₁ : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha₁)
  have hx : x 0 = y 0 := h0.resolve_right (Nat.ne_of_gt ha₂)
  have hy : x 1 = y 1 := by
    rw [hx] at h1
    exact mul_left_cancel₀ ha₁' (add_left_cancel h1)
  funext i
  fin_cases i
  · exact hx
  · exact hy

/-- The index of the explicit column-lattice model is `a₁ a₂`. The model
still needs identification with the actual local column cosets. -/
theorem pgl2_cusp_basis_index {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (t : ℤ) :
    Nat.card ((Fin 2 → ℤ) ⧸ LinearMap.range (pgl2CuspBasisMap a₁ a₂ t)) =
      a₁ * a₂ := by
  rw [← torus_index_natAbs (Pi.basisFun ℤ (Fin 2))
    (Pi.basisFun ℤ (Fin 2)) (pgl2CuspBasisMap a₁ a₂ t)
    (pgl2_cusp_basis_injective ha₁ ha₂ t)]
  simp [pgl2CuspBasisMap, pgl2CuspBasis, Matrix.det_fin_two,
    LinearMap.toMatrix_apply, Pi.basisFun_apply, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, ha₁, ha₂]
  simp [Int.natAbs_mul, Nat.mul_comm]

theorem pgl2_cusp_basis_range (a₁ a₂ : ℕ) (t x y : ℤ) :
    pgl2CuspColumnLattice a₁ a₂ t (x, y) ↔
      (fun i : Fin 2 => if i = 0 then x else y) ∈
        LinearMap.range (pgl2CuspBasisMap a₁ a₂ t) := by
  constructor
  · rintro ⟨⟨n, hn⟩, ⟨m, hm⟩⟩
    refine ⟨![n, m], ?_⟩
    funext i
    fin_cases i <;>
      simp [pgl2CuspBasisMap, pgl2CuspBasis, Matrix.toLin'_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two] at *
    · exact hn.symm
    · calc
        t * (a₂ : ℤ) * n + (a₁ : ℤ) * m = t * x + (y - t * x) := by
          linear_combination -t * hn - hm
        _ = y := by ring
  · rintro ⟨v, hv⟩
    have h0 := congrFun hv (0 : Fin 2)
    have h1 := congrFun hv (1 : Fin 2)
    simp [pgl2CuspBasisMap, pgl2CuspBasis, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    constructor
    · exact ⟨v 0, h0.symm⟩
    · refine ⟨v 1, ?_⟩
      rw [← h0, ← h1]
      ring

/-- Right multiplication by an invertible integral or residue matrix does
not change the column module. This is the algebraic invariant behind the
local right-coset-to-line map; the double-coset classification is separate. -/
theorem pgl2_cusp_column_range_right {R : Type*} [CommRing R]
    (g h : Matrix (Fin 2) (Fin 2) R) [Invertible h] :
    LinearMap.range (Matrix.toLin' (g * h)) =
      LinearMap.range (Matrix.toLin' g) := by
  have hh : Function.Surjective (Matrix.toLin' h) := by
    intro x
    refine ⟨Matrix.toLin' h⁻¹ x, ?_⟩
    calc
      _ = Matrix.toLin' (h * h⁻¹) x := (Matrix.toLin'_mul_apply h h⁻¹ x).symm
      _ = x := by rw [Matrix.mul_inv_of_invertible, Matrix.toLin'_one]; rfl
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨Matrix.toLin' h y, (Matrix.toLin'_mul_apply g h y).symm⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨y, rfl⟩ := hh z
    exact ⟨y, Matrix.toLin'_mul_apply g h y⟩

/-- Right-unit invariance of the column range persists after any ring
homomorphism, including residue reduction from a local ring. -/
theorem pgl2_cusp_reduced_column_range_right {R S : Type*}
    [CommRing R] [CommRing S] (f : R →+* S)
    (g k : Matrix (Fin 2) (Fin 2) R) (hk : IsUnit k) :
    LinearMap.range (Matrix.toLin' ((g * k).map f)) =
      LinearMap.range (Matrix.toLin' (g.map f)) := by
  letI : Invertible k := hk.nonempty_invertible.some
  have hmap : IsUnit (k.map f) := by
    apply isUnit_iff_exists.mpr
    refine ⟨(k⁻¹).map f, ?_, ?_⟩
    · rw [← Matrix.map_mul, Matrix.mul_inv_of_invertible]
      simp
    · rw [← Matrix.map_mul, Matrix.inv_mul_of_invertible]
      simp
  letI : Invertible (k.map f) := hmap.nonempty_invertible.some
  rw [Matrix.map_mul]
  exact pgl2_cusp_column_range_right (g.map f) (k.map f)

/-- The reduced column range of a `ℤ_p` matrix is invariant under right
`GL₂(ℤ_p)`. This is the well-definedness step for the actual local line map;
classification and Haar weights still require separate proofs. -/
theorem pgl2_cusp_padic_reduced_column_range_right (p : ℕ) [Fact p.Prime]
    (g k : Matrix (Fin 2) (Fin 2) ℤ_[p]) (hk : IsUnit k) :
    LinearMap.range (Matrix.toLin' ((g * k).map PadicInt.toZMod)) =
      LinearMap.range (Matrix.toLin' (g.map PadicInt.toZMod)) :=
  pgl2_cusp_reduced_column_range_right PadicInt.toZMod g k hk

/-- Multiplication of an integral matrix by a p-adic unit scalar preserves
its reduced column range. This is a scalar well-definedness input for a
future PGL₂ quotient map; it does not identify arbitrary field scalars or
construct that quotient. -/
theorem pgl2_cusp_padic_unit_scalar_reduced_range (p : ℕ) [Fact p.Prime]
    (u : ℤ_[p]) (hu : IsUnit u)
    (g : Matrix (Fin 2) (Fin 2) ℤ_[p]) :
    LinearMap.range (Matrix.toLin' ((u • g).map PadicInt.toZMod)) =
      LinearMap.range (Matrix.toLin' (g.map PadicInt.toZMod)) := by
  have hk : IsUnit (u • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p])) := by
    simpa [Matrix.scalar, Matrix.smul_one_eq_diagonal] using
      hu.map (Matrix.scalar (Fin 2))
  have hmul : g * (u • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p])) = u • g := by
    rw [Matrix.mul_smul, mul_one]
  rw [← hmul]
  exact pgl2_cusp_padic_reduced_column_range_right p g (u • 1) hk

/-- Residue reduction intertwines left matrix multiplication with the
linear image of the reduced column module. This supplies the exact map
needed to compare left compact translation with the finite line action. -/
theorem pgl2_cusp_reduced_column_range_left {R S : Type*}
    [CommRing R] [CommRing S] (f : R →+* S)
    (l g : Matrix (Fin 2) (Fin 2) R) :
    LinearMap.range (Matrix.toLin' ((l * g).map f)) =
      (LinearMap.range (Matrix.toLin' (g.map f))).map
        (Matrix.toLin' (l.map f)) := by
  rw [Matrix.map_mul, Matrix.toLin'_mul, LinearMap.range_comp]

/-- The preceding compatibility for the actual reduction `ℤ_p → 𝔽_p`.
It is a matrix-line statement, before the PGL₂ quotient or Haar law. -/
theorem pgl2_cusp_padic_reduced_column_range_left (p : ℕ) [Fact p.Prime]
    (l g : Matrix (Fin 2) (Fin 2) ℤ_[p]) :
    LinearMap.range (Matrix.toLin' ((l * g).map PadicInt.toZMod)) =
      (LinearMap.range (Matrix.toLin' (g.map PadicInt.toZMod))).map
        (Matrix.toLin' (l.map PadicInt.toZMod)) :=
  pgl2_cusp_reduced_column_range_left PadicInt.toZMod l g

/-- A determinant with exactly one displayed factor of `p` reduces to zero.
The nonzero rank-one part of the reduced matrix is a separate obligation. -/
theorem pgl2_cusp_padic_reduced_det_zero (p : ℕ) [Fact p.Prime]
    (g : Matrix (Fin 2) (Fin 2) ℤ_[p]) (u : ℤ_[p]ˣ)
    (hdet : g.det = (p : ℤ_[p]) * (u : ℤ_[p])) :
    (g.map PadicInt.toZMod).det = 0 := by
  have hmap : (g.map PadicInt.toZMod).det = PadicInt.toZMod g.det := by
    simp [Matrix.det_fin_two]
  rw [hmap, hdet, map_mul]
  simp

/-- The reduced matrix is not zero: otherwise every entry is divisible by
`p`, forcing a second `p` factor in the determinant and making `p` a unit. -/
theorem pgl2_cusp_padic_reduced_ne_zero (p : ℕ) [Fact p.Prime]
    (g : Matrix (Fin 2) (Fin 2) ℤ_[p]) (u : ℤ_[p]ˣ)
    (hdet : g.det = (p : ℤ_[p]) * (u : ℤ_[p])) :
    g.map PadicInt.toZMod ≠ 0 := by
  intro hz
  have hentry (i j : Fin 2) : (p : ℤ_[p]) ∣ g i j := by
    have hzero : PadicInt.toZMod (g i j) = 0 := by
      have hh := congrArg
        (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) => M i j) hz
      simpa using hh
    have hm : g i j ∈ RingHom.ker PadicInt.toZMod := hzero
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton] at hm
    exact hm
  obtain ⟨a, ha⟩ := hentry 0 0
  obtain ⟨b, hb⟩ := hentry 0 1
  obtain ⟨c, hc⟩ := hentry 1 0
  obtain ⟨d, hd⟩ := hentry 1 1
  have hprod : (p : ℤ_[p]) * (u : ℤ_[p]) =
      (p : ℤ_[p]) * ((p : ℤ_[p]) * (a * d - b * c)) := by
    rw [← hdet, Matrix.det_fin_two, ha, hb, hc, hd]
    ring
  have hp0 : (p : ℤ_[p]) ≠ 0 := PadicInt.irreducible_p.ne_zero
  have hdiv : (p : ℤ_[p]) ∣ (u : ℤ_[p]) := by
    refine ⟨a * d - b * c, ?_⟩
    exact mul_left_cancel₀ hp0 hprod
  exact PadicInt.irreducible_p.not_isUnit
    (isUnit_of_dvd_unit hdiv (Units.isUnit u))

/-- Two injective column maps with the same full column module differ by
an invertible right change of basis. -/
theorem pgl2_cusp_column_range_converse {R : Type*} [CommRing R]
    (g h : Matrix (Fin 2) (Fin 2) R)
    (hg : Function.Injective (Matrix.toLin' g))
    (hh : Function.Injective (Matrix.toLin' h))
    (hr : LinearMap.range (Matrix.toLin' g) =
      LinearMap.range (Matrix.toLin' h)) :
    ∃ k : Matrix (Fin 2) (Fin 2) R, IsUnit k ∧ g * k = h := by
  let G : (Fin 2 → R) ≃ₗ[R] LinearMap.range (Matrix.toLin' g) :=
    LinearEquiv.ofBijective (Matrix.toLin' g).rangeRestrict
      ⟨(LinearMap.injective_rangeRestrict_iff (Matrix.toLin' g)).mpr hg,
        (Matrix.toLin' g).surjective_rangeRestrict⟩
  let H : (Fin 2 → R) ≃ₗ[R] LinearMap.range (Matrix.toLin' h) :=
    LinearEquiv.ofBijective (Matrix.toLin' h).rangeRestrict
      ⟨(LinearMap.injective_rangeRestrict_iff (Matrix.toLin' h)).mpr hh,
        (Matrix.toLin' h).surjective_rangeRestrict⟩
  let E : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R) :=
    (H.trans (LinearEquiv.ofEq _ _ hr.symm)).trans G.symm
  let k := LinearMap.toMatrix' E.toLinearMap
  refine ⟨k, ?_, ?_⟩
  · apply isUnit_iff_exists.mpr
    refine ⟨LinearMap.toMatrix' E.symm.toLinearMap, ?_, ?_⟩
    · apply Matrix.toLin'.injective
      simp [Matrix.toLin'_mul, k]
    · apply Matrix.toLin'.injective
      simp [Matrix.toLin'_mul, k]
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    change Matrix.toLin' g (E x) = Matrix.toLin' h x
    have he : G (E x) = (LinearEquiv.ofEq _ _ hr).symm (H x) := by
      simp [E]
    exact congrArg Subtype.val he

/-- In the nonvertical determinant-`a₁` chart, changing the slope by a
multiple of `a₁` is an integral right change of basis. -/
theorem pgl2_cusp_chart_slope_right (a₁ : ℕ) (t u : ℤ)
    (h : (a₁ : ℤ) ∣ u - t) :
    ∃ k : Matrix (Fin 2) (Fin 2) ℤ, IsUnit k ∧
      pgl2CuspBasis a₁ 1 t * k = pgl2CuspBasis a₁ 1 u := by
  obtain ⟨q, hq⟩ := h
  have hu : u = t + (a₁ : ℤ) * q := by omega
  refine ⟨!![1, 0; q, 1], ?_, ?_⟩
  · apply isUnit_iff_exists.mpr
    refine ⟨!![1, 0; -q, 1], ?_, ?_⟩ <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_fin_two, Matrix.one_fin_two]
  · rw [pgl2CuspBasis, pgl2CuspBasis]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_fin_two, hu]

/-- The explicit nonvertical chart's full integral column lattice is
classified exactly by its slope modulo `a₁`. -/
theorem pgl2_cusp_chart_range_iff (a₁ : ℕ) (t u : ℤ) :
    LinearMap.range (pgl2CuspBasisMap a₁ 1 t) =
      LinearMap.range (pgl2CuspBasisMap a₁ 1 u) ↔
        (a₁ : ℤ) ∣ u - t := by
  constructor
  · intro hr
    have hmU : (fun i : Fin 2 => if i = 0 then (1 : ℤ) else u) ∈
        LinearMap.range (pgl2CuspBasisMap a₁ 1 u) :=
      (pgl2_cusp_basis_range a₁ 1 u 1 u).mp (by simp [pgl2CuspColumnLattice])
    have hmT : (fun i : Fin 2 => if i = 0 then (1 : ℤ) else u) ∈
        LinearMap.range (pgl2CuspBasisMap a₁ 1 t) := by
      rw [hr]
      exact hmU
    have hmem := (pgl2_cusp_basis_range a₁ 1 t 1 u).mpr hmT
    simpa [pgl2CuspColumnLattice] using hmem.2
  · intro hd
    obtain ⟨k, hk, hmul⟩ := pgl2_cusp_chart_slope_right a₁ t u hd
    letI : Invertible k := hk.nonempty_invertible.some
    change LinearMap.range (Matrix.toLin' (pgl2CuspBasis a₁ 1 t)) =
      LinearMap.range (Matrix.toLin' (pgl2CuspBasis a₁ 1 u))
    rw [← hmul]
    exact (pgl2_cusp_column_range_right (pgl2CuspBasis a₁ 1 t) k).symm

/-- Two explicit nonvertical chart representatives give the same right
`GL₂(ℤ)` coset exactly when their slopes agree modulo `a₁`. -/
theorem pgl2_cusp_chart_right_iff (a₁ : ℕ) (t u : ℤ) :
    (∃ k : Matrix (Fin 2) (Fin 2) ℤ, IsUnit k ∧
      pgl2CuspBasis a₁ 1 t * k = pgl2CuspBasis a₁ 1 u) ↔
        (a₁ : ℤ) ∣ u - t := by
  constructor
  · rintro ⟨k, hk, hmul⟩
    letI : Invertible k := hk.nonempty_invertible.some
    apply (pgl2_cusp_chart_range_iff a₁ t u).mp
    change LinearMap.range (Matrix.toLin' (pgl2CuspBasis a₁ 1 t)) =
      LinearMap.range (Matrix.toLin' (pgl2CuspBasis a₁ 1 u))
    rw [← hmul]
    exact (pgl2_cusp_column_range_right (pgl2CuspBasis a₁ 1 t) k).symm
  · exact pgl2_cusp_chart_slope_right a₁ t u

/-- Entrywise reduction of the integral nonvertical chart modulo its
determinant. At a prime modulus this has rank-one image. -/
def pgl2CuspReducedChart (p : ℕ) (t : ℤ) :
    Matrix (Fin 2) (Fin 2) (ZMod p) :=
  fun i j => (pgl2CuspBasis p 1 t i j : ZMod p)

theorem pgl2_cusp_reduced_chart_matrix (p : ℕ) (t : ℤ) :
    pgl2CuspReducedChart p t = !![1, 0; (t : ZMod p), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pgl2CuspReducedChart, pgl2CuspBasis]

/-- The reduced chart's column module is exactly the affine line `[1:t]`. -/
theorem pgl2_cusp_reduced_chart_mem (p : ℕ) (t : ℤ)
    (v : Fin 2 → ZMod p) :
    v ∈ LinearMap.range (Matrix.toLin' (pgl2CuspReducedChart p t)) ↔
      v 1 = (t : ZMod p) * v 0 := by
  rw [pgl2_cusp_reduced_chart_matrix]
  constructor
  · rintro ⟨w, rfl⟩
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro hv
    refine ⟨![v 0, 0], ?_⟩
    funext i
    fin_cases i <;>
      simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, hv]

/-- The reduced column lines distinguish the chart slopes modulo `p`. -/
theorem pgl2_cusp_reduced_chart_range_iff (p : ℕ) (t u : ℤ) :
    LinearMap.range (Matrix.toLin' (pgl2CuspReducedChart p t)) =
      LinearMap.range (Matrix.toLin' (pgl2CuspReducedChart p u)) ↔
        (t : ZMod p) = (u : ZMod p) := by
  constructor
  · intro hr
    have ht : (![1, (t : ZMod p)] : Fin 2 → ZMod p) ∈
        LinearMap.range (Matrix.toLin' (pgl2CuspReducedChart p t)) :=
      (pgl2_cusp_reduced_chart_mem p t _).mpr (by simp)
    have hu : (![1, (t : ZMod p)] : Fin 2 → ZMod p) ∈
        LinearMap.range (Matrix.toLin' (pgl2CuspReducedChart p u)) := by
      rw [← hr]
      exact ht
    have h := (pgl2_cusp_reduced_chart_mem p u _).mp hu
    simpa using h
  · intro h
    apply Submodule.ext
    intro v
    simp only [pgl2_cusp_reduced_chart_mem, h]

/-- Within this explicit chart, equality of reduced column lines is
equivalent to right `GL₂(ℤ)` equivalence of the integral lifts. -/
theorem pgl2_cusp_reduced_line_right_iff (p : ℕ) (t u : ℤ) :
    (LinearMap.range (Matrix.toLin' (pgl2CuspReducedChart p t)) =
      LinearMap.range (Matrix.toLin' (pgl2CuspReducedChart p u))) ↔
      ∃ k : Matrix (Fin 2) (Fin 2) ℤ, IsUnit k ∧
        pgl2CuspBasis p 1 t * k = pgl2CuspBasis p 1 u := by
  rw [pgl2_cusp_reduced_chart_range_iff, pgl2_cusp_chart_right_iff]
  constructor
  · intro h
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (u - t) p).mp
    simpa [sub_eq_zero] using h.symm
  · intro h
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (u - t) p).mpr h
    have hz' : (u : ZMod p) - (t : ZMod p) = 0 := by
      simpa only [Int.cast_sub] using hz
    exact (sub_eq_zero.mp hz').symm

/-- The second explicit determinant-`p` chart gives the vertical line
after reduction. -/
def pgl2CuspVerticalChart (p : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(p : ℤ), 0; 0, 1]

theorem pgl2_cusp_vertical_chart_basis (p : ℕ) :
    pgl2CuspVerticalChart p = pgl2CuspBasis 1 p 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pgl2CuspVerticalChart, pgl2CuspBasis]

/-- The vertical integral chart has precisely the column condition `p∣x`. -/
theorem pgl2_cusp_vertical_chart_lattice (p : ℕ) (x y : ℤ) :
    (fun i : Fin 2 => if i = 0 then x else y) ∈
      LinearMap.range (Matrix.toLin' (pgl2CuspVerticalChart p)) ↔
        (p : ℤ) ∣ x := by
  rw [pgl2_cusp_vertical_chart_basis]
  change (fun i : Fin 2 => if i = 0 then x else y) ∈
    LinearMap.range (pgl2CuspBasisMap 1 p 0) ↔ (p : ℤ) ∣ x
  rw [← pgl2_cusp_basis_range]
  simp [pgl2CuspColumnLattice]

def pgl2CuspReducedVerticalChart (p : ℕ) :
    Matrix (Fin 2) (Fin 2) (ZMod p) :=
  fun i j => (pgl2CuspVerticalChart p i j : ZMod p)

theorem pgl2_cusp_reduced_vertical_matrix (p : ℕ) :
    pgl2CuspReducedVerticalChart p = !![0, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pgl2CuspReducedVerticalChart, pgl2CuspVerticalChart]

theorem pgl2_cusp_reduced_vertical_mem (p : ℕ) (v : Fin 2 → ZMod p) :
    v ∈ LinearMap.range (Matrix.toLin' (pgl2CuspReducedVerticalChart p)) ↔
      v 0 = 0 := by
  rw [pgl2_cusp_reduced_vertical_matrix]
  constructor
  · rintro ⟨w, rfl⟩
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro hv
    refine ⟨![0, v 1], ?_⟩
    funext i
    fin_cases i <;>
      simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, hv]

/-- At a prime residue modulus, no nonvertical chart line is vertical. -/
theorem pgl2_cusp_reduced_chart_ne_vertical (p : ℕ) [Fact p.Prime] (t : ℤ) :
    LinearMap.range (Matrix.toLin' (pgl2CuspReducedChart p t)) ≠
      LinearMap.range (Matrix.toLin' (pgl2CuspReducedVerticalChart p)) := by
  intro h
  have ht : (![1, (t : ZMod p)] : Fin 2 → ZMod p) ∈
      LinearMap.range (Matrix.toLin' (pgl2CuspReducedChart p t)) :=
    (pgl2_cusp_reduced_chart_mem p t _).mpr (by simp)
  have hv : (![1, (t : ZMod p)] : Fin 2 → ZMod p) ∈
      LinearMap.range (Matrix.toLin' (pgl2CuspReducedVerticalChart p)) := by
    rw [← h]
    exact ht
  have hz := (pgl2_cusp_reduced_vertical_mem p _).mp hv
  simp at hz

/-- The vertical integral chart cannot be obtained from a nonvertical one
by a right integral unit matrix at a prime determinant. -/
theorem pgl2_cusp_chart_ne_vertical_right (p : ℕ) [Fact p.Prime] (t : ℤ) :
    ¬ ∃ k : Matrix (Fin 2) (Fin 2) ℤ, IsUnit k ∧
      pgl2CuspBasis p 1 t * k = pgl2CuspVerticalChart p := by
  rintro ⟨k, hk, hmul⟩
  letI : Invertible k := hk.nonempty_invertible.some
  have hr := pgl2_cusp_column_range_right (pgl2CuspBasis p 1 t) k
  rw [hmul] at hr
  have hchart : (fun i : Fin 2 => if i = 0 then (1 : ℤ) else t) ∈
      LinearMap.range (pgl2CuspBasisMap p 1 t) :=
    (pgl2_cusp_basis_range p 1 t 1 t).mp (by simp [pgl2CuspColumnLattice])
  have hvertical : (fun i : Fin 2 => if i = 0 then (1 : ℤ) else t) ∈
      LinearMap.range (Matrix.toLin' (pgl2CuspVerticalChart p)) := by
    rw [hr]
    exact hchart
  have hdiv : (p : ℤ) ∣ 1 := (pgl2_cusp_vertical_chart_lattice p 1 t).mp hvertical
  have hdivNat : p ∣ 1 := by exact_mod_cast hdiv
  exact (Fact.out : p.Prime).ne_one (Nat.dvd_one.mp hdivNat)

/-- The finite family of reduced nonvertical chart lines, indexed by their
unique residue slope. This is only the displayed chart family. -/
noncomputable def pgl2CuspAffineChartLines (p : ℕ) [Fact p.Prime] :
    Finset (Submodule (ZMod p) (Fin 2 → ZMod p)) := by
  classical
  exact (Finset.univ : Finset (ZMod p)).image fun s =>
    LinearMap.range (Matrix.toLin' (pgl2CuspReducedChart p (s.val : ℤ)))

theorem pgl2_cusp_affine_chart_line_count (p : ℕ) [Fact p.Prime] :
    (pgl2CuspAffineChartLines p).card = p := by
  classical
  unfold pgl2CuspAffineChartLines
  rw [Finset.card_image_of_injective]
  · exact ZMod.card p
  · intro s t h
    have hmod := (pgl2_cusp_reduced_chart_range_iff p (s.val : ℤ)
      (t.val : ℤ)).mp h
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hmod

theorem pgl2_cusp_vertical_not_affine_chart_lines (p : ℕ) [Fact p.Prime] :
    LinearMap.range (Matrix.toLin' (pgl2CuspReducedVerticalChart p)) ∉
      pgl2CuspAffineChartLines p := by
  classical
  intro hv
  obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hv
  exact pgl2_cusp_reduced_chart_ne_vertical p (s.val : ℤ) hs

/-- The explicit affine and vertical reduced charts give `p+1` distinct
column lines. Exhaustion of the actual local double coset is separate. -/
noncomputable def pgl2CuspAllChartLines (p : ℕ) [Fact p.Prime] :
    Finset (Submodule (ZMod p) (Fin 2 → ZMod p)) := by
  classical
  exact insert (LinearMap.range
    (Matrix.toLin' (pgl2CuspReducedVerticalChart p)))
    (pgl2CuspAffineChartLines p)

theorem pgl2_cusp_all_chart_line_count (p : ℕ) [Fact p.Prime] :
    (pgl2CuspAllChartLines p).card = p + 1 := by
  classical
  unfold pgl2CuspAllChartLines
  rw [Finset.card_insert_of_not_mem
    (pgl2_cusp_vertical_not_affine_chart_lines p),
    pgl2_cusp_affine_chart_line_count]

theorem pgl2_cusp_reduced_chart_range_span (p : ℕ) (t : ℤ) :
    LinearMap.range (Matrix.toLin' (pgl2CuspReducedChart p t)) =
      (ZMod p) ∙ (![1, (t : ZMod p)] : Fin 2 → ZMod p) := by
  apply Submodule.ext
  intro v
  rw [pgl2_cusp_reduced_chart_mem, Submodule.mem_span_singleton]
  constructor
  · intro hv
    refine ⟨v 0, ?_⟩
    funext i
    fin_cases i <;> simp [Pi.smul_apply, hv, mul_comm]
  · rintro ⟨a, ha⟩
    rw [← ha]
    simp [Pi.smul_apply, mul_comm]

theorem pgl2_cusp_reduced_vertical_range_span (p : ℕ) :
    LinearMap.range (Matrix.toLin' (pgl2CuspReducedVerticalChart p)) =
      (ZMod p) ∙ (![0, 1] : Fin 2 → ZMod p) := by
  apply Submodule.ext
  intro v
  rw [pgl2_cusp_reduced_vertical_mem, Submodule.mem_span_singleton]
  constructor
  · intro hv
    refine ⟨v 1, ?_⟩
    funext i
    fin_cases i <;> simp [Pi.smul_apply, hv]
  · rintro ⟨a, ha⟩
    rw [← ha]
    simp [Pi.smul_apply]

/-- Every nonzero residue vector spans one of the displayed chart lines.
This is a projective-line exhaustion over the residue field, not a local
double-coset exhaustion. -/
theorem pgl2_cusp_nonzero_span_in_chart_lines (p : ℕ) [Fact p.Prime]
    (v : Fin 2 → ZMod p) (hv : v ≠ 0) :
    ((ZMod p) ∙ v) ∈ pgl2CuspAllChartLines p := by
  classical
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro hz
      apply hv
      funext i
      fin_cases i <;> simp [h0, hz]
    have he : v = v 1 • (![0, 1] : Fin 2 → ZMod p) := by
      funext i
      fin_cases i <;> simp [Pi.smul_apply, h0]
    rw [he, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr h1),
      ← pgl2_cusp_reduced_vertical_range_span p]
    exact Finset.mem_insert_self _ _
  · let s : ZMod p := v 1 / v 0
    have he : v = v 0 • (![1, s] : Fin 2 → ZMod p) := by
      funext i
      fin_cases i
      · simp [Pi.smul_apply]
      · simp only [Pi.smul_apply, Matrix.cons_val_one, smul_eq_mul]
        dsimp [s]
        exact (mul_div_cancel₀ (v 1) h0).symm
    have hs : LinearMap.range (Matrix.toLin'
        (pgl2CuspReducedChart p (s.val : ℤ))) =
        (ZMod p) ∙ (![1, s] : Fin 2 → ZMod p) := by
      simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
        pgl2_cusp_reduced_chart_range_span p (s.val : ℤ)
    rw [he, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr h0), ← hs]
    apply Finset.mem_insert_of_mem
    unfold pgl2CuspAffineChartLines
    exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩

/-- Entrywise reduction of an arbitrary integral two-by-two matrix. -/
def pgl2CuspReduceMatrix (p : ℕ)
    (g : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  fun i j => (g i j : ZMod p)

theorem pgl2_cusp_reduce_det (p : ℕ)
    (g : Matrix (Fin 2) (Fin 2) ℤ) :
    (pgl2CuspReduceMatrix p g).det = (g.det : ZMod p) := by
  simp [pgl2CuspReduceMatrix, Matrix.det_fin_two, Int.cast_sub, Int.cast_mul]

/-- An integral matrix of determinant `p` has singular but nonzero reduction
at the prime `p`. Identifying its image line is a separate step. -/
theorem pgl2_cusp_reduce_det_prime (p : ℕ) [Fact p.Prime]
    (g : Matrix (Fin 2) (Fin 2) ℤ) (hdet : g.det = (p : ℤ)) :
    (pgl2CuspReduceMatrix p g).det = 0 ∧
      pgl2CuspReduceMatrix p g ≠ 0 := by
  constructor
  · rw [pgl2_cusp_reduce_det, hdet]
    simp
  · intro hz
    have hentry : ∀ i j : Fin 2, (p : ℤ) ∣ g i j := by
      intro i j
      have hh := congrFun (congrFun hz i) j
      have hc : (g i j : ZMod p) = 0 := by
        simpa [pgl2CuspReduceMatrix] using hh
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (g i j) p).mp hc
    obtain ⟨a, ha⟩ := hentry 0 0
    obtain ⟨b, hb⟩ := hentry 0 1
    obtain ⟨c, hc⟩ := hentry 1 0
    obtain ⟨d, hd⟩ := hentry 1 1
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hprod : (p : ℤ) = (p : ℤ) * ((p : ℤ) * (a * d - b * c)) := by
      calc
        (p : ℤ) = g.det := hdet.symm
        _ = (p : ℤ) * ((p : ℤ) * (a * d - b * c)) := by
          rw [Matrix.det_fin_two, ha, hb, hc, hd]
          ring
    have hone : (1 : ℤ) = (p : ℤ) * (a * d - b * c) := by
      apply mul_left_cancel₀ hp0
      simpa only [mul_one] using hprod
    have hdiv : (p : ℤ) ∣ 1 := ⟨_, hone⟩
    have hdivNat : p ∣ 1 := by exact_mod_cast hdiv
    exact (Fact.out : p.Prime).ne_one (Nat.dvd_one.mp hdivNat)

/-- A nonzero singular two-by-two matrix over the prime residue field has
one-dimensional column image. -/
theorem pgl2_cusp_singular_range_finrank (p : ℕ) [Fact p.Prime]
    (g : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hdet : g.det = 0) (hg : g ≠ 0) :
    Module.finrank (ZMod p) (LinearMap.range (Matrix.toLin' g)) = 1 := by
  let f := Matrix.toLin' g
  have hfdet : LinearMap.det f = 0 := by
    exact (LinearMap.det_toLin' g).trans hdet
  have hrlt : LinearMap.range f < ⊤ :=
    LinearMap.range_lt_top_of_det_eq_zero hfdet
  have hlt : Module.finrank (ZMod p) (LinearMap.range f) < 2 := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_lt hrlt.ne
  have hrne : LinearMap.range f ≠ ⊥ := by
    intro hzero
    have hfzero : f = 0 := LinearMap.range_eq_bot.mp hzero
    apply hg
    apply Matrix.toLin'.injective
    simpa [f] using hfzero
  have hpos : 0 < Module.finrank (ZMod p) (LinearMap.range f) := by
    by_contra hn
    have hzero : Module.finrank (ZMod p) (LinearMap.range f) = 0 := by omega
    exact hrne (Submodule.finrank_eq_zero.mp hzero)
  change Module.finrank (ZMod p) (LinearMap.range f) = 1
  omega

/-- An actual `ℤ_p` matrix with explicitly factored determinant `p·u` has
a one-dimensional reduced column image. This supplies a line-valued
invariant before proving the converse or the local double-coset law. -/
theorem pgl2_cusp_padic_reduced_range_finrank (p : ℕ) [Fact p.Prime]
    (g : Matrix (Fin 2) (Fin 2) ℤ_[p]) (u : ℤ_[p]ˣ)
    (hdet : g.det = (p : ℤ_[p]) * (u : ℤ_[p])) :
    Module.finrank (ZMod p)
      (LinearMap.range (Matrix.toLin' (g.map PadicInt.toZMod))) = 1 := by
  exact pgl2_cusp_singular_range_finrank p _
    (pgl2_cusp_padic_reduced_det_zero p g u hdet)
    (pgl2_cusp_padic_reduced_ne_zero p g u hdet)

/-- Determinant exactly `p` gives a one-dimensional reduced column image
for an arbitrary integral matrix, before identifying its particular line. -/
theorem pgl2_cusp_reduce_prime_range_finrank (p : ℕ) [Fact p.Prime]
    (g : Matrix (Fin 2) (Fin 2) ℤ) (hdet : g.det = (p : ℤ)) :
    Module.finrank (ZMod p)
      (LinearMap.range (Matrix.toLin' (pgl2CuspReduceMatrix p g))) = 1 := by
  obtain ⟨hd, hn⟩ := pgl2_cusp_reduce_det_prime p g hdet
  exact pgl2_cusp_singular_range_finrank p _ hd hn

/-- Every integral two-by-two matrix of determinant exactly `p` reduces to
one of the explicit projective residue lines. This does not identify the
full integral lattice or the local PGL₂ right coset. -/
theorem pgl2_cusp_reduce_prime_range_in_chart_lines (p : ℕ) [Fact p.Prime]
    (g : Matrix (Fin 2) (Fin 2) ℤ) (hdet : g.det = (p : ℤ)) :
    LinearMap.range (Matrix.toLin' (pgl2CuspReduceMatrix p g)) ∈
      pgl2CuspAllChartLines p := by
  let L := LinearMap.range (Matrix.toLin' (pgl2CuspReduceMatrix p g))
  have hrank : Module.finrank (ZMod p) L = 1 :=
    pgl2_cusp_reduce_prime_range_finrank p g hdet
  have hne : L ≠ ⊥ := by
    intro he
    rw [he] at hrank
    simp at hrank
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hle : ((ZMod p) ∙ v) ≤ L :=
    (Submodule.span_singleton_le_iff_mem v L).mpr hv
  have heq : ((ZMod p) ∙ v) = L :=
    Submodule.eq_of_le_of_finrank_eq hle
      ((finrank_span_singleton hv0).trans hrank.symm)
  change L ∈ pgl2CuspAllChartLines p
  rw [← heq]
  exact pgl2_cusp_nonzero_span_in_chart_lines p v hv0

/-- Every exact determinant-`p` matrix over `ℤ_p` reduces to one of the
displayed projective residue lines. Lifting to an actual right chart is
proved separately below. -/
theorem pgl2_cusp_padic_reduced_range_in_chart_lines
    (p : ℕ) [Fact p.Prime]
    (g : Matrix (Fin 2) (Fin 2) ℤ_[p]) (hdet : g.det = (p : ℤ_[p])) :
    LinearMap.range (Matrix.toLin' (g.map PadicInt.toZMod)) ∈
      pgl2CuspAllChartLines p := by
  let L := LinearMap.range (Matrix.toLin' (g.map PadicInt.toZMod))
  have hdetu : g.det = (p : ℤ_[p]) * ((1 : ℤ_[p]ˣ) : ℤ_[p]) := by
    simpa using hdet
  have hrank : Module.finrank (ZMod p) L = 1 :=
    pgl2_cusp_padic_reduced_range_finrank p g 1 hdetu
  have hne : L ≠ ⊥ := by
    intro he
    rw [he] at hrank
    simp at hrank
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hle : ((ZMod p) ∙ v) ≤ L :=
    (Submodule.span_singleton_le_iff_mem v L).mpr hv
  have heq : ((ZMod p) ∙ v) = L :=
    Submodule.eq_of_le_of_finrank_eq hle
      ((finrank_span_singleton hv0).trans hrank.symm)
  change L ∈ pgl2CuspAllChartLines p
  rw [← heq]
  exact pgl2_cusp_nonzero_span_in_chart_lines p v hv0

def pgl2CuspReduceVector (p : ℕ) (v : Fin 2 → ℤ) : Fin 2 → ZMod p :=
  fun i => (v i : ZMod p)

theorem pgl2_cusp_reduce_mulVec (p : ℕ)
    (g : Matrix (Fin 2) (Fin 2) ℤ) (v : Fin 2 → ℤ) :
    pgl2CuspReduceVector p (Matrix.mulVec g v) =
      Matrix.mulVec (pgl2CuspReduceMatrix p g) (pgl2CuspReduceVector p v) := by
  funext i
  fin_cases i <;>
    simp [pgl2CuspReduceVector, pgl2CuspReduceMatrix,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- For an integral determinant-`p` matrix, the full column lattice is the
inverse image of its reduced column line. -/
theorem pgl2_cusp_range_iff_reduced_range (p : ℕ)
    (g : Matrix (Fin 2) (Fin 2) ℤ) (hdet : g.det = (p : ℤ))
    (v : Fin 2 → ℤ) :
    v ∈ LinearMap.range (Matrix.toLin' g) ↔
      pgl2CuspReduceVector p v ∈
        LinearMap.range (Matrix.toLin' (pgl2CuspReduceMatrix p g)) := by
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨pgl2CuspReduceVector p w, ?_⟩
    exact (pgl2_cusp_reduce_mulVec p g w).symm
  · rintro ⟨wbar, hwbar⟩
    classical
    choose w hw using fun i : Fin 2 => ZMod.intCast_surjective (wbar i)
    have hred : pgl2CuspReduceVector p w = wbar := by
      funext i
      exact hw i
    have hdiff : ∀ i : Fin 2, (p : ℤ) ∣ v i - (Matrix.mulVec g w) i := by
      intro i
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      have hi := congrFun hwbar i
      rw [← hred] at hi
      have hm := congrFun (pgl2_cusp_reduce_mulVec p g w) i
      have hi' := hm.trans hi
      simpa [pgl2CuspReduceVector, sub_eq_zero] using hi'.symm
    let z : Fin 2 → ℤ := fun i => Classical.choose (hdiff i)
    have hz : v = Matrix.mulVec g w + (p : ℤ) • z := by
      funext i
      have hi := Classical.choose_spec (hdiff i)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      dsimp [z]
      omega
    refine ⟨w + Matrix.cramer g z, ?_⟩
    change Matrix.mulVec g (w + Matrix.cramer g z) = v
    rw [Matrix.mulVec_add, Matrix.mulVec_cramer, hdet]
    exact hz.symm

/-- Exact determinant `+p` makes the integral column map injective. -/
theorem pgl2_cusp_det_prime_injective (p : ℕ) [Fact p.Prime]
    (g : Matrix (Fin 2) (Fin 2) ℤ) (hdet : g.det = (p : ℤ)) :
    Function.Injective (Matrix.toLin' g) := by
  intro x y h
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hh := congrArg (Matrix.mulVec g.adjugate) h
  change Matrix.mulVec g.adjugate (Matrix.mulVec g x) =
    Matrix.mulVec g.adjugate (Matrix.mulVec g y) at hh
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hdet,
    Matrix.smul_mulVec_assoc, Matrix.one_mulVec] at hh
  funext i
  have hi := congrFun hh i
  exact mul_left_cancel₀ hp0 (by simpa [Pi.smul_apply] using hi)

/-- Equality of full integral column ranges implies equality of their
reduced column ranges, using surjectivity of integer reduction. -/
theorem pgl2_cusp_reduced_range_of_range_eq (p : ℕ)
    (g h : Matrix (Fin 2) (Fin 2) ℤ)
    (hr : LinearMap.range (Matrix.toLin' g) =
      LinearMap.range (Matrix.toLin' h)) :
    LinearMap.range (Matrix.toLin' (pgl2CuspReduceMatrix p g)) =
      LinearMap.range (Matrix.toLin' (pgl2CuspReduceMatrix p h)) := by
  have transfer (a b : Matrix (Fin 2) (Fin 2) ℤ)
      (hab : LinearMap.range (Matrix.toLin' a) =
        LinearMap.range (Matrix.toLin' b)) :
      LinearMap.range (Matrix.toLin' (pgl2CuspReduceMatrix p a)) ≤
        LinearMap.range (Matrix.toLin' (pgl2CuspReduceMatrix p b)) := by
    intro z hz
    obtain ⟨wbar, hwbar⟩ := hz
    classical
    choose w hw using fun i : Fin 2 => ZMod.intCast_surjective (wbar i)
    have hred : pgl2CuspReduceVector p w = wbar := by
      funext i
      exact hw i
    have hz' : z = pgl2CuspReduceVector p (Matrix.mulVec a w) := by
      calc
        z = Matrix.toLin' (pgl2CuspReduceMatrix p a) wbar := hwbar.symm
        _ = Matrix.mulVec (pgl2CuspReduceMatrix p a)
            (pgl2CuspReduceVector p w) := by rw [hred]; rfl
        _ = pgl2CuspReduceVector p (Matrix.mulVec a w) :=
          (pgl2_cusp_reduce_mulVec p a w).symm
    have hamem : Matrix.mulVec a w ∈ LinearMap.range (Matrix.toLin' b) := by
      rw [← hab]
      exact ⟨w, rfl⟩
    obtain ⟨u, hu⟩ := hamem
    refine ⟨pgl2CuspReduceVector p u, ?_⟩
    change Matrix.mulVec (pgl2CuspReduceMatrix p b)
      (pgl2CuspReduceVector p u) = z
    rw [← pgl2_cusp_reduce_mulVec]
    have hu' : Matrix.mulVec b u = Matrix.mulVec a w := hu
    rw [hu']
    exact hz'.symm
  exact le_antisymm (transfer g h hr) (transfer h g hr.symm)

/-- For exact determinant-`p` integral matrices, equal reduced lines are
equivalent to an integral invertible right change of basis. -/
theorem pgl2_cusp_det_prime_right_iff_reduced_range (p : ℕ) [Fact p.Prime]
    (g h : Matrix (Fin 2) (Fin 2) ℤ)
    (hg : g.det = (p : ℤ)) (hh : h.det = (p : ℤ)) :
    (∃ k : Matrix (Fin 2) (Fin 2) ℤ, IsUnit k ∧ g * k = h) ↔
      LinearMap.range (Matrix.toLin' (pgl2CuspReduceMatrix p g)) =
        LinearMap.range (Matrix.toLin' (pgl2CuspReduceMatrix p h)) := by
  constructor
  · rintro ⟨k, hk, hmul⟩
    letI : Invertible k := hk.nonempty_invertible.some
    have hr := pgl2_cusp_column_range_right g k
    rw [hmul] at hr
    exact pgl2_cusp_reduced_range_of_range_eq p g h hr.symm
  · intro hred
    have hr : LinearMap.range (Matrix.toLin' g) =
        LinearMap.range (Matrix.toLin' h) := by
      apply Submodule.ext
      intro v
      rw [pgl2_cusp_range_iff_reduced_range p g hg v,
        pgl2_cusp_range_iff_reduced_range p h hh v, hred]
    exact pgl2_cusp_column_range_converse g h
      (pgl2_cusp_det_prime_injective p g hg)
      (pgl2_cusp_det_prime_injective p h hh) hr

/-- Integral lower shear and Weyl swap used for left transitivity among the
displayed determinant-`p` charts. -/
def pgl2CuspShear (q : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 0; q, 1]

def pgl2CuspSwap : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, 1; 1, 0]

theorem pgl2_cusp_shear_unit (q : ℤ) : IsUnit (pgl2CuspShear q) := by
  apply isUnit_iff_exists.mpr
  refine ⟨pgl2CuspShear (-q), ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [pgl2CuspShear, Matrix.mul_fin_two, Matrix.one_fin_two]

theorem pgl2_cusp_swap_unit : IsUnit pgl2CuspSwap := by
  apply isUnit_iff_exists.mpr
  refine ⟨pgl2CuspSwap, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [pgl2CuspSwap, Matrix.mul_fin_two, Matrix.one_fin_two]

/-- A left integral shear carries any nonvertical chart representative to
any other such representative, with no right correction. -/
theorem pgl2_cusp_chart_left_shear (p : ℕ) (t u : ℤ) :
    pgl2CuspShear (u - t) * pgl2CuspBasis p 1 t =
      pgl2CuspBasis p 1 u := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pgl2CuspShear, pgl2CuspBasis, Matrix.mul_fin_two]

/-- The Weyl swap carries the vertical chart to the zero-slope affine chart,
up to an invertible right swap. -/
theorem pgl2_cusp_vertical_left_swap (p : ℕ) :
    pgl2CuspSwap * pgl2CuspVerticalChart p * pgl2CuspSwap =
      pgl2CuspBasis p 1 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pgl2CuspSwap, pgl2CuspVerticalChart,
      pgl2CuspBasis, Matrix.mul_fin_two]

/-- Left and right integral units carry the vertical chart to every
nonvertical chart. This is transitivity of the displayed integral chart
classes, before identifying the full local double coset. -/
theorem pgl2_cusp_vertical_to_chart (p : ℕ) (t : ℤ) :
    ∃ l r : Matrix (Fin 2) (Fin 2) ℤ,
      IsUnit l ∧ IsUnit r ∧
        l * pgl2CuspVerticalChart p * r = pgl2CuspBasis p 1 t := by
  refine ⟨pgl2CuspShear t * pgl2CuspSwap, pgl2CuspSwap,
    (pgl2_cusp_shear_unit t).mul pgl2_cusp_swap_unit,
    pgl2_cusp_swap_unit, ?_⟩
  calc
    (pgl2CuspShear t * pgl2CuspSwap) * pgl2CuspVerticalChart p *
        pgl2CuspSwap =
      pgl2CuspShear t *
        (pgl2CuspSwap * pgl2CuspVerticalChart p * pgl2CuspSwap) := by
          simp only [mul_assoc]
    _ = pgl2CuspShear t * pgl2CuspBasis p 1 0 := by
      rw [pgl2_cusp_vertical_left_swap]
    _ = pgl2CuspBasis p 1 t := by
      simpa using pgl2_cusp_chart_left_shear p 0 t

theorem pgl2_cusp_vertical_chart_det (p : ℕ) :
    (pgl2CuspVerticalChart p).det = (p : ℤ) := by
  simp [pgl2CuspVerticalChart, Matrix.det_fin_two]

theorem pgl2_cusp_affine_chart_det (p : ℕ) (t : ℤ) :
    (pgl2CuspBasis p 1 t).det = (p : ℤ) := by
  simpa using pgl2_cusp_basis_det p 1 t

/-- Every exact determinant-`p` integral matrix has one of the displayed
vertical or affine chart representatives after a right integral unit. -/
theorem pgl2_cusp_det_prime_right_chart (p : ℕ) [Fact p.Prime]
    (g : Matrix (Fin 2) (Fin 2) ℤ) (hdet : g.det = (p : ℤ)) :
    ∃ k : Matrix (Fin 2) (Fin 2) ℤ,
      IsUnit k ∧
        (g * k = pgl2CuspVerticalChart p ∨
          ∃ t : ℤ, g * k = pgl2CuspBasis p 1 t) := by
  classical
  have hline := pgl2_cusp_reduce_prime_range_in_chart_lines p g hdet
  unfold pgl2CuspAllChartLines at hline
  rcases Finset.mem_insert.mp hline with hv | ha
  · have hright := (pgl2_cusp_det_prime_right_iff_reduced_range p g
      (pgl2CuspVerticalChart p) hdet
      (pgl2_cusp_vertical_chart_det p)).mpr hv
    obtain ⟨k, hk, heq⟩ := hright
    exact ⟨k, hk, Or.inl heq⟩
  · obtain ⟨s, _, hs⟩ := Finset.mem_image.mp ha
    have hright := (pgl2_cusp_det_prime_right_iff_reduced_range p g
      (pgl2CuspBasis p 1 (s.val : ℤ)) hdet
      (pgl2_cusp_affine_chart_det p (s.val : ℤ))).mpr hs.symm
    obtain ⟨k, hk, heq⟩ := hright
    exact ⟨k, hk, Or.inr ⟨(s.val : ℤ), heq⟩⟩

/-- Every exact determinant-`+p` integral matrix lies in the double orbit of
`diag(p,1)` under left and right `GL₂(ℤ)`. -/
theorem pgl2_cusp_det_prime_integral_double_orbit (p : ℕ) [Fact p.Prime]
    (g : Matrix (Fin 2) (Fin 2) ℤ) (hdet : g.det = (p : ℤ)) :
    ∃ l r : Matrix (Fin 2) (Fin 2) ℤ,
      IsUnit l ∧ IsUnit r ∧
        l * pgl2CuspVerticalChart p * r = g := by
  obtain ⟨k, hk, hchart⟩ := pgl2_cusp_det_prime_right_chart p g hdet
  letI : Invertible k := hk.nonempty_invertible.some
  have hki : IsUnit k⁻¹ := by
    apply isUnit_iff_exists.mpr
    exact ⟨k, Matrix.inv_mul_of_invertible k, Matrix.mul_inv_of_invertible k⟩
  rcases hchart with hv | ⟨t, ht⟩
  · refine ⟨1, k⁻¹, by simp, hki, ?_⟩
    calc
      1 * pgl2CuspVerticalChart p * k⁻¹ =
        (g * k) * k⁻¹ := by rw [hv]; simp
      _ = g := by rw [mul_assoc, Matrix.mul_inv_of_invertible, mul_one]

  · obtain ⟨l, r, hl, hr, hvr⟩ := pgl2_cusp_vertical_to_chart p t
    refine ⟨l, r * k⁻¹, hl, hr.mul hki, ?_⟩
    calc
      l * pgl2CuspVerticalChart p * (r * k⁻¹) =
        (l * pgl2CuspVerticalChart p * r) * k⁻¹ := by
          simp only [mul_assoc]
      _ = (g * k) * k⁻¹ := by rw [hvr, ht]
      _ = g := by rw [mul_assoc, Matrix.mul_inv_of_invertible, mul_one]

/-- A determinant-sign correction used to pass from exact `−p` to exact `+p`. -/
def pgl2CuspSign : Matrix (Fin 2) (Fin 2) ℤ :=
  !![-1, 0; 0, 1]

theorem pgl2_cusp_sign_square : pgl2CuspSign * pgl2CuspSign = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pgl2CuspSign, Matrix.mul_fin_two, Matrix.one_fin_two]

theorem pgl2_cusp_sign_unit : IsUnit pgl2CuspSign := by
  exact isUnit_iff_exists.mpr
    ⟨pgl2CuspSign, pgl2_cusp_sign_square, pgl2_cusp_sign_square⟩

theorem pgl2_cusp_sign_det : pgl2CuspSign.det = -1 := by
  simp [pgl2CuspSign, Matrix.det_fin_two]

/-- Every exact determinant-`−p` integral matrix also lies in the same
unrestricted integral double orbit. The sign correction is a left unit. -/
theorem pgl2_cusp_det_neg_prime_integral_double_orbit (p : ℕ) [Fact p.Prime]
    (g : Matrix (Fin 2) (Fin 2) ℤ) (hdet : g.det = -(p : ℤ)) :
    ∃ l r : Matrix (Fin 2) (Fin 2) ℤ,
      IsUnit l ∧ IsUnit r ∧
        l * pgl2CuspVerticalChart p * r = g := by
  have hpos : (pgl2CuspSign * g).det = (p : ℤ) := by
    rw [Matrix.det_mul, pgl2_cusp_sign_det, hdet]
    ring
  obtain ⟨l, r, hl, hr, heq⟩ :=
    pgl2_cusp_det_prime_integral_double_orbit p (pgl2CuspSign * g) hpos
  refine ⟨pgl2CuspSign * l, r, pgl2_cusp_sign_unit.mul hl, hr, ?_⟩
  calc
    (pgl2CuspSign * l) * pgl2CuspVerticalChart p * r =
      pgl2CuspSign * (l * pgl2CuspVerticalChart p * r) := by
        simp only [mul_assoc]
    _ = pgl2CuspSign * (pgl2CuspSign * g) := by rw [heq]
    _ = g := by rw [← mul_assoc, pgl2_cusp_sign_square, one_mul]

/-- The unrestricted integral double orbit of `diag(p,1)` consists exactly
of the two signed determinant-`p` strata. This is an integral statement,
not the local `PGL₂(ℚ_p)` double-coset classification. -/
theorem pgl2_cusp_integral_double_orbit_iff_det_signed (p : ℕ) [Fact p.Prime]
    (g : Matrix (Fin 2) (Fin 2) ℤ) :
    (∃ l r : Matrix (Fin 2) (Fin 2) ℤ,
      IsUnit l ∧ IsUnit r ∧
        l * pgl2CuspVerticalChart p * r = g) ↔
      g.det = (p : ℤ) ∨ g.det = -(p : ℤ) := by
  constructor
  · rintro ⟨l, r, hl, hr, heq⟩
    have hd := congrArg Matrix.det heq
    rw [Matrix.det_mul, Matrix.det_mul, pgl2_cusp_vertical_chart_det] at hd
    rcases Int.isUnit_iff.mp ((Matrix.isUnit_iff_isUnit_det l).mp hl) with hld | hld <;>
      rcases Int.isUnit_iff.mp ((Matrix.isUnit_iff_isUnit_det r).mp hr) with hrd | hrd <;>
        simp [hld, hrd] at hd ⊢ <;> omega
  · rintro (hpos | hneg)
    · exact pgl2_cusp_det_prime_integral_double_orbit p g hpos
    · exact pgl2_cusp_det_neg_prime_integral_double_orbit p g hneg

/-- A right integral-unit change of basis removes the unit factor from a
determinant `π·u`. This applies in particular to matrices over `ℤ_p` whose
determinant has valuation one once such a factorization is supplied. -/
theorem pgl2_cusp_det_unit_factor_normalize {R : Type*} [CommRing R]
    (π : R) (u : Rˣ) (g : Matrix (Fin 2) (Fin 2) R)
    (hdet : g.det = π * (u : R)) :
    ∃ k : Matrix (Fin 2) (Fin 2) R,
      IsUnit k ∧ (g * k).det = π := by
  let k : Matrix (Fin 2) (Fin 2) R := !![((u⁻¹ : Rˣ) : R), 0; 0, 1]
  have hkdet : k.det = ((u⁻¹ : Rˣ) : R) := by
    simp [k, Matrix.det_fin_two]
  have hk : IsUnit k := by
    apply (Matrix.isUnit_iff_isUnit_det k).mpr
    rw [hkdet]
    exact Units.isUnit u⁻¹
  refine ⟨k, hk, ?_⟩
  rw [Matrix.det_mul, hdet, hkdet]
  simp [mul_assoc]

/-- For exact determinant `p` over `ℤ_p`, the full column lattice is the
inverse image of its reduced column range. This is the local-ring analogue
of the earlier integral Cramer lift, before PGL₂ scalar normalization. -/
theorem pgl2_cusp_padic_range_iff_reduced_range (p : ℕ) [Fact p.Prime]
    (g : Matrix (Fin 2) (Fin 2) ℤ_[p]) (hdet : g.det = (p : ℤ_[p]))
    (v : Fin 2 → ℤ_[p]) :
    v ∈ LinearMap.range (Matrix.toLin' g) ↔
      (PadicInt.toZMod ∘ v) ∈
        LinearMap.range (Matrix.toLin' (g.map PadicInt.toZMod)) := by
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨PadicInt.toZMod ∘ w, ?_⟩
    funext i
    exact (RingHom.map_mulVec PadicInt.toZMod g w i).symm
  · rintro ⟨wbar, hwbar⟩
    classical
    choose w hw using fun i : Fin 2 =>
      ZMod.ringHom_surjective PadicInt.toZMod (wbar i)
    have hred : (PadicInt.toZMod ∘ w) = wbar := by
      funext i
      exact hw i
    have hdiff : ∀ i : Fin 2,
        (p : ℤ_[p]) ∣ v i - (Matrix.mulVec g w) i := by
      intro i
      have hi := congrFun hwbar i
      have hm := RingHom.map_mulVec PadicInt.toZMod g w i
      have hzero : PadicInt.toZMod (v i - (Matrix.mulVec g w) i) = 0 := by
        rw [map_sub, hm, hred]
        exact sub_eq_zero.mpr (by simpa [Matrix.toLin'_apply, Function.comp_apply] using hi.symm)
      have hker : v i - (Matrix.mulVec g w) i ∈
          RingHom.ker PadicInt.toZMod := hzero
      rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
        Ideal.mem_span_singleton] at hker
      exact hker
    let z : Fin 2 → ℤ_[p] := fun i => Classical.choose (hdiff i)
    have hz : v = Matrix.mulVec g w + (p : ℤ_[p]) • z := by
      funext i
      have hi := Classical.choose_spec (hdiff i)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      dsimp [z]
      linear_combination hi
    refine ⟨w + Matrix.cramer g z, ?_⟩
    change Matrix.mulVec g (w + Matrix.cramer g z) = v
    rw [Matrix.mulVec_add, Matrix.mulVec_cramer, hdet]
    exact hz.symm

/-- Exact determinant `p` makes the p-adic column map injective. -/
theorem pgl2_cusp_padic_det_prime_injective (p : ℕ) [Fact p.Prime]
    (g : Matrix (Fin 2) (Fin 2) ℤ_[p]) (hdet : g.det = (p : ℤ_[p])) :
    Function.Injective (Matrix.toLin' g) := by
  intro x y h
  have hp0 : (p : ℤ_[p]) ≠ 0 := PadicInt.irreducible_p.ne_zero
  have hh := congrArg (Matrix.mulVec g.adjugate) h
  change Matrix.mulVec g.adjugate (Matrix.mulVec g x) =
    Matrix.mulVec g.adjugate (Matrix.mulVec g y) at hh
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hdet,
    Matrix.smul_mulVec_assoc, Matrix.one_mulVec] at hh
  funext i
  have hi := congrFun hh i
  exact mul_left_cancel₀ hp0 (by simpa [Pi.smul_apply] using hi)

/-- At exact determinant `p`, equal residue column lines are equivalent to
a right `GL₂(ℤ_p)` change of basis. This remains a statement about matrix
representatives, before passage to `PGL₂(ℚ_p)` scalar classes. -/
theorem pgl2_cusp_padic_det_prime_right_iff_reduced_range
    (p : ℕ) [Fact p.Prime]
    (g h : Matrix (Fin 2) (Fin 2) ℤ_[p])
    (hg : g.det = (p : ℤ_[p])) (hh : h.det = (p : ℤ_[p])) :
    (∃ k : Matrix (Fin 2) (Fin 2) ℤ_[p], IsUnit k ∧ g * k = h) ↔
      LinearMap.range (Matrix.toLin' (g.map PadicInt.toZMod)) =
        LinearMap.range (Matrix.toLin' (h.map PadicInt.toZMod)) := by
  constructor
  · rintro ⟨k, hk, hmul⟩
    have hr := pgl2_cusp_padic_reduced_column_range_right p g k hk
    rw [hmul] at hr
    exact hr.symm
  · intro hred
    have hr : LinearMap.range (Matrix.toLin' g) =
        LinearMap.range (Matrix.toLin' h) := by
      apply Submodule.ext
      intro v
      rw [pgl2_cusp_padic_range_iff_reduced_range p g hg v,
        pgl2_cusp_padic_range_iff_reduced_range p h hh v, hred]
    exact pgl2_cusp_column_range_converse g h
      (pgl2_cusp_padic_det_prime_injective p g hg)
      (pgl2_cusp_padic_det_prime_injective p h hh) hr

/-- In the full determinant-valuation-one matrix stratum, the reduced
column line still classifies right `GL₂(ℤ_p)` cosets. Unit determinant
factors are removed on the right before applying the exact-`p` result.
This does not pass to scalar classes in `PGL₂(ℚ_p)` or identify Haar mass. -/
theorem pgl2_cusp_padic_det_unit_right_iff_reduced_range
    (p : ℕ) [Fact p.Prime]
    (g h : Matrix (Fin 2) (Fin 2) ℤ_[p]) (u v : ℤ_[p]ˣ)
    (hg : g.det = (p : ℤ_[p]) * (u : ℤ_[p]))
    (hh : h.det = (p : ℤ_[p]) * (v : ℤ_[p])) :
    (∃ k : Matrix (Fin 2) (Fin 2) ℤ_[p], IsUnit k ∧ g * k = h) ↔
      LinearMap.range (Matrix.toLin' (g.map PadicInt.toZMod)) =
        LinearMap.range (Matrix.toLin' (h.map PadicInt.toZMod)) := by
  constructor
  · rintro ⟨k, hk, hmul⟩
    have hr := pgl2_cusp_padic_reduced_column_range_right p g k hk
    rw [hmul] at hr
    exact hr.symm
  · intro hred
    obtain ⟨kg, hkg, hdg⟩ :=
      pgl2_cusp_det_unit_factor_normalize (p : ℤ_[p]) u g hg
    obtain ⟨kh, hkh, hdh⟩ :=
      pgl2_cusp_det_unit_factor_normalize (p : ℤ_[p]) v h hh
    have hredg := pgl2_cusp_padic_reduced_column_range_right p g kg hkg
    have hredh := pgl2_cusp_padic_reduced_column_range_right p h kh hkh
    have hnorm : LinearMap.range
        (Matrix.toLin' ((g * kg).map PadicInt.toZMod)) =
        LinearMap.range (Matrix.toLin' ((h * kh).map PadicInt.toZMod)) := by
      calc
        _ = LinearMap.range (Matrix.toLin' (g.map PadicInt.toZMod)) := hredg
        _ = LinearMap.range (Matrix.toLin' (h.map PadicInt.toZMod)) := hred
        _ = _ := hredh.symm
    obtain ⟨k, hk, heq⟩ :=
      (pgl2_cusp_padic_det_prime_right_iff_reduced_range p
        (g * kg) (h * kh) hdg hdh).mpr hnorm
    letI : Invertible kh := hkh.nonempty_invertible.some
    have hki : IsUnit kh⁻¹ := by
      apply isUnit_iff_exists.mpr
      exact ⟨kh, Matrix.inv_mul_of_invertible kh,
        Matrix.mul_inv_of_invertible kh⟩
    refine ⟨kg * k * kh⁻¹, (hkg.mul hk).mul hki, ?_⟩
    calc
      g * (kg * k * kh⁻¹) = ((g * kg) * k) * kh⁻¹ := by simp only [mul_assoc]
      _ = (h * kh) * kh⁻¹ := by rw [heq]
      _ = h := by rw [mul_assoc, Matrix.mul_inv_of_invertible, mul_one]

/-- The vertical and affine integral charts, now written as actual
`ℤ_p` matrices. -/
noncomputable def pgl2CuspPadicVerticalChart (p : ℕ) [Fact p.Prime] :
    Matrix (Fin 2) (Fin 2) ℤ_[p] :=
  !![(p : ℤ_[p]), 0; 0, 1]

noncomputable def pgl2CuspPadicAffineChart (p : ℕ) [Fact p.Prime] (t : ℤ) :
    Matrix (Fin 2) (Fin 2) ℤ_[p] :=
  !![1, 0; (t : ℤ_[p]), (p : ℤ_[p])]

theorem pgl2_cusp_padic_vertical_chart_det (p : ℕ) [Fact p.Prime] :
    (pgl2CuspPadicVerticalChart p).det = (p : ℤ_[p]) := by
  simp [pgl2CuspPadicVerticalChart, Matrix.det_fin_two]

theorem pgl2_cusp_padic_affine_chart_det (p : ℕ) [Fact p.Prime] (t : ℤ) :
    (pgl2CuspPadicAffineChart p t).det = (p : ℤ_[p]) := by
  simp [pgl2CuspPadicAffineChart, Matrix.det_fin_two]

theorem pgl2_cusp_padic_vertical_chart_reduction (p : ℕ) [Fact p.Prime] :
    (pgl2CuspPadicVerticalChart p).map PadicInt.toZMod =
      pgl2CuspReducedVerticalChart p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pgl2CuspPadicVerticalChart, pgl2CuspReducedVerticalChart,
      pgl2CuspVerticalChart]

theorem pgl2_cusp_padic_affine_chart_reduction (p : ℕ) [Fact p.Prime]
    (t : ℤ) :
    (pgl2CuspPadicAffineChart p t).map PadicInt.toZMod =
      pgl2CuspReducedChart p t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pgl2CuspPadicAffineChart, pgl2CuspReducedChart,
      pgl2CuspBasis]

/-- Every exact determinant-`p` p-adic matrix is right equivalent to one
of the displayed actual `ℤ_p` charts. This is chart exhaustion for the
normalized matrix stratum, before PGL₂ scalar classes and Haar measures. -/
theorem pgl2_cusp_padic_det_prime_right_chart (p : ℕ) [Fact p.Prime]
    (g : Matrix (Fin 2) (Fin 2) ℤ_[p]) (hdet : g.det = (p : ℤ_[p])) :
    ∃ k : Matrix (Fin 2) (Fin 2) ℤ_[p],
      IsUnit k ∧
        (g * k = pgl2CuspPadicVerticalChart p ∨
          ∃ t : ℤ, g * k = pgl2CuspPadicAffineChart p t) := by
  classical
  have hline := pgl2_cusp_padic_reduced_range_in_chart_lines p g hdet
  unfold pgl2CuspAllChartLines at hline
  rcases Finset.mem_insert.mp hline with hv | ha
  · have hright := (pgl2_cusp_padic_det_prime_right_iff_reduced_range p g
      (pgl2CuspPadicVerticalChart p) hdet
      (pgl2_cusp_padic_vertical_chart_det p)).mpr (by
        rw [pgl2_cusp_padic_vertical_chart_reduction]
        exact hv)
    obtain ⟨k, hk, heq⟩ := hright
    exact ⟨k, hk, Or.inl heq⟩
  · obtain ⟨s, _, hs⟩ := Finset.mem_image.mp ha
    have hright := (pgl2_cusp_padic_det_prime_right_iff_reduced_range p g
      (pgl2CuspPadicAffineChart p (s.val : ℤ)) hdet
      (pgl2_cusp_padic_affine_chart_det p (s.val : ℤ))).mpr (by
        rw [pgl2_cusp_padic_affine_chart_reduction]
        exact hs.symm)
    obtain ⟨k, hk, heq⟩ := hright
    exact ⟨k, hk, Or.inr ⟨(s.val : ℤ), heq⟩⟩

/-- Explicit p-adic left shear and Weyl swap connecting the local charts. -/
noncomputable def pgl2CuspPadicShear (p : ℕ) [Fact p.Prime] (t : ℤ) :
    Matrix (Fin 2) (Fin 2) ℤ_[p] :=
  !![1, 0; (t : ℤ_[p]), 1]

noncomputable def pgl2CuspPadicSwap (p : ℕ) [Fact p.Prime] :
    Matrix (Fin 2) (Fin 2) ℤ_[p] :=
  !![0, 1; 1, 0]

theorem pgl2_cusp_padic_shear_unit (p : ℕ) [Fact p.Prime] (t : ℤ) :
    IsUnit (pgl2CuspPadicShear p t) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  simp [pgl2CuspPadicShear, Matrix.det_fin_two]

theorem pgl2_cusp_padic_swap_unit (p : ℕ) [Fact p.Prime] :
    IsUnit (pgl2CuspPadicSwap p) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  simp [pgl2CuspPadicSwap, Matrix.det_fin_two]

theorem pgl2_cusp_padic_vertical_to_chart (p : ℕ) [Fact p.Prime]
    (t : ℤ) :
    ∃ l r : Matrix (Fin 2) (Fin 2) ℤ_[p],
      IsUnit l ∧ IsUnit r ∧
        l * pgl2CuspPadicVerticalChart p * r =
          pgl2CuspPadicAffineChart p t := by
  refine ⟨pgl2CuspPadicShear p t * pgl2CuspPadicSwap p,
    pgl2CuspPadicSwap p,
    (pgl2_cusp_padic_shear_unit p t).mul (pgl2_cusp_padic_swap_unit p),
    pgl2_cusp_padic_swap_unit p, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pgl2CuspPadicShear, pgl2CuspPadicSwap,
      pgl2CuspPadicVerticalChart, pgl2CuspPadicAffineChart,
      Matrix.mul_fin_two]

/-- Every exact determinant-`p` p-adic matrix is in the left/right
`GL₂(ℤ_p)` double orbit of `diag(p,1)`. -/
theorem pgl2_cusp_padic_det_prime_double_orbit (p : ℕ) [Fact p.Prime]
    (g : Matrix (Fin 2) (Fin 2) ℤ_[p]) (hdet : g.det = (p : ℤ_[p])) :
    ∃ l r : Matrix (Fin 2) (Fin 2) ℤ_[p],
      IsUnit l ∧ IsUnit r ∧
        l * pgl2CuspPadicVerticalChart p * r = g := by
  obtain ⟨k, hk, hchart⟩ := pgl2_cusp_padic_det_prime_right_chart p g hdet
  letI : Invertible k := hk.nonempty_invertible.some
  have hki : IsUnit k⁻¹ := by
    apply isUnit_iff_exists.mpr
    exact ⟨k, Matrix.inv_mul_of_invertible k, Matrix.mul_inv_of_invertible k⟩
  rcases hchart with hv | ⟨t, ht⟩
  · refine ⟨1, k⁻¹, by simp, hki, ?_⟩
    calc
      1 * pgl2CuspPadicVerticalChart p * k⁻¹ =
        (g * k) * k⁻¹ := by rw [hv]; simp
      _ = g := by rw [mul_assoc, Matrix.mul_inv_of_invertible, mul_one]
  · obtain ⟨l, r, hl, hr, hvr⟩ := pgl2_cusp_padic_vertical_to_chart p t
    refine ⟨l, r * k⁻¹, hl, hr.mul hki, ?_⟩
    calc
      l * pgl2CuspPadicVerticalChart p * (r * k⁻¹) =
        (l * pgl2CuspPadicVerticalChart p * r) * k⁻¹ := by
          simp only [mul_assoc]
      _ = (g * k) * k⁻¹ := by rw [hvr, ht]
      _ = g := by rw [mul_assoc, Matrix.mul_inv_of_invertible, mul_one]

/-- A supplied determinant factorization `p·u` suffices for the actual
`GL₂(ℤ_p)` double-orbit inclusion. The valuation-one characterization and
passage to PGL₂ scalar classes remain separate. -/
theorem pgl2_cusp_padic_det_unit_double_orbit (p : ℕ) [Fact p.Prime]
    (g : Matrix (Fin 2) (Fin 2) ℤ_[p]) (u : ℤ_[p]ˣ)
    (hdet : g.det = (p : ℤ_[p]) * (u : ℤ_[p])) :
    ∃ l r : Matrix (Fin 2) (Fin 2) ℤ_[p],
      IsUnit l ∧ IsUnit r ∧
        l * pgl2CuspPadicVerticalChart p * r = g := by
  obtain ⟨k, hk, hkdet⟩ :=
    pgl2_cusp_det_unit_factor_normalize (p : ℤ_[p]) u g hdet
  obtain ⟨l, r, hl, hr, hrep⟩ :=
    pgl2_cusp_padic_det_prime_double_orbit p (g * k) hkdet
  letI : Invertible k := hk.nonempty_invertible.some
  have hki : IsUnit k⁻¹ := by
    apply isUnit_iff_exists.mpr
    exact ⟨k, Matrix.inv_mul_of_invertible k, Matrix.mul_inv_of_invertible k⟩
  refine ⟨l, r * k⁻¹, hl, hr.mul hki, ?_⟩
  calc
    l * pgl2CuspPadicVerticalChart p * (r * k⁻¹) =
      (l * pgl2CuspPadicVerticalChart p * r) * k⁻¹ := by
        simp only [mul_assoc]
    _ = (g * k) * k⁻¹ := by rw [hrep]
    _ = g := by rw [mul_assoc, Matrix.mul_inv_of_invertible, mul_one]

/-- The `GL₂(ℤ_p)` double orbit of `diag(p,1)` is exactly the set of
integral matrices whose determinant is `p` times a unit. This is a matrix
double-coset statement, not yet an identification of PGL₂ scalar classes,
geometric blowup labels or their normalized measures. -/
theorem pgl2_cusp_padic_double_orbit_iff_det_unit (p : ℕ) [Fact p.Prime]
    (g : Matrix (Fin 2) (Fin 2) ℤ_[p]) :
    (∃ l r : Matrix (Fin 2) (Fin 2) ℤ_[p],
      IsUnit l ∧ IsUnit r ∧
        l * pgl2CuspPadicVerticalChart p * r = g) ↔
      ∃ u : ℤ_[p]ˣ, g.det = (p : ℤ_[p]) * (u : ℤ_[p]) := by
  constructor
  · rintro ⟨l, r, hl, hr, heq⟩
    have hu : IsUnit (l.det * r.det) :=
      ((Matrix.isUnit_iff_isUnit_det l).mp hl).mul
        ((Matrix.isUnit_iff_isUnit_det r).mp hr)
    refine ⟨hu.unit, ?_⟩
    have hd := congrArg Matrix.det heq
    rw [Matrix.det_mul, Matrix.det_mul,
      pgl2_cusp_padic_vertical_chart_det] at hd
    rw [hu.unit_spec]
    calc
      g.det = l.det * (p : ℤ_[p]) * r.det := hd.symm
      _ = (p : ℤ_[p]) * (l.det * r.det) := by ring
  · rintro ⟨u, hdet⟩
    exact pgl2_cusp_padic_det_unit_double_orbit p g u hdet

theorem pgl2_cusp_padic_unit_valuation_zero (p : ℕ) [Fact p.Prime]
    (u : ℤ_[p]ˣ) : (u : ℤ_[p]).valuation = 0 := by
  have hh := PadicInt.valuation_mul (Units.ne_zero u) (Units.ne_zero u⁻¹)
  have hmul : (u : ℤ_[p]) * (u⁻¹ : ℤ_[p]ˣ) = 1 := by simp
  rw [hmul, PadicInt.valuation_one] at hh
  omega

/-- For a nonzero determinant over `ℤ_p`, valuation one is exactly the
factorization `p·u` by a p-adic unit. -/
theorem pgl2_cusp_padic_det_valuation_one_iff_unit_factor
    (p : ℕ) [Fact p.Prime] (g : Matrix (Fin 2) (Fin 2) ℤ_[p])
    (hzero : g.det ≠ 0) :
    g.det.valuation = 1 ↔
      ∃ u : ℤ_[p]ˣ, g.det = (p : ℤ_[p]) * (u : ℤ_[p]) := by
  constructor
  · intro hval
    refine ⟨PadicInt.unitCoeff hzero, ?_⟩
    calc
      g.det = (PadicInt.unitCoeff hzero : ℤ_[p]) *
          (p : ℤ_[p]) ^ g.det.valuation :=
        PadicInt.unitCoeff_spec hzero
      _ = (p : ℤ_[p]) * (PadicInt.unitCoeff hzero : ℤ_[p]) := by
        rw [hval, pow_one, mul_comm]
  · rintro ⟨u, hdet⟩
    rw [hdet, PadicInt.valuation_mul (PadicInt.irreducible_p.ne_zero)
      (Units.ne_zero u), PadicInt.valuation_p,
      pgl2_cusp_padic_unit_valuation_zero p u]

/-- For a nonzero integral p-adic determinant, valuation one characterizes
the actual `GL₂(ℤ_p)` double orbit of `diag(p,1)`. The PGL₂ scalar quotient
and contact measure are not part of this matrix theorem. -/
theorem pgl2_cusp_padic_double_orbit_iff_det_valuation_one
    (p : ℕ) [Fact p.Prime] (g : Matrix (Fin 2) (Fin 2) ℤ_[p])
    (hzero : g.det ≠ 0) :
    (∃ l r : Matrix (Fin 2) (Fin 2) ℤ_[p],
      IsUnit l ∧ IsUnit r ∧
        l * pgl2CuspPadicVerticalChart p * r = g) ↔
      g.det.valuation = 1 := by
  rw [pgl2_cusp_padic_double_orbit_iff_det_unit,
    pgl2_cusp_padic_det_valuation_one_iff_unit_factor p g hzero]

/-- Reduced column lines classify right `GL₂(ℤ_p)` equivalence throughout
the nonzero determinant-valuation-one matrix stratum, without supplying
unit factors separately. This is before the `PGL₂(ℚ_p)` scalar quotient. -/
theorem pgl2_cusp_padic_valuation_one_right_iff_reduced_range
    (p : ℕ) [Fact p.Prime]
    (g h : Matrix (Fin 2) (Fin 2) ℤ_[p])
    (hg0 : g.det ≠ 0) (hh0 : h.det ≠ 0)
    (hg : g.det.valuation = 1) (hh : h.det.valuation = 1) :
    (∃ k : Matrix (Fin 2) (Fin 2) ℤ_[p], IsUnit k ∧ g * k = h) ↔
      LinearMap.range (Matrix.toLin' (g.map PadicInt.toZMod)) =
        LinearMap.range (Matrix.toLin' (h.map PadicInt.toZMod)) := by
  obtain ⟨u, hu⟩ :=
    (pgl2_cusp_padic_det_valuation_one_iff_unit_factor p g hg0).mp hg
  obtain ⟨v, hv⟩ :=
    (pgl2_cusp_padic_det_valuation_one_iff_unit_factor p h hh0).mp hh
  exact pgl2_cusp_padic_det_unit_right_iff_reduced_range p g h u v hu hv

/-- The reduced lines realized by actual exact determinant-`p` p-adic
matrices are precisely the displayed `p+1` chart lines. Together with the
right-coset iff, these lines label all right `GL₂(ℤ_p)` cosets in that
normalized matrix stratum. This is not yet a Haar measure statement. -/
theorem pgl2_cusp_padic_exact_prime_line_image (p : ℕ) [Fact p.Prime] :
    {L : Submodule (ZMod p) (Fin 2 → ZMod p) |
      ∃ g : Matrix (Fin 2) (Fin 2) ℤ_[p],
        g.det = (p : ℤ_[p]) ∧
          L = LinearMap.range (Matrix.toLin' (g.map PadicInt.toZMod))} =
      (pgl2CuspAllChartLines p : Set
        (Submodule (ZMod p) (Fin 2 → ZMod p))) := by
  classical
  ext L
  constructor
  · rintro ⟨g, hdet, rfl⟩
    exact pgl2_cusp_padic_reduced_range_in_chart_lines p g hdet
  · intro hL
    change L ∈ pgl2CuspAllChartLines p at hL
    unfold pgl2CuspAllChartLines at hL
    rcases Finset.mem_insert.mp hL with hv | ha
    · refine ⟨pgl2CuspPadicVerticalChart p,
        pgl2_cusp_padic_vertical_chart_det p, ?_⟩
      rw [pgl2_cusp_padic_vertical_chart_reduction]
      exact hv
    · obtain ⟨s, _, hs⟩ := Finset.mem_image.mp ha
      refine ⟨pgl2CuspPadicAffineChart p (s.val : ℤ),
        pgl2_cusp_padic_affine_chart_det p (s.val : ℤ), ?_⟩
      rw [pgl2_cusp_padic_affine_chart_reduction]
      exact hs.symm

/-- There are exactly `p+1` reduced-line labels realized by exact
determinant-`p` p-adic matrices. The preceding right-coset iff identifies
their induced right-equivalence classes; no quotient type or Haar measure
is asserted here. -/
theorem pgl2_cusp_padic_exact_prime_line_count (p : ℕ) [Fact p.Prime] :
    Set.ncard {L : Submodule (ZMod p) (Fin 2 → ZMod p) |
      ∃ g : Matrix (Fin 2) (Fin 2) ℤ_[p],
        g.det = (p : ℤ_[p]) ∧
          L = LinearMap.range (Matrix.toLin' (g.map PadicInt.toZMod))} =
      p + 1 := by
  rw [pgl2_cusp_padic_exact_prime_line_image,
    Set.ncard_coe_Finset, pgl2_cusp_all_chart_line_count]

/-- The left `GL₂(ℤ_p)` action reaches every reduced line realized by an
exact-determinant-`p` matrix from the vertical chart. The left-translated
matrix may have determinant `p` times a unit. The double-orbit theorem supplies
the left factor, and the right factor leaves the reduced column range fixed.
This is the finite transitivity input for equal line masses, before a
quotient Haar measure has been constructed. -/
theorem pgl2_cusp_padic_left_reaches_chart_line (p : ℕ) [Fact p.Prime]
    (L : Submodule (ZMod p) (Fin 2 → ZMod p))
    (hL : L ∈ pgl2CuspAllChartLines p) :
    ∃ l : Matrix (Fin 2) (Fin 2) ℤ_[p], IsUnit l ∧
      L = LinearMap.range (Matrix.toLin'
        ((l * pgl2CuspPadicVerticalChart p).map PadicInt.toZMod)) := by
  have hs : L ∈ {M : Submodule (ZMod p) (Fin 2 → ZMod p) |
      ∃ g : Matrix (Fin 2) (Fin 2) ℤ_[p],
        g.det = (p : ℤ_[p]) ∧
          M = LinearMap.range (Matrix.toLin' (g.map PadicInt.toZMod))} := by
    rw [pgl2_cusp_padic_exact_prime_line_image]
    exact hL
  obtain ⟨g, hdet, hrange⟩ := hs
  obtain ⟨l, r, hl, hr, hrep⟩ :=
    pgl2_cusp_padic_det_prime_double_orbit p g hdet
  refine ⟨l, hl, ?_⟩
  have hright := pgl2_cusp_padic_reduced_column_range_right p
    (l * pgl2CuspPadicVerticalChart p) r hr
  rw [hrep] at hright
  exact hrange.trans hright

/-- The full nonzero determinant-valuation-one matrix stratum realizes
exactly the same finite family of reduced lines as the exact-`p` stratum.
The forward direction removes the determinant unit by a right unit; the
reverse direction uses the explicit exact-`p` chart matrices. This remains
before quotienting by PGL₂ scalars or assigning Haar mass. -/
theorem pgl2_cusp_padic_valuation_one_line_image (p : ℕ) [Fact p.Prime] :
    {L : Submodule (ZMod p) (Fin 2 → ZMod p) |
      ∃ g : Matrix (Fin 2) (Fin 2) ℤ_[p],
        g.det ≠ 0 ∧ g.det.valuation = 1 ∧
          L = LinearMap.range (Matrix.toLin' (g.map PadicInt.toZMod))} =
      (pgl2CuspAllChartLines p : Set
        (Submodule (ZMod p) (Fin 2 → ZMod p))) := by
  classical
  ext L
  constructor
  · rintro ⟨g, hzero, hval, rfl⟩
    obtain ⟨u, hu⟩ :=
      (pgl2_cusp_padic_det_valuation_one_iff_unit_factor p g hzero).mp hval
    obtain ⟨k, hk, hdet⟩ :=
      pgl2_cusp_det_unit_factor_normalize (p : ℤ_[p]) u g hu
    have hr := pgl2_cusp_padic_reduced_column_range_right p g k hk
    rw [← hr]
    exact pgl2_cusp_padic_reduced_range_in_chart_lines p (g * k) hdet
  · intro hL
    have hs : L ∈ {M : Submodule (ZMod p) (Fin 2 → ZMod p) |
        ∃ g : Matrix (Fin 2) (Fin 2) ℤ_[p],
          g.det = (p : ℤ_[p]) ∧
            M = LinearMap.range (Matrix.toLin' (g.map PadicInt.toZMod))} := by
      rw [pgl2_cusp_padic_exact_prime_line_image]
      exact hL
    obtain ⟨g, hdet, hrange⟩ := hs
    refine ⟨g, ?_, ?_, hrange⟩
    · rw [hdet]
      exact PadicInt.irreducible_p.ne_zero
    · rw [hdet]
      exact PadicInt.valuation_p

/-- The valuation-one matrix stratum has exactly `p+1` realized reduced
line labels; right-equivalence classes are identified by the preceding
valuation-one right-coset theorem. -/
theorem pgl2_cusp_padic_valuation_one_line_count (p : ℕ) [Fact p.Prime] :
    Set.ncard {L : Submodule (ZMod p) (Fin 2 → ZMod p) |
      ∃ g : Matrix (Fin 2) (Fin 2) ℤ_[p],
        g.det ≠ 0 ∧ g.det.valuation = 1 ∧
          L = LinearMap.range (Matrix.toLin' (g.map PadicInt.toZMod))} =
      p + 1 := by
  rw [pgl2_cusp_padic_valuation_one_line_image,
    Set.ncard_coe_Finset, pgl2_cusp_all_chart_line_count]

/-- A left `GL₂(ℤ_p)` unit sends every displayed reduced line to another
displayed reduced line through its residue linear map. Realize the input
line by an exact-`p` matrix, then remove the new determinant unit on the
right. The theorem constructs the finite line endomap, not a Haar law. -/
theorem pgl2_cusp_padic_left_unit_preserves_lines (p : ℕ) [Fact p.Prime]
    (l : Matrix (Fin 2) (Fin 2) ℤ_[p]) (hl : IsUnit l)
    (L : Submodule (ZMod p) (Fin 2 → ZMod p))
    (hL : L ∈ pgl2CuspAllChartLines p) :
    L.map (Matrix.toLin' (l.map PadicInt.toZMod)) ∈
      pgl2CuspAllChartLines p := by
  have hs : L ∈ {M : Submodule (ZMod p) (Fin 2 → ZMod p) |
      ∃ g : Matrix (Fin 2) (Fin 2) ℤ_[p],
        g.det = (p : ℤ_[p]) ∧
          M = LinearMap.range (Matrix.toLin' (g.map PadicInt.toZMod))} := by
    rw [pgl2_cusp_padic_exact_prime_line_image]
    exact hL
  obtain ⟨g, hg, hrange⟩ := hs
  have hu : IsUnit l.det := (Matrix.isUnit_iff_isUnit_det l).mp hl
  have hdet : (l * g).det = (p : ℤ_[p]) * (hu.unit : ℤ_[p]) := by
    rw [Matrix.det_mul, hg, hu.unit_spec]
    ring
  obtain ⟨k, hk, hkdet⟩ :=
    pgl2_cusp_det_unit_factor_normalize (p : ℤ_[p]) hu.unit (l * g) hdet
  have hm := pgl2_cusp_padic_reduced_range_in_chart_lines p ((l * g) * k) hkdet
  have hr := pgl2_cusp_padic_reduced_column_range_right p (l * g) k hk
  have hmg : LinearMap.range (Matrix.toLin' ((l * g).map PadicInt.toZMod)) ∈
      pgl2CuspAllChartLines p := by
    rw [← hr]
    exact hm
  rw [hrange, ← pgl2_cusp_padic_reduced_column_range_left]
  exact hmg

/-- A left matrix unit induces an injective map on all residue-field
submodules. This uses its inverse after reduction, before restricting to
the finite family of cusp lines. -/
theorem pgl2_cusp_padic_left_unit_line_injective (p : ℕ) [Fact p.Prime]
    (l : Matrix (Fin 2) (Fin 2) ℤ_[p]) (hl : IsUnit l) :
    Function.Injective (fun L : Submodule (ZMod p) (Fin 2 → ZMod p) =>
      L.map (Matrix.toLin' (l.map PadicInt.toZMod))) := by
  letI : Invertible l := hl.nonempty_invertible.some
  have hu : IsUnit (l.map PadicInt.toZMod) := by
    apply isUnit_iff_exists.mpr
    refine ⟨(l⁻¹).map PadicInt.toZMod, ?_, ?_⟩
    · rw [← Matrix.map_mul, Matrix.mul_inv_of_invertible]
      simp
    · rw [← Matrix.map_mul, Matrix.inv_mul_of_invertible]
      simp
  letI : Invertible (l.map PadicInt.toZMod) := hu.nonempty_invertible.some
  have hi : Function.Injective (Matrix.toLin' (l.map PadicInt.toZMod)) := by
    intro x y hxy
    have h := congrArg (Matrix.toLin' (l.map PadicInt.toZMod)⁻¹) hxy
    simpa [← Matrix.toLin'_mul_apply, Matrix.inv_mul_of_invertible] using h
  exact Submodule.map_injective_of_injective hi

/-- A left `GL₂(ℤ_p)` unit permutes the actually realized finite family
of `p+1` matrix line labels. The map is the reduced left action; no
PGL₂ scalar quotient or Haar measure is constructed. -/
noncomputable def pgl2CuspPadicLinePerm (p : ℕ) [Fact p.Prime]
    (l : Matrix (Fin 2) (Fin 2) ℤ_[p]) (hl : IsUnit l) :
    {L : Submodule (ZMod p) (Fin 2 → ZMod p) //
      L ∈ pgl2CuspAllChartLines p} ≃
    {L : Submodule (ZMod p) (Fin 2 → ZMod p) //
      L ∈ pgl2CuspAllChartLines p} := by
  let f : {L : Submodule (ZMod p) (Fin 2 → ZMod p) //
      L ∈ pgl2CuspAllChartLines p} →
      {L : Submodule (ZMod p) (Fin 2 → ZMod p) //
      L ∈ pgl2CuspAllChartLines p} :=
    fun L => ⟨L.1.map (Matrix.toLin' (l.map PadicInt.toZMod)),
      pgl2_cusp_padic_left_unit_preserves_lines p l hl L.1 L.2⟩
  apply Equiv.ofBijective f
  apply (Finite.injective_iff_bijective).mp
  intro L M h
  apply Subtype.ext
  exact pgl2_cusp_padic_left_unit_line_injective p l hl (congrArg Subtype.val h)

/-- The finite line permutation is explicitly the reduced left matrix map. -/
theorem pgl2_cusp_padic_line_perm_apply (p : ℕ) [Fact p.Prime]
    (l : Matrix (Fin 2) (Fin 2) ℤ_[p]) (hl : IsUnit l)
    (L : {L : Submodule (ZMod p) (Fin 2 → ZMod p) //
      L ∈ pgl2CuspAllChartLines p}) :
    (pgl2CuspPadicLinePerm p l hl L).1 =
      L.1.map (Matrix.toLin' (l.map PadicInt.toZMod)) := rfl

/-- The identity matrix induces the identity permutation of the line labels. -/
theorem pgl2_cusp_padic_line_perm_one (p : ℕ) [Fact p.Prime] :
    pgl2CuspPadicLinePerm p 1 (isUnit_one : IsUnit
      (1 : Matrix (Fin 2) (Fin 2) ℤ_[p])) = Equiv.refl _ := by
  apply Equiv.ext
  intro L
  apply Subtype.ext
  rw [pgl2_cusp_padic_line_perm_apply]
  simp

/-- Multiplication of left matrix units composes the induced permutations
in the same order as the left action on column vectors. -/
theorem pgl2_cusp_padic_line_perm_mul (p : ℕ) [Fact p.Prime]
    (l m : Matrix (Fin 2) (Fin 2) ℤ_[p]) (hl : IsUnit l) (hm : IsUnit m) :
    pgl2CuspPadicLinePerm p (l * m) (hl.mul hm) =
      (pgl2CuspPadicLinePerm p m hm).trans (pgl2CuspPadicLinePerm p l hl) := by
  apply Equiv.ext
  intro L
  apply Subtype.ext
  rw [pgl2_cusp_padic_line_perm_apply, Equiv.trans_apply,
    pgl2_cusp_padic_line_perm_apply, pgl2_cusp_padic_line_perm_apply]
  rw [Matrix.map_mul, Matrix.toLin'_mul, Submodule.map_comp]

/-- An invariant, normalized weight on the actual finite family of p-adic
matrix line labels is uniform. Left transitivity proves equal weights; the
`p+1` count fixes their value. Identifying `weight` with a quotient Haar
law remains a separate geometric and measure obligation. -/
theorem pgl2_cusp_padic_invariant_line_mass (p : ℕ) [Fact p.Prime]
    (weight : Submodule (ZMod p) (Fin 2 → ZMod p) → ℝ)
    (hinvariant : ∀ l : Matrix (Fin 2) (Fin 2) ℤ_[p], IsUnit l →
      weight (LinearMap.range (Matrix.toLin'
        ((l * pgl2CuspPadicVerticalChart p).map PadicInt.toZMod))) =
      weight (LinearMap.range (Matrix.toLin'
        ((pgl2CuspPadicVerticalChart p).map PadicInt.toZMod))))
    (htotal : ∑ L ∈ pgl2CuspAllChartLines p, weight L = 1) :
    ∀ L ∈ pgl2CuspAllChartLines p, weight L = 1 / ((p : ℝ) + 1) := by
  classical
  let base : Submodule (ZMod p) (Fin 2 → ZMod p) :=
    LinearMap.range (Matrix.toLin'
      ((pgl2CuspPadicVerticalChart p).map PadicInt.toZMod))
  have hall : ∀ L ∈ pgl2CuspAllChartLines p, weight L = weight base := by
    intro L hL
    obtain ⟨l, hl, heq⟩ := pgl2_cusp_padic_left_reaches_chart_line p L hL
    rw [heq]
    exact hinvariant l hl
  have hsum : (p + 1 : ℝ) * weight base = 1 := by
    have hs : ∑ L ∈ pgl2CuspAllChartLines p, weight L =
        ((pgl2CuspAllChartLines p).card : ℝ) * weight base := by
      calc
        _ = ∑ _L ∈ pgl2CuspAllChartLines p, weight base :=
          Finset.sum_congr rfl (fun L hL => hall L hL)
        _ = _ := by simp
    rw [pgl2_cusp_all_chart_line_count] at hs
    simpa only [Nat.cast_add, Nat.cast_one] using hs.symm.trans htotal
  intro L hL
  rw [hall L hL]
  have hp : (p : ℝ) + 1 ≠ 0 := by positivity
  apply (eq_div_iff hp).mpr
  calc
    weight base * ((p : ℝ) + 1) = ((p : ℝ) + 1) * weight base := mul_comm _ _
    _ = 1 := hsum

/-- Restricting a uniform `p+1`-line weight to the displayed `p` affine
lines and renormalizing gives `1/p` per affine line. The geometric blowup
label restriction and Haar identification must supply the uniform weight
and justify this restriction in the manuscript application. -/
theorem pgl2_cusp_padic_affine_conditioned_mass (p : ℕ) [Fact p.Prime]
    (weight : Submodule (ZMod p) (Fin 2 → ZMod p) → ℝ)
    (huniform : ∀ L ∈ pgl2CuspAllChartLines p,
      weight L = 1 / ((p : ℝ) + 1))
    (L : Submodule (ZMod p) (Fin 2 → ZMod p))
    (hL : L ∈ pgl2CuspAffineChartLines p) :
    weight L / (∑ M ∈ pgl2CuspAffineChartLines p, weight M) =
      1 / (p : ℝ) := by
  classical
  have hsub : ∀ M ∈ pgl2CuspAffineChartLines p,
      M ∈ pgl2CuspAllChartLines p := by
    intro M hM
    unfold pgl2CuspAllChartLines
    exact Finset.mem_insert_of_mem hM
  have hden : ∑ M ∈ pgl2CuspAffineChartLines p, weight M =
      (p : ℝ) / ((p : ℝ) + 1) := by
    calc
      _ = ∑ _M ∈ pgl2CuspAffineChartLines p,
          (1 / ((p : ℝ) + 1)) :=
        Finset.sum_congr rfl (fun M hM => huniform M (hsub M hM))
      _ = ((pgl2CuspAffineChartLines p).card : ℝ) *
          (1 / ((p : ℝ) + 1)) := by simp
      _ = (p : ℝ) / ((p : ℝ) + 1) := by
        rw [pgl2_cusp_affine_chart_line_count]
        ring
  rw [huniform L (hsub L hL), hden]
  have hp : (p : ℝ) ≠ 0 := by
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  field_simp

theorem pgl2_cusp_basis_first_mem (a₁ a₂ : ℕ) (t : ℤ) :
    pgl2CuspColumnLattice a₁ a₂ t (a₂, t * a₂) := by
  simp [pgl2CuspColumnLattice]

theorem pgl2_cusp_basis_second_mem (a₁ a₂ : ℕ) (t : ℤ) :
    pgl2CuspColumnLattice a₁ a₂ t (0, a₁) := by
  simp [pgl2CuspColumnLattice]

/-- The `a₂ = 1` endpoint still excludes short nonzero vertical vectors when
the first norm exceeds the radius. -/
theorem pgl2_cusp_no_short_vertical {a₁ a₂ R : ℕ} {t y : ℤ}
    (hR : R < a₁)
    (hy : y ≠ 0) (hsize : y.natAbs ≤ R)
    (hmem : pgl2CuspColumnLattice a₁ a₂ t (0, y)) : False := by
  have hdiv : a₁ ∣ y.natAbs := by
    exact_mod_cast (Int.natAbs_dvd_natAbs.mpr (pgl2_cusp_vertical a₁ a₂ t y hmem))
  have hpos : 0 < y.natAbs := Int.natAbs_pos.mpr hy
  exact (not_le_of_gt hR) ((Nat.le_of_dvd hpos hdiv).trans hsize)

/-- The vertical-vector exclusion uses a real radius, as in the manuscript's
short-vector event. It also includes the endpoint `a₂ = 1`. -/
theorem pgl2_cusp_no_short_vertical_real {a₁ a₂ : ℕ} {R : ℝ} {t y : ℤ}
    (hR : R < (a₁ : ℝ)) (hy : y ≠ 0)
    (hsize : |(y : ℝ)| ≤ R)
    (hmem : pgl2CuspColumnLattice a₁ a₂ t (0, y)) : False := by
  have hdiv : a₁ ∣ y.natAbs := by
    exact_mod_cast (Int.natAbs_dvd_natAbs.mpr (pgl2_cusp_vertical a₁ a₂ t y hmem))
  have hpos : 0 < y.natAbs := Int.natAbs_pos.mpr hy
  have hle : a₁ ≤ y.natAbs := Nat.le_of_dvd hpos hdiv
  have hle' : (a₁ : ℝ) ≤ y.natAbs := by exact_mod_cast hle
  have hsize' : (y.natAbs : ℝ) ≤ R := by
    simpa only [Int.cast_natAbs, Int.cast_abs] using hsize
  linarith

/-- Once a box supplies `a₂ < a₁`, every radius `u√(a₁a₂)` with
`u ≤ 1` lies below the first vertical multiple. -/
theorem pgl2_cusp_radius_below_a₁ {a₁ a₂ : ℕ} {u : ℝ}
    (ha₁ : 0 < a₁) (horder : a₂ < a₁) (hu₁ : u ≤ 1) :
    u * Real.sqrt ((a₁ : ℝ) * a₂) < a₁ := by
  have ha₁' : (0 : ℝ) < a₁ := by exact_mod_cast ha₁
  have horder' : (a₂ : ℝ) < a₁ := by exact_mod_cast horder
  have hprod : (a₁ : ℝ) * a₂ < a₁ * a₁ :=
    mul_lt_mul_of_pos_left horder' ha₁'
  have hnonneg : (0 : ℝ) ≤ (a₁ : ℝ) * a₂ := by positivity
  have hsqrt : 0 ≤ Real.sqrt ((a₁ : ℝ) * a₂) := Real.sqrt_nonneg _
  have hsqrt_lt : Real.sqrt ((a₁ : ℝ) * a₂) < a₁ := by
    nlinarith [Real.sq_sqrt hnonneg]
  calc
    u * Real.sqrt ((a₁ : ℝ) * a₂) ≤ 1 * Real.sqrt ((a₁ : ℝ) * a₂) :=
      mul_le_mul_of_nonneg_right hu₁ hsqrt
    _ = Real.sqrt ((a₁ : ℝ) * a₂) := one_mul _
    _ < a₁ := hsqrt_lt

/-- The affine-line law is normalized when the contact law really is uniform
on the `p` available nonvertical lines. The identification of these labels
with geometric contact cosets is not part of this statement. -/
theorem pgl2_cusp_affine_line_mass (p : ℕ) (hp : 0 < p) :
    ∑ _t : Fin p, (1 / (p : ℝ)) = 1 := by
  simp [hp.ne']

/-- A single selected affine line has mass `1/p` in that model. -/
theorem pgl2_cusp_affine_line_singleton (p : ℕ) (t : Fin p) :
    (∑ _s ∈ ({t} : Finset (Fin p)), (1 / (p : ℝ))) = 1 / p := by
  simp

/-- The affine lines through a residue vector are indexed by their slope.
This is the finite-field model before identifying geometric contact cosets. -/
def pgl2CuspAffineMatches {k : Type*} [Field k] [Fintype k] [DecidableEq k]
    (x y : k) : Finset k :=
  Finset.univ.filter (fun t => y = t * x)

/-- A nonzero horizontal residue determines at most one affine line. -/
theorem pgl2_cusp_affine_matches_card_le_one {k : Type*} [Field k] [Fintype k]
    [DecidableEq k] {x y : k} (hx : x ≠ 0) :
    (pgl2CuspAffineMatches x y).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have ha' : y = a * x := (Finset.mem_filter.mp ha).2
  have hb' : y = b * x := (Finset.mem_filter.mp hb).2
  exact mul_right_cancel₀ hx (ha'.symm.trans hb')

/-- A nonzero vertical residue lies on no affine
line unless its vertical coordinate also vanishes. -/
theorem pgl2_cusp_affine_matches_empty {k : Type*} [Field k] [Fintype k]
    [DecidableEq k] {y : k} (hy : y ≠ 0) :
    pgl2CuspAffineMatches (0 : k) y = ∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro t ht
  have h : y = t * (0 : k) := (Finset.mem_filter.mp ht).2
  exact hy (by simpa using h)

/-- Under the uniform law on affine line slopes, a nonzero horizontal
residue's incidence event has mass at most `1/q`, where `q = |k|`. -/
theorem pgl2_cusp_affine_match_mass_le {k : Type*} [Field k] [Fintype k]
    [DecidableEq k] {x y : k} (hx : x ≠ 0) :
    ((pgl2CuspAffineMatches x y).card : ℝ) / (Fintype.card k : ℝ) ≤
      1 / (Fintype.card k : ℝ) := by
  have hcard : ((pgl2CuspAffineMatches x y).card : ℝ) ≤ 1 := by
    exact_mod_cast pgl2_cusp_affine_matches_card_le_one hx
  have hq : (0 : ℝ) ≤ Fintype.card k := by positivity
  exact div_le_div_of_nonneg_right hcard hq

/-- For a nonzero horizontal residue the unique affine slope is `y / x`.
Thus the local model incidence mass is exactly `1 / |k|`. -/
theorem pgl2_cusp_affine_matches_singleton {k : Type*} [Field k] [Fintype k]
    [DecidableEq k] {x y : k} (hx : x ≠ 0) :
    pgl2CuspAffineMatches x y = {y / x} := by
  ext t
  simp only [pgl2CuspAffineMatches, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · intro h
    apply (eq_div_iff hx).2
    simpa only [mul_comm] using h.symm
  · intro h
    subst t
    field_simp [hx]

theorem pgl2_cusp_affine_match_mass_eq {k : Type*} [Field k] [Fintype k]
    [DecidableEq k] {x y : k} (hx : x ≠ 0) :
    ((pgl2CuspAffineMatches x y).card : ℝ) / (Fintype.card k : ℝ) =
      1 / (Fintype.card k : ℝ) := by
  rw [pgl2_cusp_affine_matches_singleton hx]
  simp

/-- The zero residue lies on every affine slope, so it has model mass one. -/
theorem pgl2_cusp_affine_zero_mass {k : Type*} [Field k] [Fintype k]
    [DecidableEq k] :
    ((pgl2CuspAffineMatches (0 : k) 0).card : ℝ) /
      (Fintype.card k : ℝ) = 1 := by
  have h : pgl2CuspAffineMatches (0 : k) 0 = Finset.univ := by
    ext t
    simp [pgl2CuspAffineMatches]
  rw [h, Finset.card_univ]
  exact div_self (by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(0 : k)⟩).ne')

/-- The exact product-law reduction for the surviving prime factors.
The hypothesis `hcontact` is where the actual CRT/Haar independence must enter;
the local bounds alone do not prove that independence. -/
theorem pgl2_cusp_contact_product_bound {ι : Type*} (s : Finset ι)
    (q : ι → ℕ) (w : ι → ℝ) (a₁ e : ℕ) (contact : ℝ)
    (hq : ∀ i ∈ s, 0 < q i) (he : 0 < e)
    (ha : a₁ = e * ∏ i ∈ s, q i)
    (hw0 : ∀ i ∈ s, 0 ≤ w i)
    (hw : ∀ i ∈ s, w i ≤ 1 / (q i : ℝ))
    (hcontact : contact ≤ ∏ i ∈ s, w i) :
    contact ≤ (e : ℝ) / a₁ := by
  have hprod : (∏ i ∈ s, w i) ≤ ∏ i ∈ s, (1 : ℝ) / q i :=
    Finset.prod_le_prod hw0 hw
  have hqprod : (0 : ℝ) < ∏ i ∈ s, (q i : ℝ) := by
    apply Finset.prod_pos
    intro i hi
    exact_mod_cast hq i hi
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have ha' : (a₁ : ℝ) = (e : ℝ) * ∏ i ∈ s, (q i : ℝ) := by
    exact_mod_cast ha
  calc
    contact ≤ ∏ i ∈ s, w i := hcontact
    _ ≤ ∏ i ∈ s, (1 : ℝ) / q i := hprod
    _ = 1 / ∏ i ∈ s, (q i : ℝ) := by rw [Finset.prod_div_distrib]; simp
    _ = (e : ℝ) / a₁ := by
      rw [ha']
      field_simp [ne_of_gt hqprod, ne_of_gt he']

/-- For squarefree `a₁`, the surviving prime support has product `a₁/e`.
The local weight bounds and product-law bound for the actual contact event
remain inputs. -/
theorem pgl2_cusp_contact_primefactor_bound (a₁ e : ℕ) (contact : ℝ)
    (w : ℕ → ℝ) (hsq : Squarefree a₁) (he : 0 < e) (hed : e ∣ a₁)
    (hw0 : ∀ p ∈ (a₁ / e).primeFactors, 0 ≤ w p)
    (hw : ∀ p ∈ (a₁ / e).primeFactors, w p ≤ 1 / (p : ℝ))
    (hcontact : contact ≤ ∏ p ∈ (a₁ / e).primeFactors, w p) :
    contact ≤ (e : ℝ) / a₁ := by
  apply pgl2_cusp_contact_product_bound (a₁ / e).primeFactors id w a₁ e contact
  · intro p hp
    exact Nat.pos_of_mem_primeFactors hp
  · exact he
  · simp only [id_eq]
    rw [Nat.prod_primeFactors_of_squarefree
      (hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hed))]
    simpa only [mul_comm] using (Nat.div_mul_cancel hed).symm
  · exact hw0
  · exact hw
  · exact hcontact

/-- A prime in the surviving squarefree support cannot divide both coordinates.
This is the precise nonzero-residue input for the finite-field line lemma. -/
theorem pgl2_cusp_surviving_prime_nonzero {a₁ p : ℕ} {x y : ℤ}
    (hsq : Squarefree a₁)
    (hp : p ∈ (a₁ / Nat.gcd (Nat.gcd x.natAbs y.natAbs) a₁).primeFactors) :
    ¬ (p ∣ x.natAbs ∧ p ∣ y.natAbs) := by
  let e := Nat.gcd (Nat.gcd x.natAbs y.natAbs) a₁
  have hed : e ∣ a₁ := Nat.gcd_dvd_right _ _
  have hcop : (a₁ / e).Coprime e :=
    Nat.coprime_of_squarefree_mul (by simpa only [Nat.div_mul_cancel hed] using hsq)
  have hpd : p ∣ a₁ / e := Nat.dvd_of_mem_primeFactors hp
  intro hxy
  have hpa : p ∣ a₁ := hpd.trans (Nat.div_dvd_of_dvd hed)
  have hpe : p ∣ e := Nat.dvd_gcd (Nat.dvd_gcd hxy.1 hxy.2) hpa
  exact (Nat.prime_of_mem_primeFactors hp).ne_one
    (Nat.eq_one_of_dvd_coprimes hcop hpd hpe)

/-- The integer gcd condition gives an actually nonzero vector in `ZMod p`.
The map from this residue vector to a geometric contact line is separate. -/
theorem pgl2_cusp_surviving_residue_nonzero {a₁ p : ℕ} {x y : ℤ}
    (hsq : Squarefree a₁)
    (hp : p ∈ (a₁ / Nat.gcd (Nat.gcd x.natAbs y.natAbs) a₁).primeFactors) :
    (x : ZMod p) ≠ 0 ∨ (y : ZMod p) ≠ 0 := by
  by_contra h
  push_neg at h
  have hdx : p ∣ x.natAbs := by
    simpa using (Int.natAbs_dvd_natAbs.mpr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp h.1))
  have hdy : p ∣ y.natAbs := by
    simpa using (Int.natAbs_dvd_natAbs.mpr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp h.2))
  exact pgl2_cusp_surviving_prime_nonzero hsq hp ⟨hdx, hdy⟩

/-- A surviving prime has affine-line model mass at most `1/p` for the
given integer vector. The conclusion uses the uniform slope model only. -/
theorem pgl2_cusp_surviving_affine_mass_le {a₁ p : ℕ} [Fact p.Prime] {x y : ℤ}
    (hsq : Squarefree a₁)
    (hp : p ∈ (a₁ / Nat.gcd (Nat.gcd x.natAbs y.natAbs) a₁).primeFactors) :
    ((pgl2CuspAffineMatches (x : ZMod p) (y : ZMod p)).card : ℝ) / p ≤
      1 / (p : ℝ) := by
  classical
  by_cases hx : (x : ZMod p) = 0
  · have hy : (y : ZMod p) ≠ 0 :=
      (pgl2_cusp_surviving_residue_nonzero hsq hp).resolve_left (by simp [hx])
    rw [hx, pgl2_cusp_affine_matches_empty hy]
    simp [Nat.pos_of_mem_primeFactors hp]
  · have hx' : (x : ZMod p) ≠ 0 := hx
    simpa only [ZMod.card] using
      (pgl2_cusp_affine_match_mass_le (k := ZMod p) (x := (x : ZMod p))
        (y := (y : ZMod p)) hx')

/-- Integer coefficient pairs for nonzero horizontal and arbitrary vertical short vectors. -/
def pgl2CuspQuotientPairs (q r : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(q : ℤ)) q).erase 0).product (Finset.Icc (-(r : ℤ)) r)

theorem pgl2_cusp_quotient_pairs_card (q r : ℕ) :
    (pgl2CuspQuotientPairs q r).card = (2 * q) * (2 * r + 1) := by
  have hq : (Finset.Icc (-(q : ℤ)) q).card = 2 * q + 1 := by
    rw [Int.card_Icc]
    omega
  have hr : (Finset.Icc (-(r : ℤ)) r).card = 2 * r + 1 := by
    rw [Int.card_Icc]
    omega
  have hz : (0 : ℤ) ∈ Finset.Icc (-(q : ℤ)) q := by simp
  simp [pgl2CuspQuotientPairs, Finset.card_product, Finset.card_erase_of_mem hz, hq, hr]

theorem pgl2_cusp_quotient_pairs_bound (q r : ℕ) (R e a₂ : ℝ)
    (he : 0 < e) (ha₂ : 0 < a₂) (hR : 0 ≤ R)
    (hq : (q : ℝ) * (e * a₂) ≤ R)
    (hr : (r : ℝ) * e ≤ R) (hr1 : 1 ≤ (r : ℝ)) :
    ((pgl2CuspQuotientPairs q r).card : ℝ) ≤ 6 * R ^ 2 / (e ^ 2 * a₂) := by
  have hprod : (q : ℝ) * (e * a₂) * ((r : ℝ) * e) ≤ R * R :=
    mul_le_mul hq hr (by positivity) hR
  have hprod' : (q : ℝ) * r * (e ^ 2 * a₂) ≤ R ^ 2 := by
    nlinarith [hprod]
  have hc : 2 * (q : ℝ) * (2 * r + 1) ≤ 6 * q * r := by
    nlinarith [mul_nonneg (show 0 ≤ (q : ℝ) by positivity) (sub_nonneg.mpr hr1)]
  rw [pgl2_cusp_quotient_pairs_card]
  rw [le_div_iff₀ (mul_pos (sq_pos_of_pos he) ha₂)]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hc (le_of_lt (mul_pos (sq_pos_of_pos he) ha₂))]

theorem pgl2_cusp_quotient_pairs_bound_nat (R e a₂ : ℕ)
    (he : 0 < e) (ha₂ : 0 < a₂) (hR : e * a₂ ≤ R) :
    ((pgl2CuspQuotientPairs (R / (e * a₂)) (R / e)).card : ℝ) ≤
      6 * (R : ℝ) ^ 2 / ((e : ℝ) ^ 2 * a₂) := by
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have ha₂' : (0 : ℝ) < a₂ := by exact_mod_cast ha₂
  have hq : (((R / (e * a₂) : ℕ) : ℝ) * ((e : ℝ) * a₂)) ≤ R := by
    exact_mod_cast Nat.div_mul_le_self R (e * a₂)
  have hr : (((R / e : ℕ) : ℝ) * e) ≤ R := by
    exact_mod_cast Nat.div_mul_le_self R e
  have hemul : e ≤ e * a₂ := by
    simpa using Nat.mul_le_mul_left e (Nat.succ_le_iff.mpr ha₂)
  have heR : e ≤ R := hemul.trans hR
  have hr1 : 1 ≤ ((R / e : ℕ) : ℝ) := by
    exact_mod_cast (Nat.le_div_iff_mul_le he).2 (by simpa using heR)
  exact pgl2_cusp_quotient_pairs_bound _ _ R e a₂ he' ha₂' (by positivity) hq hr hr1

/-- Integer pairs in the square of radius `R`, with nonzero first coordinate and the two divisibility conditions required for one divisor class. -/
def pgl2CuspDivisiblePairs (R e a₂ : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(R : ℤ)) R).product (Finset.Icc (-(R : ℤ)) R)).filter
    (fun v => v.1 ≠ 0 ∧ ((e * a₂ : ℕ) : ℤ) ∣ v.1 ∧ (e : ℤ) ∣ v.2)

/-- Count the actual integer pairs satisfying those divisibilities. The step from a geometric contact class to these divisibilities remains separate. -/
theorem pgl2_cusp_divisible_pairs_bound (R e a₂ : ℕ)
    (he : 0 < e) (ha₂ : 0 < a₂) (hR : e * a₂ ≤ R) :
    ((pgl2CuspDivisiblePairs R e a₂).card : ℝ) ≤
      6 * (R : ℝ) ^ 2 / ((e : ℝ) ^ 2 * a₂) := by
  let m : ℤ := e * a₂
  let f : ℤ × ℤ → ℤ × ℤ := fun v => (v.1 / m, v.2 / e)
  have hcard : (pgl2CuspDivisiblePairs R e a₂).card ≤
      (pgl2CuspQuotientPairs (R / (e * a₂)) (R / e)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro v hv
      have hv' : ((-(R : ℤ) ≤ v.1 ∧ v.1 ≤ R) ∧
          -(R : ℤ) ≤ v.2 ∧ v.2 ≤ R) ∧
          v.1 ≠ 0 ∧ ((e * a₂ : ℕ) : ℤ) ∣ v.1 ∧ (e : ℤ) ∣ v.2 := by
        simpa [pgl2CuspDivisiblePairs] using hv
      obtain ⟨⟨⟨hxlo, hxhi⟩, hylo, hyhi⟩, hxne, hmx, hey⟩ := hv'
      have hx_eq : v.1 = (v.1 / m) * m := (Int.ediv_mul_cancel hmx).symm
      have hy_eq : v.2 = (v.2 / (e : ℤ)) * e := (Int.ediv_mul_cancel hey).symm
      have hxabs : (v.1 / m).natAbs ≤ R / (e * a₂) := by
        have h : (v.1 / m).natAbs * (e * a₂) ≤ R := by
          have habs : v.1.natAbs ≤ R := by omega
          rw [hx_eq, Int.natAbs_mul] at habs
          simpa [m] using habs
        exact (Nat.le_div_iff_mul_le (Nat.mul_pos he ha₂)).2 h
      have hyabs : (v.2 / (e : ℤ)).natAbs ≤ R / e := by
        have h : (v.2 / (e : ℤ)).natAbs * e ≤ R := by
          have habs : v.2.natAbs ≤ R := by omega
          rw [hy_eq, Int.natAbs_mul] at habs
          simpa using habs
        exact (Nat.le_div_iff_mul_le he).2 h
      have hxne' : v.1 / m ≠ 0 := by
        intro h; apply hxne; rw [hx_eq, h]; simp
      have hxl : -((R / (e * a₂) : ℕ) : ℤ) ≤ v.1 / m := by
        have hz : (((v.1 / m).natAbs : ℤ) ≤ R / (e * a₂)) := by exact_mod_cast hxabs
        have hneg := Int.le_natAbs (a := -(v.1 / m))
        simp only [Int.natAbs_neg] at hneg
        omega
      have hxu : v.1 / m ≤ ((R / (e * a₂) : ℕ) : ℤ) := by
        have hz : (((v.1 / m).natAbs : ℤ) ≤ R / (e * a₂)) := by exact_mod_cast hxabs
        exact (Int.le_natAbs).trans hz
      have hyl : -((R / e : ℕ) : ℤ) ≤ v.2 / e := by
        have hz : (((v.2 / e).natAbs : ℤ) ≤ R / e) := by exact_mod_cast hyabs
        have hneg := Int.le_natAbs (a := -(v.2 / e))
        simp only [Int.natAbs_neg] at hneg
        omega
      have hyu : v.2 / e ≤ ((R / e : ℕ) : ℤ) := by
        have hz : (((v.2 / e).natAbs : ℤ) ≤ R / e) := by exact_mod_cast hyabs
        exact (Int.le_natAbs).trans hz
      change f v ∈ ((Finset.Icc (-(R / (e * a₂) : ℕ) : ℤ) (R / (e * a₂) : ℕ)).erase 0).product
        (Finset.Icc (-(R / e : ℕ) : ℤ) (R / e : ℕ))
      apply Finset.mem_product.mpr
      constructor
      · exact Finset.mem_erase.mpr ⟨hxne', Finset.mem_Icc.mpr ⟨hxl, hxu⟩⟩
      · exact Finset.mem_Icc.mpr ⟨hyl, hyu⟩
    · intro v hv w hw h
      have hv' : v.1 ≠ 0 ∧ ((e * a₂ : ℕ) : ℤ) ∣ v.1 ∧ (e : ℤ) ∣ v.2 := by
        simpa [pgl2CuspDivisiblePairs] using (Finset.mem_filter.mp hv).2
      have hw' : w.1 ≠ 0 ∧ ((e * a₂ : ℕ) : ℤ) ∣ w.1 ∧ (e : ℤ) ∣ w.2 := by
        simpa [pgl2CuspDivisiblePairs] using (Finset.mem_filter.mp hw).2
      have hxv : v.1 = (v.1 / m) * m := (Int.ediv_mul_cancel hv'.2.1).symm
      have hxw : w.1 = (w.1 / m) * m := (Int.ediv_mul_cancel hw'.2.1).symm
      have hyv : v.2 = (v.2 / (e : ℤ)) * e := (Int.ediv_mul_cancel hv'.2.2).symm
      have hyw : w.2 = (w.2 / (e : ℤ)) * e := (Int.ediv_mul_cancel hw'.2.2).symm
      cases v with
      | mk vx vy =>
        cases w with
        | mk wx wy =>
          change (vx / m, vy / (e : ℤ)) = (wx / m, wy / (e : ℤ)) at h
          simp only [Prod.mk.injEq] at h
          simp only [Prod.mk.injEq]
          constructor
          · simpa [h.1] using hxv.trans (by rw [h.1]; exact hxw.symm)
          · simpa [h.2] using hyv.trans (by rw [h.2]; exact hyw.symm)
  exact (Nat.cast_le.mpr hcard).trans (pgl2_cusp_quotient_pairs_bound_nat R e a₂ he ha₂ hR)

/-- Below the first positive horizontal multiple, the divisible-vector set is empty. -/
theorem pgl2_cusp_divisible_pairs_empty (R e a₂ : ℕ) (hR : R < e * a₂) :
    pgl2CuspDivisiblePairs R e a₂ = ∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro v hv
  have hv' : ((-(R : ℤ) ≤ v.1 ∧ v.1 ≤ R) ∧
      -(R : ℤ) ≤ v.2 ∧ v.2 ≤ R) ∧
      v.1 ≠ 0 ∧ ((e * a₂ : ℕ) : ℤ) ∣ v.1 ∧ (e : ℤ) ∣ v.2 := by
    simpa [pgl2CuspDivisiblePairs] using hv
  have hsize : v.1.natAbs ≤ R := by omega
  have hdiv : e * a₂ ∣ v.1.natAbs := by
    exact_mod_cast (Int.natAbs_dvd_natAbs.mpr hv'.2.2.1)
  have hpos : 0 < v.1.natAbs := Int.natAbs_pos.mpr hv'.2.1
  exact (not_le_of_gt hR) ((Nat.le_of_dvd hpos hdiv).trans hsize)

/-- The integer-pair bound, including radii below the first multiple. -/
theorem pgl2_cusp_divisible_pairs_bound_all (R e a₂ : ℕ)
    (he : 0 < e) (ha₂ : 0 < a₂) :
    ((pgl2CuspDivisiblePairs R e a₂).card : ℝ) ≤
      6 * (R : ℝ) ^ 2 / ((e : ℝ) ^ 2 * a₂) := by
  by_cases hR : e * a₂ ≤ R
  · exact pgl2_cusp_divisible_pairs_bound R e a₂ he ha₂ hR
  · rw [pgl2_cusp_divisible_pairs_empty R e a₂ (Nat.lt_of_not_ge hR)]
    simp
    positivity

/-- For coprime squarefree norms, the divisor-class condition `e ∣ x` combines with the
vertical-line condition `a₂ ∣ x` to give the exact horizontal modulus `e*a₂`. -/
theorem pgl2_cusp_product_dvd {a₁ a₂ e : ℕ} {x : ℤ}
    (hcop : a₁.Coprime a₂) (he : e ∣ a₁)
    (hex : (e : ℤ) ∣ x) (ha₂x : (a₂ : ℤ) ∣ x) :
    ((e * a₂ : ℕ) : ℤ) ∣ x := by
  simpa only [Nat.cast_mul] using
    (Nat.Coprime.cast (Nat.Coprime.coprime_dvd_left he hcop)).mul_dvd hex ha₂x

/-- Short nonvertical columns of one divisor class in the explicit lattice model. -/
noncomputable def pgl2CuspDivisorCandidates (a₁ a₂ R e : ℕ) (t : ℤ) : Finset (ℤ × ℤ) := by
  classical
  exact ((Finset.Icc (-(R : ℤ)) R).product (Finset.Icc (-(R : ℤ)) R)).filter
    (fun v => v.1 ≠ 0 ∧ Nat.gcd (Nat.gcd v.1.natAbs v.2.natAbs) a₁ = e ∧
      pgl2CuspColumnLattice a₁ a₂ t v)

/-- The manuscript's `O(R²/(e² a₂))` candidate count, for the explicit column lattice
and an enclosing square. The disk is contained in this square. This does not
prove the weight of a contact class or identify the lattice with adelic cosets. -/
theorem pgl2_cusp_model_candidate_count (a₁ a₂ R e : ℕ) (t : ℤ)
    (hcop : a₁.Coprime a₂) (he : 0 < e) (ha₂ : 0 < a₂) :
    ((pgl2CuspDivisorCandidates a₁ a₂ R e t).card : ℝ) ≤
      6 * (R : ℝ) ^ 2 / ((e : ℝ) ^ 2 * a₂) := by
  classical
  have hsubset : pgl2CuspDivisorCandidates a₁ a₂ R e t ⊆
      pgl2CuspDivisiblePairs R e a₂ := by
    intro v hv
    have hv' : v ∈ (Finset.Icc (-(R : ℤ)) R).product (Finset.Icc (-(R : ℤ)) R) ∧
        v.1 ≠ 0 ∧ Nat.gcd (Nat.gcd v.1.natAbs v.2.natAbs) a₁ = e ∧
        pgl2CuspColumnLattice a₁ a₂ t v := by
      simpa [pgl2CuspDivisorCandidates] using hv
    obtain ⟨hbox, hxne, heq, hlattice⟩ := hv'
    have heg : e ∣ Nat.gcd v.1.natAbs v.2.natAbs := by
      rw [← heq]
      exact Nat.gcd_dvd_left _ _
    have hea₁ : e ∣ a₁ := by
      rw [← heq]
      exact Nat.gcd_dvd_right _ _
    have hex : (e : ℤ) ∣ v.1 :=
      Int.natAbs_dvd_natAbs.mp (heg.trans (Nat.gcd_dvd_left _ _))
    have hey : (e : ℤ) ∣ v.2 :=
      Int.natAbs_dvd_natAbs.mp (heg.trans (Nat.gcd_dvd_right _ _))
    have hax : ((e * a₂ : ℕ) : ℤ) ∣ v.1 :=
      pgl2_cusp_product_dvd hcop hea₁ hex hlattice.1
    apply Finset.mem_filter.mpr
    exact ⟨hbox, hxne, hax, hey⟩
  exact (Nat.cast_le.mpr (Finset.card_le_card hsubset)).trans
    (pgl2_cusp_divisible_pairs_bound_all R e a₂ he ha₂)

/-- An integer coordinate inside a real radius lies inside its integer floor. -/
theorem pgl2_cusp_int_abs_le_floor {x : ℤ} {R : ℝ} (hR : 0 ≤ R)
    (hx : |(x : ℝ)| ≤ R) : x.natAbs ≤ Nat.floor R := by
  apply (Nat.le_floor_iff hR).2
  simpa only [Int.cast_natAbs, Int.cast_abs] using hx

/-- Every model lattice vector in the Euclidean disk belongs to the integer-square candidate set at floor radius. -/
theorem pgl2_cusp_disk_mem_candidates (a₁ a₂ e : ℕ) (t : ℤ)
    {R : ℝ} (hR : 0 ≤ R) {v : ℤ × ℤ}
    (hnorm : (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2 ≤ R ^ 2)
    (hx : v.1 ≠ 0) (he : Nat.gcd (Nat.gcd v.1.natAbs v.2.natAbs) a₁ = e)
    (hlattice : pgl2CuspColumnLattice a₁ a₂ t v) :
    v ∈ pgl2CuspDivisorCandidates a₁ a₂ (Nat.floor R) e t := by
  have hx2 : (v.1 : ℝ) ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg (v.2 : ℝ)]
  have hy2 : (v.2 : ℝ) ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg (v.1 : ℝ)]
  have hxabs : |(v.1 : ℝ)| ≤ R := by nlinarith [sq_abs (v.1 : ℝ), abs_nonneg (v.1 : ℝ)]
  have hyabs : |(v.2 : ℝ)| ≤ R := by nlinarith [sq_abs (v.2 : ℝ), abs_nonneg (v.2 : ℝ)]
  have hxf := pgl2_cusp_int_abs_le_floor hR hxabs
  have hyf := pgl2_cusp_int_abs_le_floor hR hyabs
  have hxlo : -((Nat.floor R : ℕ) : ℤ) ≤ v.1 := by
    have hz : (v.1.natAbs : ℤ) ≤ Nat.floor R := by exact_mod_cast hxf
    have hneg := Int.le_natAbs (a := -v.1)
    simp only [Int.natAbs_neg] at hneg
    omega
  have hxhi : v.1 ≤ ((Nat.floor R : ℕ) : ℤ) := by
    have hz : (v.1.natAbs : ℤ) ≤ Nat.floor R := by exact_mod_cast hxf
    exact (Int.le_natAbs).trans hz
  have hylo : -((Nat.floor R : ℕ) : ℤ) ≤ v.2 := by
    have hz : (v.2.natAbs : ℤ) ≤ Nat.floor R := by exact_mod_cast hyf
    have hneg := Int.le_natAbs (a := -v.2)
    simp only [Int.natAbs_neg] at hneg
    omega
  have hyhi : v.2 ≤ ((Nat.floor R : ℕ) : ℤ) := by
    have hz : (v.2.natAbs : ℤ) ≤ Nat.floor R := by exact_mod_cast hyf
    exact (Int.le_natAbs).trans hz
  simp [pgl2CuspDivisorCandidates, hx, he, hlattice, hxlo, hxhi, hylo, hyhi]

/-- The model candidate count at a nonnegative real disk radius, with the same constant 6. -/
theorem pgl2_cusp_model_candidate_count_real (a₁ a₂ e : ℕ) (t : ℤ)
    (R : ℝ) (hR : 0 ≤ R) (hcop : a₁.Coprime a₂)
    (he : 0 < e) (ha₂ : 0 < a₂) :
    ((pgl2CuspDivisorCandidates a₁ a₂ (Nat.floor R) e t).card : ℝ) ≤
      6 * R ^ 2 / ((e : ℝ) ^ 2 * a₂) := by
  have hfloor : ((Nat.floor R : ℕ) : ℝ) ≤ R := Nat.floor_le hR
  have hsq : (((Nat.floor R : ℕ) : ℝ)) ^ 2 ≤ R ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.floor R)]
  calc
    _ ≤ 6 * ((Nat.floor R : ℕ) : ℝ) ^ 2 / ((e : ℝ) ^ 2 * a₂) :=
      pgl2_cusp_model_candidate_count a₁ a₂ (Nat.floor R) e t hcop he ha₂
    _ ≤ 6 * R ^ 2 / ((e : ℝ) ^ 2 * a₂) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith

/-- The divisibility superset has the same bound at every nonnegative real radius. -/
theorem pgl2_cusp_divisible_pairs_bound_real (a₂ e : ℕ) (R : ℝ)
    (hR : 0 ≤ R) (he : 0 < e) (ha₂ : 0 < a₂) :
    ((pgl2CuspDivisiblePairs (Nat.floor R) e a₂).card : ℝ) ≤
      6 * R ^ 2 / ((e : ℝ) ^ 2 * a₂) := by
  have hfloor : ((Nat.floor R : ℕ) : ℝ) ≤ R := Nat.floor_le hR
  have hsq : (((Nat.floor R : ℕ) : ℝ)) ^ 2 ≤ R ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.floor R)]
  calc
    _ ≤ 6 * ((Nat.floor R : ℕ) : ℝ) ^ 2 / ((e : ℝ) ^ 2 * a₂) :=
      pgl2_cusp_divisible_pairs_bound_all (Nat.floor R) e a₂ he ha₂
    _ ≤ 6 * R ^ 2 / ((e : ℝ) ^ 2 * a₂) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith

/-- The divisor-class union bound is the uniform quantitative core of the
short-vector argument. `count e` and `contact e` are the candidate count and
unshrunk probability for vectors with `gcd(x,y,a₁)=e`. The hypotheses are
exactly the two bounds that the integer lattice and contact law must supply.
The set `divisors` can be instantiated by the positive divisors of `a₁`. -/
theorem pgl2_cusp_divisor_union_bound
    (a₁ a₂ R u : ℝ) (divisors : Finset ℕ)
    (count contact : ℕ → ℝ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hR : R ^ 2 = u ^ 2 * (a₁ * a₂))
    (he : ∀ e ∈ divisors, 0 < e)
    (hcount : ∀ e ∈ divisors, count e ≤ 6 * R ^ 2 / ((e : ℝ) ^ 2 * a₂))
    (hcontact : ∀ e ∈ divisors, contact e ≤ (e : ℝ) / a₁)
    (hcontact_nonneg : ∀ e ∈ divisors, 0 ≤ contact e) :
    ∑ e ∈ divisors, count e * contact e ≤
      6 * u ^ 2 * ∑ e ∈ divisors, (1 / (e : ℝ)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e he_mem
  have he_pos : (0 : ℝ) < e := by exact_mod_cast he e he_mem
  have he_sq : 0 < (e : ℝ) ^ 2 * a₂ := mul_pos (sq_pos_of_pos he_pos) ha₂
  have h1 := mul_le_mul_of_nonneg_right (hcount e he_mem) (hcontact_nonneg e he_mem)
  have hcoef : 0 ≤ 6 * R ^ 2 / ((e : ℝ) ^ 2 * a₂) := by positivity
  have h2 := mul_le_mul_of_nonneg_left (hcontact e he_mem) hcoef
  calc
    count e * contact e ≤
        (6 * R ^ 2 / ((e : ℝ) ^ 2 * a₂)) * contact e := h1
    _ ≤ (6 * R ^ 2 / ((e : ℝ) ^ 2 * a₂)) * ((e : ℝ) / a₁) := h2
    _ = 6 * u ^ 2 * (1 / (e : ℝ)) := by
      rw [hR]
      field_simp
      ring

/-- The harmonic estimate gives the explicit logarithmic divisor-sum bound
used in the short-vector argument.
This includes the endpoint `a₂ = 1`, since the bound depends only on `a₁`. -/
theorem pgl2_cusp_divisor_reciprocal_le (a₁ : ℕ) :
    (∑ e ∈ a₁.divisors, (1 : ℝ) / e) ≤ 1 + Real.log a₁ := by
  have hsubset : a₁.divisors ⊆ Finset.Icc 1 a₁ := by
    intro e he
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors he, Nat.divisor_le he⟩
  calc
    (∑ e ∈ a₁.divisors, (1 : ℝ) / e) ≤
        ∑ e ∈ Finset.Icc 1 a₁, (1 : ℝ) / e := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
          intro e _ _
          positivity
    _ = (harmonic a₁ : ℝ) := by
      simp [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
        one_div]
    _ ≤ 1 + Real.log a₁ := harmonic_le_one_add_log a₁

/-- Specialize the divisor-class union bound to the actual positive divisors
of `a₁`. The geometric candidate-count and contact-law bounds are still
premises, but the divisor aggregation now has an explicit logarithmic loss. -/
theorem pgl2_cusp_divisor_sum_log_bound
    (a₁ a₂ : ℕ) (R u : ℝ) (count contact : ℕ → ℝ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hR : R ^ 2 = u ^ 2 * ((a₁ : ℝ) * a₂))
    (hcount : ∀ e ∈ a₁.divisors,
      count e ≤ 6 * R ^ 2 / ((e : ℝ) ^ 2 * a₂))
    (hcontact : ∀ e ∈ a₁.divisors, contact e ≤ (e : ℝ) / a₁)
    (hcontact_nonneg : ∀ e ∈ a₁.divisors, 0 ≤ contact e) :
    ∑ e ∈ a₁.divisors, count e * contact e ≤
      6 * u ^ 2 * (1 + Real.log a₁) := by
  calc
    _ ≤ 6 * u ^ 2 * ∑ e ∈ a₁.divisors, (1 / (e : ℝ)) :=
      pgl2_cusp_divisor_union_bound a₁ a₂ R u a₁.divisors count contact
        (by exact_mod_cast ha₁) (by exact_mod_cast ha₂) hR
        (fun e he ↦ Nat.pos_of_mem_divisors he) hcount hcontact hcontact_nonneg
    _ ≤ 6 * u ^ 2 * (1 + Real.log a₁) :=
      mul_le_mul_of_nonneg_left (pgl2_cusp_divisor_reciprocal_le a₁) (by positivity)

/-- The logarithmic union reduction with the integer candidate count discharged.
`contact e ≤ e/a₁` is still a separate normalized local probability input. -/
theorem pgl2_cusp_counted_divisor_sum_log_bound
    (a₁ a₂ : ℕ) (R u : ℝ) (contact : ℕ → ℝ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hRpos : 0 ≤ R)
    (hR : R ^ 2 = u ^ 2 * ((a₁ : ℝ) * a₂))
    (hcontact : ∀ e ∈ a₁.divisors, contact e ≤ (e : ℝ) / a₁)
    (hcontact_nonneg : ∀ e ∈ a₁.divisors, 0 ≤ contact e) :
    ∑ e ∈ a₁.divisors,
      ((pgl2CuspDivisiblePairs (Nat.floor R) e a₂).card : ℝ) * contact e ≤
        6 * u ^ 2 * (1 + Real.log a₁) := by
  apply pgl2_cusp_divisor_sum_log_bound a₁ a₂ R u
    (fun e => ((pgl2CuspDivisiblePairs (Nat.floor R) e a₂).card : ℝ)) contact
    ha₁ ha₂ hR
  · intro e he
    exact pgl2_cusp_divisible_pairs_bound_real a₂ e R hRpos
      (Nat.pos_of_mem_divisors he) ha₂
  · exact hcontact
  · exact hcontact_nonneg

/-- A polynomial box bound on the first norm makes the logarithmic divisor
loss uniformly smaller than any prescribed power of the box scale. The
geometric admissible-box argument must still supply that polynomial bound. -/
theorem pgl2_cusp_log_loss_uniform (C N η : ℝ) (hC : 0 < C)
    (hN : 0 ≤ N) (hη : 0 < η) :
    ∀ᶠ B : ℝ in Filter.atTop, ∀ a₁ : ℕ, 0 < a₁ →
      (a₁ : ℝ) ≤ C * B ^ N → 1 + Real.log (a₁ : ℝ) ≤ B ^ η := by
  let δ : ℝ := 1 / (2 * (N + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [(isLittleO_log_rpow_atTop hη).bound hδ,
    (tendsto_rpow_atTop hη).eventually (Filter.eventually_ge_atTop (2 * (1 + Real.log C))),
    Filter.eventually_gt_atTop (1 : ℝ)] with B hlog hconst hB
  intro a₁ ha₁ hbox
  have hBpos : 0 < B := zero_lt_one.trans hB
  have hBlog : 0 ≤ Real.log B := (Real.log_pos hB).le
  rw [Real.norm_of_nonneg hBlog, Real.norm_of_nonneg (Real.rpow_nonneg hBpos.le _)] at hlog
  have hδeq : 2 * (N + 1) * δ = 1 := by
    dsimp [δ]
    field_simp
  have hsmall : 2 * (N + 1) * Real.log B ≤ B ^ η := by
    have h := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * (N + 1) by positivity)
    nlinarith [hδeq]
  have ha₁pos : (0 : ℝ) < a₁ := by exact_mod_cast ha₁
  have hBpow : 0 < B ^ N := Real.rpow_pos_of_pos hBpos _
  have hlogbox := Real.log_le_log ha₁pos hbox
  rw [Real.log_mul hC.ne' hBpow.ne', Real.log_rpow hBpos N] at hlogbox
  nlinarith

/-- The counted nonvertical square superset has a uniform subpower loss
across every norm pair in a polynomially bounded box. The normalized
contact law and the box bound remain explicit inputs. -/
theorem pgl2_cusp_counted_divisor_uniform (C N η : ℝ)
    (hC : 0 < C) (hN : 0 ≤ N) (hη : 0 < η) :
    ∀ᶠ B : ℝ in Filter.atTop, ∀ (a₁ a₂ : ℕ) (R u : ℝ) (contact : ℕ → ℝ),
      0 < a₁ → 0 < a₂ → 0 ≤ R →
      R ^ 2 = u ^ 2 * ((a₁ : ℝ) * a₂) →
      (a₁ : ℝ) ≤ C * B ^ N →
      (∀ e ∈ a₁.divisors, contact e ≤ (e : ℝ) / a₁) →
      (∀ e ∈ a₁.divisors, 0 ≤ contact e) →
      ∑ e ∈ a₁.divisors,
        ((pgl2CuspDivisiblePairs (Nat.floor R) e a₂).card : ℝ) * contact e ≤
          6 * u ^ 2 * B ^ η := by
  filter_upwards [pgl2_cusp_log_loss_uniform C N η hC hN hη] with B hB
  intro a₁ a₂ R u contact ha₁ ha₂ hRpos hR hbox hcontact hcontact_nonneg
  calc
    _ ≤ 6 * u ^ 2 * (1 + Real.log a₁) :=
      pgl2_cusp_counted_divisor_sum_log_bound a₁ a₂ R u contact
        ha₁ ha₂ hRpos hR hcontact hcontact_nonneg
    _ ≤ 6 * u ^ 2 * B ^ η :=
      mul_le_mul_of_nonneg_left (hB a₁ ha₁ hbox) (by positivity)

/-- On any fixed contact fiber, a uniform adjoint-minimum comparison makes
the deep-cusp event a subset of the short-column-vector event. The frame
comparison itself is a geometric premise `hframe`; it is not obtained from
the index computation or the conditional line law. -/
theorem pgl2_cusp_depth_tail_of_short_tail
    {Ω : Type*} (states : Finset Ω) (weight depth : Ω → ℝ)
    (short : Ω → Prop) [DecidablePred short] (B ε u C δ : ℝ)
    (hweight : ∀ s ∈ states, 0 ≤ weight s)
    (hframe : ∀ s ∈ states, ¬ short s →
      depth s ≤ 2 * Real.log (1 / u) + C)
    (hthreshold : 2 * Real.log (1 / u) + C ≤ ε * Real.log B)
    (hshort : ∑ s ∈ states, (if short s then weight s else 0) ≤ δ) :
    ∑ s ∈ states, (if ε * Real.log B < depth s then weight s else 0) ≤ δ := by
  classical
  refine (Finset.sum_le_sum ?_).trans hshort
  intro s hs
  by_cases hd : ε * Real.log B < depth s
  · have hmem : short s := by
      by_cases hs' : short s
      · exact hs'
      · have hb := hframe s hs hs'
        linarith
    simp [hd, hmem]
  · by_cases hs' : short s <;> simp [hd, hs', hweight s hs]

/-- An explicit threshold check: the loss `C` is absorbed once the box scale
is large enough. The intended choice `u=B^(-ε/4)` satisfies `hlog`. -/
theorem pgl2_cusp_threshold
    {B ε u C : ℝ} (hlog : Real.log (1 / u) ≤ ε / 4 * Real.log B)
    (hlarge : 2 * C ≤ ε * Real.log B) :
    2 * Real.log (1 / u) + C ≤ ε * Real.log B := by
  linarith

end Manin
