import Manin.UnitaryDyadicOrbitSpan
import Manin.UnitaryDyadicOrbitConjugation
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! Provisional A204, §29 (v1 lines 6860–6867). A spanning orbit in a
finite-dimensional vector space contains a basis of at most its dimension,
and each vector is a sum of at most that many scalar orbit vectors. The
word estimate for each scalar orbit vector and the additive congruence
kernel map are supplied separately. -/

namespace Manin

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Extract a basis-sized finite subset from an orbit spanning the whole
vector space. -/
theorem unitary_orbit_basis_finset (orbit : Set V)
    (hspan : Submodule.span F orbit = ⊤) :
    ∃ T : Finset V, (T : Set V) ⊆ orbit ∧ T.card = Module.finrank F V ∧
      Submodule.span F (T : Set V) = ⊤ ∧ LinearIndepOn F id (T : Set V) := by
  classical
  obtain ⟨T, hT, hcard, hspanT, hind⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn F orbit
  refine ⟨T, hT, ?_, ?_, hind⟩
  · rw [hspan, finrank_top] at hcard
    exact hcard
  · simpa [hspan] using hspanT

/-- Every vector admits an expansion supported on at most `finrank F V`
orbit vectors. The coefficients are kept as a finitely supported function
for later multiplication of the corresponding kernel words. -/
theorem unitary_orbit_sparse_expansion (orbit : Set V)
    (hspan : Submodule.span F orbit = ⊤) (v : V) :
    ∃ c : V →₀ F, c.support.card ≤ Module.finrank F V ∧
      (c.support : Set V) ⊆ orbit ∧
      c.sum (fun w a ↦ a • w) = v := by
  have hv : v ∈ Submodule.span F orbit := by rw [hspan]; trivial
  obtain ⟨c, hcard, hsupport, hsum⟩ :=
    (Submodule.mem_span_set_iff_exists_finsupp_le_finrank).mp hv
  refine ⟨c, ?_, hsupport, hsum⟩
  rw [hspan, finrank_top] at hcard
  exact hcard

/-- Additive kernel realization turns the sparse orbit expansion into a
multiplicative word of length at most dimension times the uniform scalar
orbit word length. -/
theorem unitary_orbit_word_bound {E : Type*} [Group E]
    (S : Set E) (B : ℕ) (orbit : Set V)
    (hspan : Submodule.span F orbit = ⊤)
    (κ : V → E) (hκ0 : κ 0 = 1)
    (hκadd : ∀ x y, κ (x + y) = κ x * κ y)
    (hscalar : ∀ w ∈ orbit, ∀ t : F,
      UnitaryBoundedMulWord S B (κ (t • w)))
    (v : V) :
    UnitaryBoundedMulWord S (Module.finrank F V * B) (κ v) := by
  classical
  have hmono {m n : ℕ} {x : E} (h : UnitaryBoundedMulWord S m x)
      (hmn : m ≤ n) : UnitaryBoundedMulWord S n x := by
    obtain ⟨l, hl, hSl, hprod⟩ := h
    exact ⟨l, hl.trans hmn, hSl, hprod⟩
  have hfinite (T : Finset V) (f : V → F) (hT : (T : Set V) ⊆ orbit) :
      UnitaryBoundedMulWord S (T.card * B)
        (κ (∑ w ∈ T, f w • w)) := by
    induction T using Finset.induction with
    | empty =>
      simp [UnitaryBoundedMulWord, hκ0]
    | @insert w T hw ih =>
      have hworbit : w ∈ orbit := hT (Finset.mem_insert_self w T)
      have hT' : (T : Set V) ⊆ orbit := by
        intro x hx
        exact hT (Finset.mem_insert_of_mem hx)
      have h := unitary_bounded_mul_word_mul S
        (hscalar w hworbit (f w)) (ih hT')
      convert h using 1
      · simp [Finset.card_insert_of_not_mem hw, add_mul]
        omega
      · simp [Finset.sum_insert hw, hκadd]
  obtain ⟨c, hc, hsupport, hsum⟩ := unitary_orbit_sparse_expansion orbit hspan v
  have h := hfinite c.support (fun w ↦ c w) hsupport
  rw [Finsupp.sum] at hsum
  rw [hsum] at h
  exact hmono h (Nat.mul_le_mul_right B hc)

/-- A base root-line word, bounded lifts of the orbit action, and a
spanning orbit give one uniform word bound for the entire additive
kernel. The geometric root actions and their congruence lifts are inputs. -/
theorem unitary_orbit_lift_word_bound {E H : Type*} [Group E]
    (S : Set E) (B L : ℕ) (κ : V → E) (v₀ : V)
    (action : H → V →ₗ[F] V) (lift : H → E)
    (hspan : Submodule.span F (Set.range fun h : H ↦ action h v₀) = ⊤)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hbase : ∀ t : F, UnitaryBoundedMulWord S B (κ (t • v₀)))
    (hlift : ∀ h : H, UnitaryBoundedMulWord S L (lift h))
    (hconj : ∀ (h : H) (v : V),
      lift h * κ v * (lift h)⁻¹ = κ (action h v))
    (hκ0 : κ 0 = 1) (hκadd : ∀ x y, κ (x + y) = κ x * κ y)
    (v : V) :
    UnitaryBoundedMulWord S (Module.finrank F V * (B + 2 * L)) (κ v) := by
  apply unitary_orbit_word_bound S (B + 2 * L)
    (Set.range fun h : H ↦ action h v₀) hspan κ hκ0 hκadd ?_ v
  intro w hw t
  obtain ⟨h, rfl⟩ := hw
  exact unitary_orbit_conjugation_word S B L κ v₀ action lift
    hsym hbase hlift hconj h t

end Manin
