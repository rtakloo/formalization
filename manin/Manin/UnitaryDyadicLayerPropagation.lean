import Manin.UnitaryDyadicOrbitConjugation
import Manin.UnitaryDyadicBracketWidth
import Mathlib.Algebra.Lie.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-! Provisional A205, §29 (v1 lines 6867–6871). Abstract propagation of
bounded words through a finite congruence filtration. The quotient maps,
commutator-to-bracket identity, perfectness and the actual matrix layers
are independent inputs. No additive section is chosen. -/

namespace Manin

variable {E : Type*} [Group E]

/-- Reverse the inverses in a symmetric source word. -/
theorem unitary_layer_word_inv (S : Set E) (B : ℕ)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {x : E}
    (hx : UnitaryBoundedMulWord S B x) :
    UnitaryBoundedMulWord S B x⁻¹ := by
  obtain ⟨w, hw, hSw, hprod⟩ := hx
  refine ⟨(w.map fun s ↦ s⁻¹).reverse, ?_, ?_, ?_⟩
  · simpa using hw
  · intro s hs
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
    exact hsym z (hSw z hz)
  · rw [← List.prod_inv_reverse, hprod]

/-- A commutator of words of lengths `B₁` and `B₂` has length at most
`2(B₁+B₂)`. The group need not be commutative. -/
theorem unitary_layer_commutator_word (S : Set E) (B₁ B₂ : ℕ)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {x y : E}
    (hx : UnitaryBoundedMulWord S B₁ x)
    (hy : UnitaryBoundedMulWord S B₂ y) :
    UnitaryBoundedMulWord S (2 * (B₁ + B₂))
      (x * y * x⁻¹ * y⁻¹) := by
  have hxy := unitary_bounded_mul_word_mul S hx hy
  have hix := unitary_layer_word_inv S B₁ hsym hx
  have hiy := unitary_layer_word_inv S B₂ hsym hy
  have h := unitary_bounded_mul_word_mul S
    (unitary_bounded_mul_word_mul S hxy hix) hiy
  convert h using 1
  · omega

/-- One layer of bounded-word propagation. A bracket decomposition with at
most `d` terms is converted into actual commutators of representatives in
the first and current layers. The next quotient is filled without a
section, and its word bound is `2d(B₁+Bₖ)`. -/
theorem unitary_layer_step
    {F V : Type*} [Field F] [LieRing V] [LieAlgebra F V]
    (S : Set E) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (d B₁ Bₖ : ℕ)
    (K₁ Kₖ Knext : Subgroup E) (π₁ πₖ πnext : E → V)
    (hfirst : ∀ v : V, ∃ x ∈ K₁,
      π₁ x = v ∧ UnitaryBoundedMulWord S B₁ x)
    (hcurrent : ∀ v : V, ∃ y ∈ Kₖ,
      πₖ y = v ∧ UnitaryBoundedMulWord S Bₖ y)
    (hcomm : ∀ x ∈ K₁, ∀ y ∈ Kₖ,
      x * y * x⁻¹ * y⁻¹ ∈ Knext ∧
      πnext (x * y * x⁻¹ * y⁻¹) = ⁅π₁ x, πₖ y⁆)
    (hπone : πnext 1 = 0)
    (hπmul : ∀ x ∈ Knext, ∀ y ∈ Knext,
      πnext (x * y) = πnext x + πnext y)
    (hwidth : ∀ z : V, ∃ l : List (V × V), l.length ≤ d ∧
      (l.map fun p ↦ ⁅p.1, p.2⁆).sum = z) :
    ∀ z : V, ∃ u ∈ Knext, πnext u = z ∧
      UnitaryBoundedMulWord S (2 * d * (B₁ + Bₖ)) u := by
  have hmono {m n : ℕ} {x : E} (h : UnitaryBoundedMulWord S m x)
      (hmn : m ≤ n) : UnitaryBoundedMulWord S n x := by
    obtain ⟨w, hw, hSw, hprod⟩ := h
    exact ⟨w, hw.trans hmn, hSw, hprod⟩
  have hlist (l : List (V × V)) : ∃ u ∈ Knext,
      πnext u = (l.map fun p ↦ ⁅p.1, p.2⁆).sum ∧
      UnitaryBoundedMulWord S (l.length * (2 * (B₁ + Bₖ))) u := by
    induction l with
    | nil =>
      refine ⟨1, Knext.one_mem, ?_, ?_⟩
      · simpa using hπone
      · simp [UnitaryBoundedMulWord]
    | cons p ps ih =>
      obtain ⟨x, hx, hπx, hxword⟩ := hfirst p.1
      obtain ⟨y, hy, hπy, hyword⟩ := hcurrent p.2
      let c := x * y * x⁻¹ * y⁻¹
      obtain ⟨hc, hπc⟩ := hcomm x hx y hy
      obtain ⟨u, hu, hπu, huword⟩ := ih
      have hcword : UnitaryBoundedMulWord S (2 * (B₁ + Bₖ)) c :=
        unitary_layer_commutator_word S B₁ Bₖ hsym hxword hyword
      refine ⟨c * u, Knext.mul_mem hc hu, ?_, ?_⟩
      · rw [hπmul c hc u hu, hπc, hπx, hπy, hπu]
        rfl
      · have h := unitary_bounded_mul_word_mul S hcword huword
        convert h using 1
        · simp [List.length_cons]
          ring
  intro z
  obtain ⟨l, hl, hsum⟩ := hwidth z
  obtain ⟨u, hu, hπu, huword⟩ := hlist l
  refine ⟨u, hu, ?_, ?_⟩
  · exact hπu.trans hsum
  · apply hmono huword
    nlinarith

/-- The sum of the successive layer budgets, written recursively to
match correction by the first quotient and then the tail filtration. -/
def unitaryLayerBudget (B : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => B 0 + unitaryLayerBudget (fun k ↦ B (k + 1)) n

theorem unitaryLayerBudget_eq_sum_range (B : ℕ → ℕ) (N : ℕ) :
    unitaryLayerBudget B N = ∑ k ∈ Finset.range N, B k := by
  induction N generalizing B with
  | zero => simp [unitaryLayerBudget]
  | succ N ih =>
    rw [unitaryLayerBudget, Finset.sum_range_succ', ih]
    omega

/-- Recursive word budget supplied by the commutator step. -/
def unitaryLayerBound (d B₁ : ℕ) : ℕ → ℕ
  | 0 => B₁
  | k + 1 => 2 * d * (B₁ + unitaryLayerBound d B₁ k)

/-- Propagate the first-layer representative bound through the finite
range `k < N`. Each needed commutator law is supplied for its own adjacent
layers; the congruence subgroup realization remains open. -/
theorem unitary_all_layer_representatives
    {F V : Type*} [Field F] [LieRing V] [LieAlgebra F V]
    (S : Set E) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (d B₁ N : ℕ) (K : ℕ → Subgroup E) (π : ℕ → E → V)
    (hfirst : ∀ v : V, ∃ x ∈ K 0,
      π 0 x = v ∧ UnitaryBoundedMulWord S B₁ x)
    (hcomm : ∀ k, k + 1 < N → ∀ x ∈ K 0, ∀ y ∈ K k,
      x * y * x⁻¹ * y⁻¹ ∈ K (k + 1) ∧
      π (k + 1) (x * y * x⁻¹ * y⁻¹) = ⁅π 0 x, π k y⁆)
    (hπone : ∀ k < N, π k 1 = 0)
    (hπmul : ∀ k < N, ∀ x ∈ K k, ∀ y ∈ K k,
      π k (x * y) = π k x + π k y)
    (hwidth : ∀ z : V, ∃ l : List (V × V), l.length ≤ d ∧
      (l.map fun p ↦ ⁅p.1, p.2⁆).sum = z) :
    ∀ k < N, ∀ z, ∃ u ∈ K k, π k u = z ∧
      UnitaryBoundedMulWord S (unitaryLayerBound d B₁ k) u := by
  intro k
  induction k with
  | zero => intro hk; exact hfirst
  | succ k ih =>
    intro hk
    intro z
    exact unitary_layer_step (F := F) (V := V) S hsym d B₁ (unitaryLayerBound d B₁ k)
      (K 0) (K k) (K (k + 1)) (π 0) (π k) (π (k + 1))
      hfirst (ih (by omega)) (hcomm k (by omega))
      (hπone (k + 1) hk) (hπmul (k + 1) hk) hwidth z

/-- Correct a kernel element one quotient at a time. Every step uses a
representative of its current quotient class; subtracting that class
places the residual in the next subgroup. The terminal subgroup is one.
No lift or section is chosen coherently across elements. -/
theorem unitary_layer_correction {V : Type*} [AddCommGroup V]
    (S : Set E) (B : ℕ → ℕ)
    (K : ℕ → Subgroup E) (π : ℕ → E → V) (N : ℕ)
    (hterminal : K N = ⊥)
    (hπone : ∀ k < N, π k 1 = 0)
    (hπmul : ∀ k < N, ∀ x ∈ K k, ∀ y ∈ K k,
      π k (x * y) = π k x + π k y)
    (hkernel : ∀ k < N, ∀ x ∈ K k,
      π k x = 0 ↔ x ∈ K (k + 1))
    (hrep : ∀ k < N, ∀ v : V, ∃ x ∈ K k,
      π k x = v ∧ UnitaryBoundedMulWord S (B k) x)
    (g : E) (hg : g ∈ K 0) :
    UnitaryBoundedMulWord S (unitaryLayerBudget B N) g := by
  induction N generalizing B K π g with
  | zero =>
    have hgone : g = 1 := by
      rw [hterminal] at hg
      simpa using hg
    subst g
    exact ⟨[], by simp [unitaryLayerBudget], by simp, by simp⟩
  | succ N ih =>
    obtain ⟨x, hx, hπx, hxword⟩ := hrep 0 (by omega) (π 0 g)
    have hxinv : x⁻¹ ∈ K 0 := (K 0).inv_mem hx
    have hresK : x⁻¹ * g ∈ K 0 := (K 0).mul_mem hxinv hg
    have hπinv : π 0 x⁻¹ = -(π 0 x) := by
      have h := hπmul 0 (by omega) x hx x⁻¹ hxinv
      rw [mul_inv_cancel, hπone 0 (by omega)] at h
      exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h.symm)
    have hπres : π 0 (x⁻¹ * g) = 0 := by
      rw [hπmul 0 (by omega) x⁻¹ hxinv g hg, hπinv, hπx]
      simp
    have hres : x⁻¹ * g ∈ K 1 :=
      (hkernel 0 (by omega) (x⁻¹ * g) hresK).mp hπres
    have htail : UnitaryBoundedMulWord S
        (unitaryLayerBudget (fun k ↦ B (k + 1)) N) (x⁻¹ * g) := by
      apply ih (B := fun k ↦ B (k + 1))
        (K := fun k ↦ K (k + 1)) (π := fun k ↦ π (k + 1))
      · simpa [Nat.succ_eq_add_one] using hterminal
      · intro k hk
        exact hπone (k + 1) (by omega)
      · intro k hk a ha b hb
        exact hπmul (k + 1) (by omega) a ha b hb
      · intro k hk a ha
        exact hkernel (k + 1) (by omega) a ha
      · intro k hk v
        exact hrep (k + 1) (by omega) v
      · exact hres
    have hword := unitary_bounded_mul_word_mul S hxword htail
    have hg_eq : x * (x⁻¹ * g) = g := by group
    rw [← hg_eq]
    simpa [unitaryLayerBudget] using hword

/-- The complete conditional finite-filtration bound. All quotient and
matrix commutator laws remain application inputs; bracket width is the
finite-dimensional consequence of perfectness supplied separately. -/
theorem unitary_all_layer_word_bound
    {F V : Type*} [Field F] [LieRing V] [LieAlgebra F V]
    (S : Set E) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (d B₁ N : ℕ) (K : ℕ → Subgroup E) (π : ℕ → E → V)
    (hfirst : ∀ v : V, ∃ x ∈ K 0,
      π 0 x = v ∧ UnitaryBoundedMulWord S B₁ x)
    (hcomm : ∀ k, k + 1 < N → ∀ x ∈ K 0, ∀ y ∈ K k,
      x * y * x⁻¹ * y⁻¹ ∈ K (k + 1) ∧
      π (k + 1) (x * y * x⁻¹ * y⁻¹) = ⁅π 0 x, π k y⁆)
    (hπone : ∀ k < N, π k 1 = 0)
    (hπmul : ∀ k < N, ∀ x ∈ K k, ∀ y ∈ K k,
      π k (x * y) = π k x + π k y)
    (hkernel : ∀ k < N, ∀ x ∈ K k,
      π k x = 0 ↔ x ∈ K (k + 1))
    (hterminal : K N = ⊥)
    (hwidth : ∀ z : V, ∃ l : List (V × V), l.length ≤ d ∧
      (l.map fun p ↦ ⁅p.1, p.2⁆).sum = z)
    (g : E) (hg : g ∈ K 0) :
    UnitaryBoundedMulWord S
      (∑ k ∈ Finset.range N, unitaryLayerBound d B₁ k) g := by
  have hrep := unitary_all_layer_representatives (F := F) (V := V) S hsym d B₁ N K π
    hfirst hcomm hπone hπmul hwidth
  have h := unitary_layer_correction S (unitaryLayerBound d B₁) K π N
    hterminal hπone hπmul hkernel hrep g hg
  rwa [unitaryLayerBudget_eq_sum_range] at h

/-- The source-shaped finite-filtration conclusion. Finite dimensionality
and bracket-span perfectness supply the `d`-term bracket decomposition;
the first-layer words and the actual matrix quotient laws remain inputs. -/
theorem unitary_all_layer_word_bound_of_perfect
    {F V : Type*} [Field F] [LieRing V] [LieAlgebra F V]
    [Module.Finite F V]
    (S : Set E) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (B₁ N : ℕ) (K : ℕ → Subgroup E) (π : ℕ → E → V)
    (hfirst : ∀ v : V, ∃ x ∈ K 0,
      π 0 x = v ∧ UnitaryBoundedMulWord S B₁ x)
    (hcomm : ∀ k, k + 1 < N → ∀ x ∈ K 0, ∀ y ∈ K k,
      x * y * x⁻¹ * y⁻¹ ∈ K (k + 1) ∧
      π (k + 1) (x * y * x⁻¹ * y⁻¹) = ⁅π 0 x, π k y⁆)
    (hπone : ∀ k < N, π k 1 = 0)
    (hπmul : ∀ k < N, ∀ x ∈ K k, ∀ y ∈ K k,
      π k (x * y) = π k x + π k y)
    (hkernel : ∀ k < N, ∀ x ∈ K k,
      π k x = 0 ↔ x ∈ K (k + 1))
    (hterminal : K N = ⊥) (hperfect : UnitaryLiePerfect F V)
    (g : E) (hg : g ∈ K 0) :
    UnitaryBoundedMulWord S
      (∑ k ∈ Finset.range N, unitaryLayerBound (Module.finrank F V) B₁ k) g := by
  exact unitary_all_layer_word_bound (F := F) (V := V) S hsym
    (Module.finrank F V) B₁ N K π hfirst hcomm hπone hπmul hkernel
    hterminal (fun z => unitary_perfect_bracket_width hperfect z) g hg

end Manin
