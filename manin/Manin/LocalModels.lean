import Manin.TorusReciprocal
import Manin.BadLifts

/-! §3, Lemma 3.2. The good-place order formulas and the two
exceptional sets used in the local calculation. -/

namespace Manin
open MeasureTheory Filter Topology Asymptotics

/-- G and H are the normalized group orders. The three finite matrix
families represent the two character lattices and the convergence factor. -/
def DeterminantOrders (q mass L : ℕ → ℝ) : Prop :=
  ∃ (a b c : ℕ) (A : ℕ → Matrix (Fin a) (Fin a) ℝ)
    (B : ℕ → Matrix (Fin b) (Fin b) ℝ) (C : ℕ → Matrix (Fin c) (Fin c) ℝ)
    (G H : ℕ → ℝ),
    (Set.range A).Finite ∧ (Set.range B).Finite ∧ (Set.range C).Finite ∧
    (∀ v, (C v).trace = (B v).trace - (A v).trace) ∧
    (∀ v, mass v = G v / H v * L v) ∧ (∀ v, L v = (1 - (q v)⁻¹ • C v).det) ∧
    ((fun v => G v - (1 - (q v)⁻¹ • A v).det) =O[atTop] (fun v => (q v)⁻¹ ^ 2)) ∧
    ((fun v => H v - (1 - (q v)⁻¹ • B v).det) =O[atTop] (fun v => (q v)⁻¹ ^ 2))

/-- In the solvable case the integral subgroup has mass one, and the
density on a residue disk includes the reciprocal Artin determinant. -/
def TorusOrders (q mass L : ℕ → ℝ) : Prop :=
  ∃ (d : ℕ) (A : ℕ → Matrix (Fin d) (Fin d) ℝ), (Set.range A).Finite ∧
    (∀ v, mass v = 1) ∧ ∀ v, L v = ((1 - (q v)⁻¹ • A v).det)⁻¹

/-- The two local normalizations feed the same pair of estimates. -/
def OrderFormulas (q mass L : ℕ → ℝ) : Prop :=
  DeterminantOrders q mass L ∨ TorusOrders q mass L

theorem torus_order_formulas {q mass L : ℕ → ℝ} {d : ℕ}
    {A : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hA : (Set.range A).Finite) (hm : ∀ v, mass v = (1 - (q v)⁻¹ • A v).det * L v)
    (hL : ∀ v, L v = ((1 - (q v)⁻¹ • A v).det)⁻¹) (hpos : ∀ v, 0 < mass v) :
    OrderFormulas q mass L := by
  refine Or.inr ⟨d,A,hA,fun v => ?_,hL⟩
  have hn : (1 - (q v)⁻¹ • A v).det ≠ 0 := by
    intro he
    exact (hpos v).ne' (by rw [hm,he,zero_mul])
  rw [hm,hL,mul_inv_cancel₀ hn]

theorem estimate_of_orderFormulas {q mass L : ℕ → ℝ}
    (hq : Tendsto (fun v => (q v)⁻¹) atTop (𝓝 0)) (ho : OrderFormulas q mass L) :
    ((fun v => mass v - 1) =O[atTop] (fun v => (q v)⁻¹ ^ 2)) ∧
    ((fun v => (L v : ℂ) - 1) =O[atTop] (fun v => (q v)⁻¹)) := by
  rcases ho with ho | ⟨d,A,hA,hm,hL⟩
  · obtain ⟨a,b,c,A,B,C,G,H,hA,hB,hC,htr,hM,hL,hG,hH⟩ := ho
    obtain ⟨hr,hl⟩ := order_ratio_of_determinant_errors hA hB hC hq htr hG hH
    exact ⟨hr.congr_left (fun v => by rw [hM,hL]),
      complex_order_factor (hl.congr_left (fun v => by rw [hL]))⟩
  · refine ⟨?_,complex_order_factor ?_⟩
    · simp only [hm,sub_self]
      exact isBigO_zero _ _
    · simp only [hL]
      exact torus_inverse_factor hq hA

variable {X : ℕ → Type*} [∀ v, MeasurableSpace (X v)] {μ : ∀ v, Measure (X v)}
    [∀ v, IsFiniteMeasure (μ v)] {R : ∀ v, Set (X v)} {q : ℕ → ℝ} {n : ℕ}

/-- The codimension-two part uses full fibers. Above the smooth boundary
only a single normal residue needs to be discarded. -/
def ExceptionalCover (μ : ∀ v, Measure (X v)) (R : ∀ v, Set (X v))
    (q : ℕ → ℝ) (n : ℕ) : Prop :=
  ∃ (A B D : ℝ) (I J : ℕ → Type) (s : ∀ v, Finset (I v)) (t : ∀ v, Finset (J v))
    (F : ∀ v, I v → Set (X v)) (G : ∀ v, J v → Set (X v)),
    0 ≤ A ∧ (∀ v, R v ⊆ (⋃ a ∈ s v, F v a) ∪ ⋃ b ∈ t v, G v b) ∧
    (∀ v, ((s v).card : ℝ) ≤ D * (q v ^ n / q v ^ 2)) ∧
    (∀ v, ((t v).card : ℝ) ≤ B * (q v ^ n / q v)) ∧
    (∀ v, ∀ a ∈ s v, (μ v).real (F v a) ≤ A / q v ^ n) ∧
    (∀ v, ∀ b ∈ t v, (μ v).real (G v b) ≤ A / q v ^ (n + 1))

theorem estimate_of_exceptionalCover (hq : ∀ v, 0 < q v) (h : ExceptionalCover μ R q n) :
    (fun v => (μ v).real (R v)) =O[atTop] (fun v => (q v)⁻¹ ^ 2) := by
  obtain ⟨A,B,D,I,J,s,t,F,G,hA,hcov,hs,ht,hF,hG⟩ := h
  exact isBigO_badLifts hq hA hcov hs ht hF hG
    (fun _ _ _ => measure_ne_top _ _) (fun _ _ _ => measure_ne_top _ _)

end Manin
