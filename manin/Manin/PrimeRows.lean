import Manin.Coordinates
import Manin.TensorExponents
import Manin.PlaceIndex

/-! §3. Package one list of prime factors above each place for one
coordinate. An omitted coordinate has no primes and has mean zero. -/

namespace Manin

theorem eulerCoordinate_reindex {P Q : Type} {u : P → ℝ} {z : P → ℂ}
    {w : Q → ℝ} {a : Q → ℂ} {ρ : ℂ} (h : EulerCoordinate u z ρ)
    (e : P ≃ Q) (hw : ∀ p, w (e p) = u p) (ha : ∀ p, a (e p) = z p) :
    EulerCoordinate w a ρ := by
  obtain ⟨α,L,c,f,hL,hc,hs⟩ := h
  refine ⟨α,L,c,f.trans (Finsupp.domCongr e).toEquiv,?_,?_,hs⟩
  · intro x
    change _ = ((Finsupp.domCongr e) (f x)).sum _
    rw [exponent_relabel,Finsupp.sum_embDomain]
    simpa only [Equiv.coe_toEmbedding,hw] using hL x
  · intro x
    change _ = ((Finsupp.domCongr e) (f x)).prod _
    rw [exponent_relabel,Finsupp.prod_embDomain]
    simpa only [Equiv.coe_toEmbedding,ha] using hc x

structure PrimeRow where
  primes : ℕ → Type
  finite : ∀ v, Fintype (primes v)
  degree : ∀ v, primes v → ℕ
  phase : ∀ v, primes v → ℂ

attribute [instance] PrimeRow.finite

noncomputable def rowLog (q : ℕ → ℝ) (r : PrimeRow) (v : ℕ) (x : r.primes v) : ℝ :=
  Real.log (q v ^ r.degree v x)

noncomputable def rowWeight (q : ℕ → ℝ) (r : PrimeRow) (v : ℕ) (x : r.primes v) : ℂ :=
  r.phase v x / ((q v ^ r.degree v x : ℝ) : ℂ)

def ValidRow (q : ℕ → ℝ) (r : PrimeRow) (ρ : ℂ) : Prop :=
  (∃ N : ℕ, ∀ v, Fintype.card (r.primes v) ≤ N) ∧
  (∀ v x, 0 < r.degree v x) ∧ (∀ v x, ‖r.phase v x‖ ≤ 1) ∧
  EulerCoordinate (fun p : Σ v, r.primes v => rowLog q r p.1 p.2)
    (fun p => rowWeight q r p.1 p.2) ρ

noncomputable def missingRow : PrimeRow :=
  ⟨fun _ => Empty,fun _ => inferInstance,fun _ => Empty.elim,fun _ => Empty.elim⟩

theorem validRow_missing (q : ℕ → ℝ) : ValidRow q missingRow 0 := by
  letI : ∀ v, IsEmpty (missingRow.primes v) := fun _ => inferInstanceAs (IsEmpty Empty)
  letI : IsEmpty (Σ v, missingRow.primes v) := ⟨fun p => isEmptyElim p.2⟩
  refine ⟨⟨0,fun _ => le_of_eq (Fintype.card_eq_zero)⟩,fun _ x => isEmptyElim x,
    fun _ x => isEmptyElim x,eulerCoordinate_missing _ _⟩

theorem norm_rowWeight_le {q : ℕ → ℝ} (hq : ∀ v, 1 ≤ q v) {r : PrimeRow} {ρ : ℂ}
    (hr : ValidRow q r ρ) (v : ℕ) (x : r.primes v) :
    ‖rowWeight q r v x‖ ≤ (q v)⁻¹ ^ r.degree v x := by
  rw [rowWeight,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (zero_le_one.trans (hq v)) _),inv_pow,← one_div]
  exact div_le_div_of_nonneg_right (hr.2.2.1 v x) (pow_nonneg (zero_le_one.trans (hq v)) _)

end Manin
