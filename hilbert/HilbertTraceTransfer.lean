import HilbertSmoothed

/-! §28. Transfer finite Hecke expansions to weighted spectral sums.
Each term has its own error allowance so repeated indices and a
nonuniform norm-dependent remainder are permitted. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Primes
open Finset Real QuadraticTwists.Typical
open scoped ContDiff
variable {ι : Type*} {n : ℕ}

/-- A common expansion in the spectral family and independent model.
The trace bound is applied term by term, before any expansion of the
Fourier majorant. -/
structure Expansion (s : Finset ι) (w F : ι → ℝ) (μ : Law n) (G : Fin n → ℝ) (B : ℝ) where
  m : ℕ
  c : Fin m → ℝ
  specTerm : Fin m → ι → ℝ
  modelTerm : Fin m → Fin n → ℝ
  err : Fin m → ℝ
  spec : ∀ i ∈ s, F i = ∑ j, c j * specTerm j i
  model : ∀ i, G i = ∑ j, c j * modelTerm j i
  trace : ∀ j, |(∑ i ∈ s, w i * specTerm j i) - B * μ.avg (modelTerm j)| ≤ err j

variable {s : Finset ι} {w F : ι → ℝ} {μ : Law n} {G : Fin n → ℝ} {B : ℝ}

def cost (E : Expansion s w F μ G B) := ∑ j, |E.c j| * E.err j

theorem discrepancy (E : Expansion s w F μ G B) :
    |(∑ i ∈ s, w i * F i) - B*μ.avg G| ≤ cost E := by
  have a : ∑ i ∈ s, w i * F i = ∑ j, E.c j * ∑ i ∈ s, w i * E.specTerm j i := by
    simp_rw [mul_sum]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun i hi => ?_
    rw [E.spec i hi,mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have b : μ.avg G = ∑ j, E.c j * μ.avg (E.modelTerm j) := by
    simp only [Law.avg,E.model,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  rw [a,b,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [mul_left_comm B,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (E.trace j) (abs_nonneg _)

theorem cost_budget (E : Expansion s w F μ G B) {U V : ℝ} (hv : 0 ≤ V)
    (hc : ∑ j, |E.c j| ≤ U) (he : ∀ j, E.err j ≤ V) : cost E ≤ U*V := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hv)
  rw [sum_mul]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (he j) (abs_nonneg _)

theorem transfer (E : Expansion s w F μ G B) {X : ℝ} (hb : 0 ≤ B)
    (h : μ.avg G ≤ X) : ∑ i ∈ s, w i * F i ≤ B * X + cost E := by
  linarith only [(abs_le.mp (discrepancy E)).2,mul_le_mul_of_nonneg_left h hb]

/-- Raw (typ) bounds with explicit trace errors. The constant is uniform
in the finite prime set, the quadrature order, and the weight. -/
theorem raw_moments (w₀ : ℝ → ℝ) (hd : ContDiff ℝ ∞ w₀) (hc : HasCompactSupport w₀)
    {A : ℝ} (ha : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P : Type} [Fintype P] [DecidableEq P] {m : ℕ}
      (M : Model P m) (r : Finset P) (X R : ℝ) (J : ℕ),
      1 ≤ R → 2*R ≤ J → mass M univ ≤ R+A → mass M (univ \ r) ≤ 4*log R+A →
      remainder M univ ≤ A → ∀ {b : ℝ}, 0 ≤ b → ∀ (t : Finset ι) (d S Y : ι → ℝ)
      (E : Expansion t d (fun i => S i^2) M.μ (fun i => short M r i^2) b)
      (H : Expansion t d (fun i => Y i^2) M.μ
        (fun i => (smooth M X w₀ i * amp J (short M r i))^2) b),
      (∑ i ∈ t, d i * S i^2) ≤ b * (R+A) + cost E ∧
      (∑ i ∈ t, d i * Y i^2) ≤ b * (C * exp (3*R) * R^8) + cost H := by
  obtain ⟨C,hC,h⟩ := model_typical w₀ hd hc ha
  refine ⟨C,hC,?_⟩
  intro P _ _ m M r X R J hr hj hs hu he b hb t d S Y E H
  refine ⟨transfer E hb ?_,transfer H hb (h M r X R J hr hj hs hu he)⟩
  rw [variance]
  exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ r)
    (fun j _ _ => one_div_nonneg.mpr (by linarith [M.size j]))) hs

end QuadraticTwists.Hilbert.Primes
