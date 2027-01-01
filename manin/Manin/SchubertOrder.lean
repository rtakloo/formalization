import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Manin.SchubertRoot
import Manin.SchubertString

/-! Corollary 12.1. Compute the two boundary coefficients given
transverse curves, the extremal strings for both weights, and the
log-canonical line bundle identity. -/
namespace Manin
open Polynomial

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (P : RootPairing ι ℝ M N) (w : List ι)
    {K V T : Type} [Field K] [AddCommGroup V] [Module K V]

/-- On the curve, p is the coordinate of the string in a fixed
trivialization. The given q represents the whole pulled-back section
divisor on the transverse curve, with its multiplicity. -/
def SchubertStringAt (μ : M) (j : Fin w.length)
    (a : T → V →ₗ[K] V) (f : V →ₗ[K] K) (v : ℕ → V) (χ : ℕ → T → K)
    (p q : K[X]) : Prop :=
  ∃ (n : ℕ) (u z : K[X]),
    (n : ℝ) = P.toLinearMap (schubertWord P (w.take j.val).reverse • μ) (P.coroot (w.get j)) ∧
    (∀ k < n, ∀ t, a t (v k) = χ k t • v k) ∧
    (∀ t x, f (a t x) = χ n t * f x) ∧
    (∀ k < n, χ k ≠ χ n) ∧
    (∀ k ≤ n, p.coeff k = f (v k)) ∧ f (v n) ≠ 0 ∧
    u.coeff 0 ≠ 0 ∧ z.coeff 0 ≠ 0 ∧ p * u = q * z

theorem schubert_order (μ : M) (j : Fin w.length)
    {a : T → V →ₗ[K] V} {f : V →ₗ[K] K} {v : ℕ → V} {χ : ℕ → T → K} {p q : K[X]}
    (h : SchubertStringAt P w μ j a f v χ p q) :
    (q.natTrailingDegree : ℝ) = schubertCoefficient P w μ j := by
  obtain ⟨n,u,z,hpair,hv,hf,hd,hc,hn,hu,hz,he⟩ := h
  obtain ⟨hp,ht⟩ := schubert_string a f v χ n p hv hf hd hc hn
  rw [(schubert_transverse hp hu hz he).2,ht,hpair,schubert_prefix_pairing]

theorem schubert_coefficients (μ ρ : M) (ℓ κ : Fin w.length → ℝ)
    {V' : Type} [AddCommGroup V'] [Module K V']
    {a : Fin w.length → T → V →ₗ[K] V} {f : Fin w.length → V →ₗ[K] K}
    {a' : Fin w.length → T → V' →ₗ[K] V'} {f' : Fin w.length → V' →ₗ[K] K}
    {v : Fin w.length → ℕ → V} {v' : Fin w.length → ℕ → V'}
    {χ χ' : Fin w.length → ℕ → T → K} {p q p' q' : Fin w.length → K[X]}
    (hμ : ∀ j, SchubertStringAt P w μ j (a j) (f j) (v j) (χ j) (p j) (q j))
    (hr : ∀ j, SchubertStringAt P w ρ j (a' j) (f' j) (v' j) (χ' j) (p' j) (q' j))
    (hℓ : ∀ j, ℓ j = ((q j).natTrailingDegree : ℝ))
    (hK : ∀ j, -κ j + 1 = -((q' j).natTrailingDegree : ℝ)) :
    ∀ j, ℓ j = schubertCoefficient P w μ j ∧ κ j = 1 + schubertCoefficient P w ρ j := by
  intro j
  refine ⟨(hℓ j).trans (schubert_order P w μ j (hμ j)),?_⟩
  rw [← schubert_order P w ρ j (hr j)]
  linarith only [hK j]

end Manin
