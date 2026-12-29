import HilbertAdjointTensorConductor
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.NumberField.FinitePlaces

/-! Manuscript v1.tex §29, lines 6880–6895. An equivariant inclusion
compatible with monodromy suffices for the conductor of a summand.
At infinity the sign and angular parameter of weight 2(k-1) give
three real gamma shifts 1, k-1, k. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Module Finset NumberField
open scoped Classical TensorProduct
set_option maxHeartbeats 1000000

section Inclusion
variable {G V W : Type} [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  (ρ : Representation ℂ G V) (τ : Representation ℂ G W)
  (N : V →ₗ[ℂ] V) (M : W →ₗ[ℂ] W)
  (f : V →ₗ[ℂ] W) (hf : Function.Injective f)
  (he : ∀ g v, f (ρ g v) = τ g (f v)) (hn : ∀ v, f (N v) = M (f v))
include hf he hn

theorem adjoint_sub_codim (H : Subgroup G) :
    adjointFixedCodim ρ N H ≤ adjointFixedCodim τ M H := by
  let A := adjointFixedKernel ρ N H
  let B := adjointFixedKernel τ M H
  let p := B.mkQ.comp f
  have sub : LinearMap.ker p ≤ A := by
    intro v hv
    have h : f v ∈ B := (Submodule.Quotient.mk_eq_zero B).mp hv
    constructor
    · intro g
      change ρ g.val v = v
      exact hf ((he g.val v).trans (h.1 g))
    · change N v = 0
      apply hf
      rw [hn,map_zero]
      exact h.2
  have bound : finrank ℂ V + finrank ℂ B ≤ finrank ℂ W + finrank ℂ A := by
    have r := p.finrank_range_add_finrank_ker
    have t := B.finrank_quotient_add_finrank
    have u := (LinearMap.range p).finrank_le
    have v := Submodule.finrank_mono sub
    omega
  change (finrank ℂ V : ℝ) - finrank ℂ A ≤ (finrank ℂ W : ℝ) - finrank ℂ B
  have b : (finrank ℂ V:ℝ) + finrank ℂ B ≤ (finrank ℂ W:ℝ) + finrank ℂ A := by
    exact_mod_cast bound
  linarith

theorem adjoint_sub_conductor (J : ℕ → Subgroup G) (r : ℕ) :
    adjointWDConductor ρ N J r ≤ adjointWDConductor τ M J r := by
  unfold adjointWDConductor
  refine add_le_add (adjoint_sub_codim ρ τ N M f hf he hn _) (sum_le_sum fun i _ => ?_)
  exact mul_le_mul_of_nonneg_left
    (adjoint_sub_codim ρ τ 0 0 f hf he (by simp) _) (by positivity)
end Inclusion

abbrev adjointSpace (n : ℕ) := Fin n → ℂ

/-- The two input representations may be a parameter and its dual.
The embedding of the adjoint and the two local bounds are explicit. -/
theorem adjoint_local_cap {G : Type} [Group G]
    (ρ τ : Representation ℂ G (adjointSpace 2))
    (σ : Representation ℂ G (adjointSpace 3))
    (N M : Module.End ℂ (adjointSpace 2)) (L : Module.End ℂ (adjointSpace 3))
    (f : adjointSpace 3 →ₗ[ℂ] adjointSpace 2 ⊗[ℂ] adjointSpace 2)
    (hf : Function.Injective f) (he : ∀ g v, f (σ g v) = (ρ.tprod τ) g (f v))
    (hn : ∀ v, f (L v) = adjointTensorN N M (f v))
    (J : ℕ → Subgroup G) (r : ℕ) (B : ℝ)
    (h : adjointWDConductor ρ N J r ≤ B) (h' : adjointWDConductor τ M J r ≤ B) :
    adjointWDConductor σ L J r ≤ 4 * B := by
  exact (adjoint_sub_conductor σ (ρ.tprod τ) L (adjointTensorN N M) f hf he hn J r).trans
    (adjoint_tensor_two ρ τ N M J r (by simp [adjointSpace]) (by simp [adjointSpace]) B h h')

/-- Local realization on a common finite inertia quotient with a
common truncation of the higher ramification filtration. -/
def adjointWDRealization (A B : ℝ) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Fintype G)
    (ρ τ : Representation ℂ G (adjointSpace 2))
    (σ : Representation ℂ G (adjointSpace 3))
    (N M : Module.End ℂ (adjointSpace 2)) (L : Module.End ℂ (adjointSpace 3))
    (f : adjointSpace 3 →ₗ[ℂ] adjointSpace 2 ⊗[ℂ] adjointSpace 2)
    (J : ℕ → Subgroup G) (r : ℕ),
    Function.Injective f ∧ (∀ g v, f (σ g v) = (ρ.tprod τ) g (f v)) ∧
    (∀ v, f (L v) = adjointTensorN N M (f v)) ∧
    adjointWDConductor ρ N J r ≤ B ∧ adjointWDConductor τ M J r ≤ B ∧
    A = adjointWDConductor σ L J r

variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F

def adjointFiniteCost (E : Finset P) (A : P → ℝ) :=
  ∏ w ∈ E, (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)^(A w)

theorem adjoint_finite_cap (E T : Finset P) (h : E ⊆ T) (A B : P → ℝ)
    (loc : ∀ w ∈ T, adjointWDRealization (A w) (if w ∈ E then B w else 0)) :
    adjointFiniteCost T A ≤ adjointFiniteCost E (fun w => 4 * B w) := by
  let g := fun w : P => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)^
    (4 * (if w ∈ E then B w else 0))
  have eq : adjointFiniteCost E (fun w => 4 * B w) = ∏ w ∈ T, g w := by
    refine Eq.trans ?_ (prod_subset h (f:=g) (fun w _ hw => by simp [g,hw]))
    exact prod_congr rfl fun w hw => by simp [g,hw]
  rw [eq]
  refine prod_le_prod (fun w _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) ?_
  intro w hw
  obtain ⟨G,gr,fg,ρ,τ,σ,N,M,L,f,J,r,hf,he,hn,h₁,h₂,hA⟩ := loc w hw
  have hp : 1 ≤ (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) := by
    exact_mod_cast (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le
  exact Real.rpow_le_rpow_of_exponent_le hp
    (hA.le.trans (adjoint_local_cap ρ τ σ N M L f hf he hn J r _ h₁ h₂))

def adjointArchCost (c : ℝ) (k : ℕ) :=
  (c+1) * (c+|(k:ℝ)-1|) * (c+|(k:ℝ)|)

theorem adjoint_arch_cap (c : ℝ) (hc : 0 ≤ c) (k : V → ℕ) (hk : ∀ v, 1 ≤ k v) :
    (∏ v, adjointArchCost c (k v)) ≤
    ((c+1)^3)^Fintype.card V * (∏ v, (k v:ℝ))^2 := by
  rw [← card_univ,← prod_const,← prod_pow,← prod_mul_distrib]
  refine prod_le_prod (fun v _ => by unfold adjointArchCost; positivity) ?_
  intro v _
  have hv : (1:ℝ) ≤ k v := by exact_mod_cast hk v
  have h : c+(k v:ℝ) ≤ (c+1)*k v := by nlinarith
  unfold adjointArchCost
  rw [abs_of_nonneg (sub_nonneg.mpr hv),abs_of_nonneg (Nat.cast_nonneg _)]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (show c + ((k v:ℝ)-1) ≤ (c+1)*k v by linarith) (by positivity)) h
      (by positivity) (by positivity)) ?_
  exact le_of_eq (by ring)

/-- D absorbs the fixed discriminant normalization. The bound is
quadratic in the product of weights, allowing unbalanced weights. -/
theorem adjoint_analytic_cap (E T : Finset P) (h : E ⊆ T) (A B : P → ℝ)
    (loc : ∀ w ∈ T, adjointWDRealization (A w) (if w ∈ E then B w else 0))
    (D c : ℝ) (hd : 0 ≤ D) (hc : 0 ≤ c) (k : V → ℕ) (hk : ∀ v, 1 ≤ k v) :
    D * adjointFiniteCost T A * (∏ v, adjointArchCost c (k v)) ≤
    (D * adjointFiniteCost E (fun w => 4 * B w) * ((c+1)^3)^Fintype.card V) *
      (∏ v, (k v:ℝ))^2 := by
  rw [mul_assoc (D * adjointFiniteCost E _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (adjoint_finite_cap E T h A B loc) hd)
    (adjoint_arch_cap c hc k hk) (prod_nonneg fun _ _ => by unfold adjointArchCost; positivity)
    (mul_nonneg hd (prod_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- The zero-density cutoff Q = K^(2+1) absorbs all fixed factors. -/
theorem adjoint_analytic_cutoff (E : Finset P) (B : P → ℝ)
    (D c : ℝ) (hd : 0 ≤ D) (hc : 0 ≤ c) :
    ∀ᶠ K : ℝ in Filter.atTop, ∀ T : Finset P, E ⊆ T → ∀ A : P → ℝ,
    (∀ w ∈ T, adjointWDRealization (A w) (if w ∈ E then B w else 0)) →
    ∀ k : V → ℕ, (∀ v, 1 ≤ k v) → (∏ v, (k v:ℝ)) = K →
    D * adjointFiniteCost T A * (∏ v, adjointArchCost c (k v)) ≤ K^(2+1:ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop
    (D * adjointFiniteCost E (fun w => 4 * B w) * ((c+1)^3)^Fintype.card V)] with K hK
  intro T h A loc k hk he
  refine (adjoint_analytic_cap E T h A B loc D c hd hc k hk).trans ?_
  rw [he,show (2+1:ℝ) = (↑(3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact (mul_le_mul_of_nonneg_right hK (sq_nonneg K)).trans_eq (by ring)

end QuadraticTwists.Hilbert.Hecke
