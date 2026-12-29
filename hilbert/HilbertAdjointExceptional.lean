import HilbertAdjointIndividual

/-! §29 lines 6835–6919. The Thorner–Zaman density estimate and the
bounded character set from the twist argument are explicit inputs.
No uniqueness of the character is needed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset Real
open scoped Classical

def adjointEta (C M : ℝ) (d : ℕ) := 1 / (32 * (M+1) * (C+1+3*d))

theorem adjoint_eta_bound (C M : ℝ) (d : ℕ) (hc : 0 ≤ C) (hm : 0 ≤ M) :
    0 < adjointEta C M d ∧ adjointEta C M d < 1/8 := by
  unfold adjointEta
  refine ⟨by positivity,?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 8)]
  have e := one_le_mul_of_one_le_of_one_le (show (1:ℝ) ≤ M+1 by linarith)
    (show (1:ℝ) ≤ C+1+3*d by linarith [Nat.cast_nonneg (α := ℝ) d])
  nlinarith

theorem adjoint_density_power (K C M : ℝ) (d : ℕ) (hk : 2 ≤ K)
    (hc : 0 ≤ C) (hm : 0 ≤ M) :
    let η := adjointEta C M d
    (K^(C+1) * (2 * log K ^ 2)^d) ^ (M * (1-(1-2*η))) ≤ K^(1/16:ℝ) := by
  intro η
  have hk' : 1 ≤ K := by linarith
  have hp : 0 < K := by linarith
  have ht : 2 * log K ^ 2 ≤ K^(3:ℝ) := by
    rw [show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num, Real.rpow_natCast,pow_succ K 2,mul_comm (2:ℝ)]
    exact mul_le_mul (pow_le_pow_left₀ (log_nonneg hk')
      ((log_le_sub_one_of_pos hp).trans (show K-1 ≤ K by linarith)) 2) hk (by norm_num) (by positivity)
  have hη : 0 < η := (adjoint_eta_bound C M d hc hm).1
  rw [show (1:ℝ)-(1-2*η) = 2*η by ring]
  have h : K^(C+1) * (2 * log K ^ 2)^d ≤ K^(C+1+3*d) := by
    rw [Real.rpow_add hp (C+1), Real.rpow_mul_natCast hp.le]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht _) (by positivity)
  refine (Real.rpow_le_rpow (by positivity) h (by positivity : 0 ≤ M*(2*η))).trans ?_
  rw [← Real.rpow_mul hp.le]
  apply Real.rpow_le_rpow_of_exponent_le hk'
  unfold η adjointEta
  have hu : 0 < C+1+3*(d:ℝ) := by positivity
  have hv : 0 < M+1 := by positivity
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 16)]
  nlinarith

variable {ι Λ Χ : Type*}

theorem adjoint_twist_fibers (s : Finset ι) (U : Finset Λ) (X : Finset Χ)
    (lift : ι → Λ) (tw : Χ → ι → ι)
    (ht : ∀ i ∈ s, ∀ j ∈ s, lift i = lift j → ∃ χ ∈ X, tw χ i = j) :
    (s.filter (fun i => lift i ∈ U)).card ≤ U.card * X.card := by
  let f := fun a => s.filter (fun i => lift i = a)
  have h : s.filter (fun i => lift i ∈ U) ⊆ U.biUnion f := by
    intro i hi
    obtain ⟨hs,hu⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨lift i,hu,mem_filter.mpr ⟨hs,rfl⟩⟩
  refine (card_le_card h).trans (card_biUnion_le_card_mul _ _ _ ?_)
  intro a _
  by_cases hn : (f a).Nonempty
  · obtain ⟨i,hi⟩ := hn
    obtain ⟨hi,e⟩ := mem_filter.mp hi
    refine (card_le_card (show f a ⊆ X.image (fun χ => tw χ i) from ?_)).trans card_image_le
    intro j hj
    obtain ⟨hj,e'⟩ := mem_filter.mp hj
    exact mem_image.mpr (ht i hi j hj (e.trans e'.symm))
  simp [not_nonempty_iff_eq_empty.mp hn]

/-- U is the universal cuspidal lift family at Q, with the central
character condition built into its indexing. D contains the dihedral
forms. N counts zeros with multiplicity, and the fiber representatives
need not be chosen globally. -/
theorem adjoint_exceptional (K C M B H : ℝ) (d : ℕ)
    (hk : 2 ≤ K) (hc : 0 ≤ C) (hm : 0 ≤ M) (hb : 0 ≤ B)
    (Ω D : Finset ι) (hD : (D.card:ℝ) ≤ H)
    (U : Finset Λ) (X : Finset Χ) (lift : ι → Λ) (tw : Χ → ι → ι)
    (zero : Λ → ℂ → Prop) (N : Λ → ℝ → ℝ → ℕ)
    (hu : ∀ i ∈ Ω \ D, lift i ∈ U)
    (ht : ∀ i ∈ Ω \ D, ∀ j ∈ Ω \ D, lift i = lift j → ∃ χ ∈ X, tw χ i = j)
    (hz : ∀ a ∈ U, ∀ σ T, ∀ z : ℂ, zero a z → σ < z.re → |z.im| ≤ T → 0 < N a σ T)
    (tz : let σ := 1 - 2 * adjointEta C M d
          let T := 2 * log K ^ 2
          (∑ a ∈ U, (N a σ T:ℝ)) ≤ B * (K^(C+1) * T^d)^(M * (1-σ))) :
    let η := adjointEta C M d
    let bad := Ω.filter fun i => i ∈ D ∨
      ∃ z : ℂ, zero (lift i) z ∧ 1-η ≤ z.re ∧ |z.im| ≤ 2 * log K ^ 2
    (bad.card:ℝ) ≤ (H + B * X.card) * K^(1/16:ℝ) := by
  intro η bad
  let σ := 1 - 2 * η
  let T := 2 * log K ^ 2
  let A := U.filter fun a => 0 < N a σ T
  have hη : 0 < η := (adjoint_eta_bound C M d hc hm).1
  have bound : (A.card:ℝ) ≤ B * K^(1/16:ℝ) := by
    have h : (A.card:ℝ) ≤ ∑ a ∈ U, (N a σ T:ℝ) := by
      calc
        _ = ∑ _a ∈ A, (1:ℝ) := by simp
        _ ≤ ∑ a ∈ A, (N a σ T:ℝ) := sum_le_sum fun a ha => by
          exact_mod_cast Nat.one_le_of_lt (mem_filter.mp ha).2
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    exact h.trans (tz.trans (mul_le_mul_of_nonneg_left (adjoint_density_power K C M d hk hc hm) hb))
  have sub : bad ⊆ D ∪ ((Ω \ D).filter fun i => lift i ∈ A) := by
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    by_cases hdi : i ∈ D
    · exact mem_union_left _ hdi
    have his := mem_sdiff.mpr ⟨hi,hdi⟩
    obtain ⟨z,hz',hr,hi'⟩ := h.resolve_left hdi
    exact mem_union_right _ (mem_filter.mpr ⟨his,mem_filter.mpr ⟨hu i his,
      hz _ (hu i his) σ T z hz' (by unfold σ; linarith) hi'⟩⟩)
  have h := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (adjoint_twist_fibers _ A X lift tw ht) _))
  have h' : (bad.card:ℝ) ≤ (D.card:ℝ) + (A.card:ℝ)*X.card := by exact_mod_cast h
  have hH : 0 ≤ H := (Nat.cast_nonneg _).trans hD
  refine h'.trans ?_
  rw [add_mul,mul_right_comm B]
  exact add_le_add (hD.trans (le_mul_of_one_le_right hH
    (Real.one_le_rpow (by linarith) (by norm_num)))) (mul_le_mul_of_nonneg_right bound (by positivity))

end QuadraticTwists.Hilbert.Hecke
