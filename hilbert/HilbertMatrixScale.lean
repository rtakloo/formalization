import HilbertOmittedProduct

/-! Absorb a complex contraction into one retained finite factor, including
the empty exceptional set and the empty initial cylinder. No change to
the fixed test bounds or exceptional modulus is needed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
attribute [local instance] adelicMeas adelicBorel localMeas localBorel localProper hHaar pairSigma pairInv

theorem finite_place_exists (F : Type) [Field F] [NumberField F] : Nonempty (FinitePlace F) := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal (𝓞 F)
  exact ⟨FinitePlace.mk ⟨m,hm.isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField F)⟩⟩

theorem scale_test (w : P) (x : Fˣ) (i : ℕ) (a : pairAt w → ℂ)
    (h : matrixTest w x i a) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    matrixTest w x i (fun z => c * a z) := by
  refine ⟨aestronglyMeasurable_const.mul h.1,fun z => ?_,
    fun z hz => h.2.2 z (right_ne_zero_of_mul hz)⟩
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (h.2.1 z)

variable [IsTotallyReal F] {S : Set (Ideal (𝓞 F))} {K : ℝ}

set_option maxHeartbeats 1500000 in
theorem scale_matrix {μ : Measure A} {n : V → ℕ} {r : Places S K → ℕ}
    {E : Finset P} {t : ∀ w : P, FixedTest w} {x : Fˣ} {u : A × A → ℂ}
    (h : matrixData μ n r E t x u) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    matrixData μ n r E t x (fun z => c * u z) := by
  obtain ⟨T,a,he,hu,ht,hq,hg,hb⟩ := h
  by_cases hn : T.Nonempty
  · obtain ⟨v,hv⟩ := hn
    let d := fun w : P => if v = w then c else 1
    have hd (w) : ‖d w‖ ≤ 1 := by unfold d; split <;> simp [hc]
    refine ⟨T,fun w z => d w * a w z,he,?_,ht,hq,
      fun q => scale_test _ _ _ _ (hg q) (hd _),?_⟩
    · filter_upwards [hu] with z hz
      rw [hz]
      by_cases hs : z ∈ (↑((cylinder T).prod (cylinder T)) : Set (A × A))
      · rw [Set.indicator_of_mem hs,Set.indicator_of_mem hs,finPacket,finPacket,prod_mul_distrib,
          prod_coe_sort T d,show ∏ w ∈ T, d w = c from prod_ite_eq_of_mem T v (fun _ => c) hv,mul_assoc]
      rw [Set.indicator_of_not_mem hs,Set.indicator_of_not_mem hs,mul_zero]
    intro w hw
    have hh := hb w hw
    by_cases ew : w ∈ E
    · rw [if_pos ew] at hh ⊢
      refine ⟨aestronglyMeasurable_const.mul hh.1,fun z => ?_,
        fun z hz => hh.2.2 z (right_ne_zero_of_mul hz)⟩
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hd w)).trans (hh.2.1 z)
    rw [if_neg ew] at hh ⊢
    exact scale_test _ _ _ _ hh (hd _)
  have hh : T = ∅ := not_nonempty_iff_eq_empty.mp hn
  subst T
  obtain ⟨v⟩ := finite_place_exists F
  have hx := ht v (not_mem_empty _)
  let g := fun w : P => fun z => c * shellTest w x 0 z
  refine ⟨{v},g,he.trans (empty_subset _),?_,fun w _ => ht w (not_mem_empty _),
    fun q => False.elim ((not_mem_empty _) (hq q)),
    fun q => False.elim ((not_mem_empty _) (hq q)),?_⟩
  · filter_upwards [hu] with z hz
    rw [hz]
    have heq : z ∈ (↑((cylinder (∅ : Finset P)).prod (cylinder (∅ : Finset P))) : Set (A × A)) ↔
        z ∈ (↑((cylinder {v}).prod (cylinder {v})) : Set (A × A)) ∧
        integralPair v (localPair z v) := by
      change z ∈ (cylinder (∅ : Finset P)).prod (cylinder (∅ : Finset P)) ↔ z ∈ (cylinder {v}).prod (cylinder {v}) ∧ integralPair v (localPair z v)
      rw [integral_outside,integral_outside]
      simp only [not_mem_empty,not_false_eq_true,forall_true_left,mem_singleton]
      exact ⟨fun h => ⟨fun w _ => h w,h v⟩,fun h w => by
        by_cases e : w = v
        · exact e.symm ▸ h.2
        exact h.1 w e⟩
    have hfin (L : Finset P) (b : ∀ w, pairAt w → ℂ) :
        finPacket pairAt L b (adeleProj L z).1 = ∏ w ∈ L, b w (localPair z w) :=
      prod_coe_sort L (fun w => b w (localPair z w))
    simp only [Set.indicator,heq,hfin,prod_empty,prod_singleton,g,omitted_shell v x hx,one_mul]
    by_cases hv : z ∈ (↑((cylinder {v}).prod (cylinder {v})) : Set (A × A)) <;> by_cases hw : integralPair v (localPair z v) <;> simp [hv,hw,adeleProj]
  intro w hw
  have ew : w ∉ E := fun h' => (not_mem_empty _) (he h')
  rw [if_neg ew]
  have hs := phased_shell w x 0 (fun _ => 1) continuous_const (by simp)
  simp only [one_mul] at hs
  exact scale_test _ _ _ _ hs hc

end QuadraticTwists.Hilbert.Hecke
