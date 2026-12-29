import HilbertWWValuation

/-! Clear the other finite denominators without changing the residue at v. -/
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain HeightOneSpectrum WithZeroMulInt
open NumberField.RingOfIntegers.HeightOneSpectrum
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1200000 in
theorem clear_residue (x : F) (hx : FinitePlace.mk v x ≤ 1) :
    ∃ a d : 𝓞 F, (d:F)*x = (a:F) ∧ d-1 ∈ v.asIdeal := by
  classical
  by_cases hz : x = 0
  · exact ⟨0,1,by simp [hz],by simp⟩
  let B := {w : FinitePlace F | 1 < w x}
  have hf : B.Finite := (FinitePlace.mulSupport_finite hz).subset fun _ h => ne_of_gt h
  let π := Ideal.Quotient.mk v.asIdeal
  have aux (s : Finset (FinitePlace F)) (hs : ∀ w ∈ s, 1 < w x) :
      ∃ d : 𝓞 F, π d = 1 ∧ ∀ w ∈ s, w ((d:F)*x) ≤ 1 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,map_one _,by simp⟩
    | @insert w s hw ih =>
      have h := hs w (Finset.mem_insert_self _ _)
      have hn : w.maximalIdeal.asIdeal ≠ v.asIdeal := by
        intro e
        have eq : w.maximalIdeal = v := HeightOneSpectrum.ext e
        rw [← w.mk_maximalIdeal,eq] at h
        exact not_lt_of_ge hx h
      obtain ⟨c,hc,b,hb,e⟩ := (Ideal.isCoprime_of_isMaximal hn).exists
      have hπ : π c = 1 := by
        have h0 : π b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hb
        rw [← add_zero (π c),← h0,← map_add,e,map_one]
      have hc' : w (c:F) < 1 := by
        rw [← FinitePlace.norm_embedding_eq,FinitePlace.norm_lt_one_iff_mem]
        exact hc
      obtain ⟨n,hn'⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (zero_lt_one.trans h)) hc'
      obtain ⟨d,hd,hd'⟩ := ih (fun u hu => hs u (Finset.mem_insert_of_mem hu))
      refine ⟨c^n*d,by rw [map_mul,map_pow,hπ,hd,one_pow,one_mul],?_⟩
      intro u hu
      change u ((((c^n : 𝓞 F):F) * (d:F))*x) ≤ 1
      rw [mul_assoc,map_mul]
      rcases Finset.mem_insert.mp hu with rfl|hu
      · rw [map_mul,mul_left_comm,show ((c^n : 𝓞 F):F) = (c:F)^n from map_pow (algebraMap (𝓞 F) F) _ _,map_pow]
        apply mul_le_one₀
        · rw [← FinitePlace.norm_embedding_eq]; exact FinitePlace.norm_le_one _ _
        · exact mul_nonneg (pow_nonneg (u.val.nonneg _) _) (u.val.nonneg _)
        · have H := mul_lt_mul_of_pos_right hn' (zero_lt_one.trans h)
          rw [inv_mul_cancel₀ (zero_lt_one.trans h).ne'] at H
          exact H.le
      · exact mul_le_one₀ (by rw [← FinitePlace.norm_embedding_eq]; exact FinitePlace.norm_le_one _ _)
          (by exact (u.val.nonneg _)) (hd' u hu)
  obtain ⟨d,hd,he⟩ := aux hf.toFinset (by simp [B])
  have hi (w : FinitePlace F) : w ((d:F)*x) ≤ 1 := by
    by_cases h : w ∈ hf.toFinset
    · exact he w h
    rw [map_mul]
    exact mul_le_one₀ (by rw [← FinitePlace.norm_embedding_eq]; exact FinitePlace.norm_le_one _ _)
      (w.val.nonneg _) (by simpa [B] using h)
  have hh := mem_integers_of_valuation_le_one F ((d:F)*x) (R := 𝓞 F) (by
    intro u
    have h := hi (FinitePlace.mk u)
    rw [FinitePlace.mk_apply,FinitePlace.norm_def',NNReal.coe_le_one,
      toNNReal_le_one_iff (one_lt_absNorm_nnreal u)] at h
    exact h)
  obtain ⟨a,ha⟩ := hh
  exact ⟨a,d,ha.symm,Ideal.Quotient.eq_zero_iff_mem.mp (show π (d-1) = 0 by rw [map_sub,hd,map_one,sub_self])⟩

end QuadraticTwists.Hilbert.Hecke
