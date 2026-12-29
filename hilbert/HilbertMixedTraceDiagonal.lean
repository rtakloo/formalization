import HilbertMixedRationalCharacter

/-! §§24–25, v1 lines 5405–5414, 5669–5678. The negative finite trace
phases cancel the positive real phase on every diagonal element. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Oscillation
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "U" => AdeleRing (𝓞 F) F
local notation "ι" => algebraMap F U
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000

theorem mixed_trace_part_eval (w : P) (z : fieldAt w) (a : F)
    (ha : ‖z - finiteEmbedding w a‖ ≤ 1) (ho : ∀ v : P, v ≠ w → v a ≤ 1) :
    mixedTraceChar w z = charOne (-(Algebra.trace ℚ F a : ℝ)) := by
  let b := mixedPart w z
  have hb : ‖z - finiteEmbedding w b‖ ≤ 1 ∧ ∀ v : P, v ≠ w → v b ≤ 1 :=
    (mixed_principal_part w z).choose_spec
  have hi (v : P) : v (a-b) ≤ 1 := by
    rw [← FinitePlace.norm_embedding_eq,map_sub,completion_le]
    by_cases h : v = w
    · subst v
      change Valued.v (finiteEmbedding w a - finiteEmbedding w b) ≤ 1
      rw [show finiteEmbedding w a - finiteEmbedding w b = (z - finiteEmbedding w b) - (z - finiteEmbedding w a) by abel]
      exact (Valued.v.map_sub _ _).trans (max_le ((completion_le _ _).mp hb.1)
        ((completion_le _ _).mp ha))
    apply (Valued.v.map_sub _ _).trans
    exact max_le ((completion_le _ _).mp (by rw [FinitePlace.norm_embedding_eq]; exact ho v h))
      ((completion_le _ _).mp (by rw [FinitePlace.norm_embedding_eq]; exact hb.2 v h))
  have he := mixed_trace_integral _ hi
  change charOne (-(Algebra.trace ℚ F b : ℝ)) = _
  rw [show -(Algebra.trace ℚ F b : ℝ) =
    (Algebra.trace ℚ F (a-b) : ℝ) + -(Algebra.trace ℚ F a : ℝ) by
      rw [map_sub,Rat.cast_sub]; ring]
  unfold charOne at *
  rw [Complex.ofReal_add,mul_add,add_mul,Complex.exp_add,he,one_mul]

theorem mixed_trace_char_add (w : P) (x y : fieldAt w) :
    mixedTraceChar w (x+y) = mixedTraceChar w x * mixedTraceChar w y := by
  have hx := (mixed_principal_part w x).choose_spec
  have hy := (mixed_principal_part w y).choose_spec
  rw [mixed_trace_part_eval w (x+y) (mixedPart w x + mixedPart w y) ?_ ?_]
  · simp only [mixedTraceChar,map_add,Rat.cast_add,neg_add,charOne,Complex.ofReal_add,
      mul_add,add_mul,Complex.exp_add]
  · rw [map_add,add_sub_add_comm,completion_le]
    exact (Valued.v.map_add _ _).trans (max_le ((completion_le _ _).mp hx.1)
      ((completion_le _ _).mp hy.1))
  intro v hv
  rw [← FinitePlace.norm_embedding_eq,map_add,completion_le]
  apply (Valued.v.map_add _ _).trans
  exact max_le ((completion_le _ _).mp (by rw [FinitePlace.norm_embedding_eq]; exact hx.2 v hv))
    ((completion_le _ _).mp (by rw [FinitePlace.norm_embedding_eq]; exact hy.2 v hv))

theorem mixed_trace_char_one (w : P) (x : fieldAt w) (hx : ‖x‖ ≤ 1) :
    mixedTraceChar w x = 1 := by
  rw [mixed_trace_part_eval w x 0 (by simpa using hx) (by simp)]
  simp [charOne]

theorem mixed_trace_diagonal [IsTotallyReal F] (x : F) :
    mixedDomainChar mixedTraceChar (ι x) = 1 := by
  let T := (integral_cofinite (ι x,ι x)).toFinset
  let a := fun w : P => mixedPart w (finiteEmbedding w x)
  have hout (v : P) (hv : v ∉ T) : ‖finiteEmbedding v x‖ ≤ 1 := by
    apply (completion_le v.maximalIdeal _).mpr
    by_contra h
    exact hv ((integral_cofinite (ι x,ι x)).mem_toFinset.mpr (fun h' => h h'.1))
  have hsum (v : P) (B : Finset P) (hv : v ∉ B) :
      finiteEmbedding v (∑ w ∈ B, a w) ∈ v.maximalIdeal.adicCompletionIntegers F := by
    rw [map_sum]
    refine sum_mem fun w hw => (completion_le v.maximalIdeal _).mp ?_
    change ‖FinitePlace.embedding v.maximalIdeal (a w)‖ ≤ 1
    rw [FinitePlace.norm_embedding_eq]
    exact (mixed_principal_part w (finiteEmbedding w x)).choose_spec.2 v
      (fun e => hv (e.symm ▸ hw))
  have hi (v : P) : v (x - ∑ w ∈ T, a w) ≤ 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    change ‖finiteEmbedding v (x - ∑ w ∈ T, a w)‖ ≤ 1
    rw [completion_le]
    by_cases hv : v ∈ T
    · rw [← add_sum_erase T a hv,← sub_sub,map_sub (finiteEmbedding v),map_sub (finiteEmbedding v)]
      exact (Valued.v.map_sub _ _).trans (max_le
        ((completion_le _ _).mp (mixed_principal_part v (finiteEmbedding v x)).choose_spec.1)
        (hsum v _ (by simp)))
    rw [map_sub]
    exact (Valued.v.map_sub _ _).trans (max_le ((completion_le _ _).mp (hout v hv)) (hsum v T hv))
  have hreal (j : InfinitePlace F) :
      archCoord j ((ι x).1 j) = arch IsTotallyReal.isReal x j :=
    InfinitePlace.Completion.extensionEmbedding_of_isReal_coe (IsTotallyReal.isReal j) x
  rw [mixedDomainChar,finprod_eq_prod_of_mulSupport_subset (fun w : P => mixedTraceChar w ((ι x).2 w.maximalIdeal)) (s:=T)
    (fun v hv => Classical.byContradiction fun h => hv (mixed_trace_char_one v _ (hout v h)))]
  change (∏ w ∈ T, charOne (-(Algebra.trace ℚ F (a w) : ℝ))) *
    (∏ j, charOne (archCoord j ((ι x).1 j))) = 1
  have hp {α : Type} (s : Finset α) (f : α → ℝ) :
      (∏ i ∈ s, charOne (f i)) = charOne (∑ i ∈ s, f i) := by
    simp only [charOne,Complex.ofReal_sum,mul_sum,sum_mul,Complex.exp_sum]
  simp_rw [hreal]
  rw [hp,hp,arch_trace,sum_neg_distrib,← Rat.cast_sum,← map_sum]
  have he := mixed_trace_integral _ hi
  rw [map_sub,Rat.cast_sub,sub_eq_add_neg,add_comm] at he
  unfold charOne at *
  rw [Complex.ofReal_add,mul_add,add_mul,Complex.exp_add] at he
  exact he

end QuadraticTwists.Hilbert.Hecke
