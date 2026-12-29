import HilbertAdelicHaar

/-! A compact integral subgroup and a countable exhaustion by scalar
dilates. No finiteness assumption on the adelic Haar measure is needed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain HeightOneSpectrum MeasureTheory
open scoped Classical nonZeroDivisors
variable (F : Type) [Field F] [NumberField F]
local notation "Af" => FiniteAdeleRing (𝓞 F) F
local notation "Q" => HeightOneSpectrum (𝓞 F)
attribute [local instance] localProper

def integralAdeles : Set Af := {x | ∀ v : Q, x v ∈ v.adicCompletionIntegers F}

theorem integral_compact : IsCompact (integralAdeles F) := by
  let R := fun v : Q => v.adicCompletion F
  let S := fun v : Q => (v.adicCompletionIntegers F : Set (R v))
  haveI : ∀ v, CompactSpace (S v) := by
    intro v
    apply isCompact_iff_compactSpace.mp
    unfold S
    rw [integral_ball]
    exact isCompact_closedBall _ _
  have h := isCompact_range (RestrictedProduct.isEmbedding_structureMap
    (R := R) (A := S) (𝓕 := Filter.cofinite)).continuous
  rw [RestrictedProduct.range_structureMap] at h
  exact h

theorem integral_open : IsOpen (integralAdeles F) :=
  RestrictedProduct.isOpen_forall_mem (fun v : Q =>
    (show IsOpen (v.adicCompletionIntegers F : Set (v.adicCompletion F)) from
      Valued.valuationSubring_isOpen _))

theorem clear_finite (x : Af) : ∃ d : 𝓞 F, d ≠ 0 ∧
    algebraMap (𝓞 F) Af d * x ∈ integralAdeles F := by
  have aux (s : Finset Q) : ∃ d : 𝓞 F, d ≠ 0 ∧ ∀ v ∈ s,
      algebraMap (𝓞 F) (v.adicCompletion F) d * x v ∈ v.adicCompletionIntegers F := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,one_ne_zero,by simp⟩
    | @insert w s hw ih =>
      obtain ⟨a,ha,he⟩ := ih
      obtain ⟨b,hb,hx⟩ := adicCompletion.mul_nonZeroDivisor_mem_adicCompletionIntegers w (x w)
      refine ⟨a*b,mul_ne_zero ha (nonZeroDivisors.ne_zero hb),?_⟩
      intro v hv
      rw [map_mul,mul_assoc]
      rcases Finset.mem_insert.mp hv with rfl|hv
      · rw [mul_comm _ (x v)]
        exact mul_mem (coe_mem_adicCompletionIntegers v a) hx
      rw [mul_left_comm]
      exact mul_mem (coe_mem_adicCompletionIntegers v b) (he v hv)
  have hs := Filter.eventually_cofinite.mp x.2
  obtain ⟨d,hd,h⟩ := aux hs.toFinset
  refine ⟨d,hd,?_⟩
  intro v
  by_cases hv : x v ∈ v.adicCompletionIntegers F
  · exact mul_mem (coe_mem_adicCompletionIntegers v d) hv
  exact h v (hs.mem_toFinset.mpr hv)

theorem finite_sigma [Countable F] : SigmaCompactSpace Af := by
  let s := fun d : F => (fun y => algebraMap F Af d * y) '' integralAdeles F
  apply SigmaCompactSpace.of_countable (Set.range s) (Set.countable_range _)
  · rintro _ ⟨d,rfl⟩
    exact (integral_compact F).image (continuous_const.mul continuous_id)
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨d,hd,he⟩ := clear_finite F x
  have hn : (d:F) ≠ 0 := by simpa using hd
  refine Set.mem_sUnion.mpr ⟨_,⟨(d:F)⁻¹,rfl⟩,_,he,?_⟩
  change algebraMap F Af (d:F)⁻¹ * (algebraMap F Af (d:F) * x) = x
  rw [← mul_assoc,← map_mul,inv_mul_cancel₀ hn,map_one,one_mul]

end QuadraticTwists.Hilbert.Hecke
