import HilbertMixedTorus

/-! §23. Exact shell integration with a zero extension at the origin. -/
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
open scoped Classical

theorem mixed_shell_integral {X : Type} [Zero X] [MeasurableSpace X]
    (ν : Measure X) (S : ℤ → Set X) (hm : ∀ k, MeasurableSet (S k))
    (hd : Pairwise fun i j => Disjoint (S i) (S j))
    (hc : (⋃ k, S k) = {0}ᶜ) (hv : ∀ k, ν (S k) = 1)
    (f : X → ℂ) (a : ℤ → ℂ) (h0 : f 0 = 0)
    (ha : ∀ k, ∀ z ∈ S k, f z = a k) (hs : Summable fun k => ‖a k‖) :
    Integrable f ν ∧ (∫ z, f z ∂ν) = ∑' k, a k := by
  have hi (k) : IntegrableOn f (S k) ν := by
    refine (integrableOn_congr_fun (g := fun _ => a k) (fun z hz => ha k z hz) (hm k)).mpr ?_
    rw [integrableOn_const,hv]
    simp
  have hn (k) : (∫ z in S k, ‖f z‖ ∂ν) = ‖a k‖ := by
    rw [setIntegral_congr_fun (g := fun _ => ‖a k‖) (hm k)
      (fun z hz => congrArg norm (ha k z hz)),setIntegral_const,measureReal_def,hv]
    simp
  have hu := integrableOn_iUnion_of_summable_integral_norm hi (by simp_rw [hn]; exact hs)
  have he : (⋃ k, S k).indicator f = f := by
    rw [hc]
    funext z
    by_cases hz : z = 0 <;> simp [hz,h0]
  have hm' := MeasurableSet.iUnion hm
  have hi' := hu.integrable_indicator hm'
  rw [he] at hi'
  have ht := (hasSum_integral_iUnion hm hd hu).tsum_eq
  have hk (k) : (∫ z in S k, f z ∂ν) = a k := by
    rw [setIntegral_congr_fun (g := fun _ => a k) (hm k)
      (fun z hz => ha k z hz),setIntegral_const,measureReal_def,hv]
    simp
  simp_rw [hk] at ht
  rw [← integral_indicator hm',he] at ht
  exact ⟨hi',ht.symm⟩

end QuadraticTwists.Hilbert.Hecke
