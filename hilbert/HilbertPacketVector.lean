import HilbertPacketAction

/-! §24. Pass from the unweighted positive-exponent vector action
(Knightly–Li, Proposition 4.4) to the spherical matrix coefficient.
At exponent zero only unit norm and level-zero fixedness are needed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped InnerProductSpace
attribute [local instance] projMeas projBorel sphericalHaar_finite
variable {F X : Type} [Field F] [NumberField F]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

theorem PacketSpherical.of_vector (w : FinitePlace F) (ρ : ProjectiveAt w → X → X)
    (v : X) (hv : ‖v‖ = 1) (hc : Continuous (fun g => ρ g v))
    (fixed : ∀ m, levelRep w 0 m → ρ (projAt w m) v = v)
    (x : ℝ) (r : ℕ)
    (kl : 0 < r → ∃ α β : ℂ, α*β=1 ∧ α+β=(x:ℂ) ∧
      (∫ g in sphericalSet w r, ρ g v ∂sphericalHaar w) =
        ((↑((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)^((r:ℝ)/2)):ℂ)*satakeSum α β r) • v) :
    PacketSpherical w (fun g => ⟪v,ρ g v⟫_ℂ) x r := by
  have hn : ⟪v,v⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K,hv]
  refine ⟨continuous_const.inner hc,fun m hm => ?_,?_⟩
  · rw [fixed m hm,hn]
  intro hr
  obtain ⟨α,β,hab,hs,he⟩ := kl hr
  refine ⟨α,β,hab,hs,?_⟩
  letI : T2Space (LocalPGL (fieldAt w)) := localPGLHausdorff
  letI : T2Space (ProjectiveAt w) := (pglAtHomeo w).isEmbedding.t2Space
  have hi : IntegrableOn (fun g => ρ g v) (sphericalSet w r) (sphericalHaar w) :=
    ContinuousOn.integrableOn_compact (spherical_set_compact w r) hc.continuousOn
  exact (integral_inner (𝕜:=ℂ) hi v).trans (by rw [he,inner_smul_right,hn,mul_one])

end QuadraticTwists.Hilbert.Hecke
