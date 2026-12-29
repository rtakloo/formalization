import HilbertConductorSelection
import HilbertCommonProducts

/-! §23. Realize the joint multiplier by one smooth compact test.
The quantification over representations occurs after choosing the
function. Twisting the group test is multiplication by the determinant
character, via the given unitary intertwiner. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Finset
open scoped Classical
variable (D : TestDual) (label : D.Ω → LocalLabel) (x : D.Ω → ℝ) (h : ∀ σ, D.X σ)
  (S : ∀ σ, ShellOperators (h σ) (label σ).1 (x σ:ℂ) (labelSign (label σ).2:ℂ))

structure CommonTests : Prop where
  cutoff : ∀ r, 1 ≤ r → (fun σ => (S σ).E r) ∈ testSpace D
  companion : (fun σ => (S σ).V) ∈ testSpace D
  fricke : ∀ r, twoSidedAverage D (fun σ => (S σ).J r)

theorem common_shell (H : CommonTests D label x h S) (m : ℕ) (hm : 0 < m) (u : LocalLabel) :
    (fun σ => shellOp (S σ) m u) ∈ testSpace D := by
  let E := fun r σ => (S σ).E r
  let V := fun σ => (S σ).V
  let J := fun r σ => (S σ).J r
  let η := (labelSign u.2:ℂ)
  have low := common_low_polynomials D (H.cutoff 1 le_rfl) H.companion m hm η
  by_cases h0 : u.1 = 0
  · by_cases hs : u.2 = true
    · have e : (fun σ => shellOp (S σ) m u) = E 1 - V^(2*m) := by
        funext σ
        simp only [shellOp,h0,hs,if_true,Pi.sub_apply,Pi.pow_apply,E,V]
      rw [e]
      exact low.1
    have e : (fun σ => shellOp (S σ) m u) = 0 := by
      funext σ
      simp [shellOp,h0,hs]
    rw [e]
    exact (testSpace D).zero_mem
  by_cases h1 : u.1 = 1
  · have e : (fun σ => shellOp (S σ) m u) = (2:ℂ)⁻¹ • (V^(2*m) * (E 1 + η • V)) := by
      funext σ
      simp only [shellOp,Nat.one_ne_zero,h0,h1,if_true,if_false,Pi.smul_apply,Pi.add_apply,Pi.mul_apply,
        Pi.pow_apply,E,V,η]
    rw [e]
    exact low.2
  let A := E u.1 - E (u.1-1)
  have ha : A ∈ testSpace D :=
    (testSpace D).sub_mem (H.cutoff _ (by omega)) (H.cutoff _ (by omega))
  have e : (fun σ => shellOp (S σ) m u) = (2:ℂ)⁻¹ • (A * (1 + η • J u.1) * A) := by
    funext σ
    simp only [shellOp,h0,h1,if_false]
    rfl
  rw [e,mul_add,mul_one,mul_smul_comm]
  exact (testSpace D).smul_mem _ (common_product D
    ((testSpace D).add_mem ha ((testSpace D).smul_mem _ ((H.fricke u.1) _ ha).2)) ha)

variable (twist : D.Ω → D.Ω) (V : ∀ σ, D.X σ ≃ₗᵢ[ℂ] D.X (twist σ))
  (M : FamilyOp D)

theorem common_pull (χ : D.G → ℂ) (hc : IsLocallyConstant χ)
    (hv : ∀ σ g v, D.ρ (twist σ) g (V σ v) = χ g • V σ (D.ρ σ g v))
    {A : FamilyOp D} (ha : A ∈ testSpace D) :
    (fun σ => pullOperator (V σ) (A (twist σ))) ∈ testSpace D := by
  obtain ⟨f,hf,he⟩ := ha
  refine ⟨f * χ,⟨hf.1.mul hc,hf.2.mul_right⟩,fun σ v => ?_⟩
  change (V σ).symm.toContinuousLinearEquiv (A (twist σ) (V σ v)) = _
  rw [he,← (V σ).symm.toContinuousLinearEquiv.integral_comp_comm]
  apply integral_congr_ae
  filter_upwards with g
  rw [hv,Pi.mul_apply,mul_smul,map_smul,map_smul]
  exact congrArg (fun z => f g • χ g • z) ((V σ).symm_apply_apply _)

theorem common_joint (H : CommonTests D label x h S)
    (χ : D.G → ℂ) (hc : IsLocallyConstant χ)
    (hv : ∀ σ g v, D.ρ (twist σ) g (V σ v) = χ g • V σ (D.ρ σ g v))
    (ha : twoSidedAverage D M) (m : ℕ) (hm : 0 < m) (T : Finset JointLabel) :
    (fun σ => jointOperator (p:=twistPair label twist σ) (V σ) (M σ)
      (S σ) (S (twist σ)) m T) ∈ testSpace D := by
  let A := fun u σ => shellOp (S σ) m u
  let B := fun u σ => pullOperator (V σ) (A u (twist σ))
  have he : (fun σ => jointOperator (p:=twistPair label twist σ) (V σ) (M σ)
      (S σ) (S (twist σ)) m T) = ∑ u ∈ T, A u.1 * (M * B u.2 * M) := by
    funext σ
    rw [sum_apply]
    rfl
  rw [he]
  apply (testSpace D).sum_mem
  intro u _
  have hs := common_shell D label x h S H m hm
  have hb : B u.2 ∈ testSpace D := common_pull D twist V χ hc hv (hs u.2)
  exact common_product D (hs u.1) (ha _ (ha _ hb).1).2

end QuadraticTwists.Hilbert.Hecke
