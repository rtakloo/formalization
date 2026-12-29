import HilbertHarmonicTraceFreeWD
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! §29, lines 6879–6889. Alternating duality for determinant-one
inertia keeps the fixed kernel ranks, including the wild terms. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Matrix Module Finset
open scoped Classical
set_option maxHeartbeats 4000000
local notation "V" => adjointSpace 2
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

def harmonicAlternating : M := !![0,1;-1,0]

theorem harmonic_alternating_bijective : Function.Bijective (toLin' harmonicAlternating) := by
  have sq : harmonicAlternating * harmonicAlternating = -(1 : M) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [harmonicAlternating, Matrix.mul_apply, Fin.sum_univ_two]
  have h (x : V) : toLin' harmonicAlternating (toLin' harmonicAlternating x) = -x := by
    rw [← LinearMap.comp_apply,← toLin'_mul,sq,map_neg,toLin'_one]
    rfl
  refine ⟨fun x y he => neg_injective (by rw [← h x,← h y,he]),fun y => ⟨-toLin' harmonicAlternating y,?_⟩⟩
  rw [map_neg,h,neg_neg]

theorem harmonic_alternating_action (g : Mˣ) (hd : g.val.det = 1) :
    harmonicAlternating * g.val = (g⁻¹).valᵀ * harmonicAlternating := by
  have he : g.valᵀ * (harmonicAlternating * g.val) = harmonicAlternating := by
    rw [det_fin_two] at hd
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, transpose_apply] <;>
      simp [harmonicAlternating] <;> first | linear_combination hd | linear_combination -hd | ring
  simpa only [← mul_assoc,← transpose_mul,Units.mul_inv,transpose_one,one_mul] using
    (congrArg (fun a : M => (g⁻¹).valᵀ * a) he)

theorem harmonic_alternating_monodromy (N : M) (hn : trace N = 0) :
    harmonicAlternating * N = (-N)ᵀ * harmonicAlternating := by
  rw [trace_fin_two] at hn
  have h := eq_neg_of_add_eq_zero_right hn
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [harmonicAlternating, Matrix.mul_apply, Fin.sum_univ_two,h]

variable {G : Type} [Group G] (ρ : G →* Mˣ) (N : M)

theorem harmonic_alternating_rank (hd : ∀ g, (ρ g).val.det = 1) (hn : trace N = 0)
    (H : Subgroup G) :
    finrank ℂ (adjointFixedKernel (harmonicWDStandard ρ) (toLin' N) H) =
    finrank ℂ (adjointFixedKernel (harmonicWDDual ρ) (toLin' (-N)ᵀ) H) := by
  let S := adjointFixedKernel (harmonicWDStandard ρ) (toLin' N) H
  let T := adjointFixedKernel (harmonicWDDual ρ) (toLin' (-N)ᵀ) H
  let J := toLin' harmonicAlternating
  have bij : Function.Bijective J := harmonic_alternating_bijective
  have act (g : H) (x : V) :
      J (harmonicWDStandard ρ g.val x) = harmonicWDDual ρ g.val (J x) := by
    change toLin' harmonicAlternating (toLin' (ρ g.val).val x) =
      toLin' ((ρ g.val)⁻¹).valᵀ (toLin' harmonicAlternating x)
    rw [← LinearMap.comp_apply,← toLin'_mul,harmonic_alternating_action _ (hd _),
      toLin'_mul,LinearMap.comp_apply]
  have mon (x : V) : J (toLin' N x) = toLin' (-N)ᵀ (J x) := by
    dsimp only [J]
    rw [← LinearMap.comp_apply,← toLin'_mul,harmonic_alternating_monodromy N hn,
      toLin'_mul,LinearMap.comp_apply]
  have iff (x : V) : x ∈ S ↔ J x ∈ T := by
    constructor
    · intro h
      exact ⟨fun g => (act g x).symm.trans (congrArg J (h.1 g)),
        (mon x).symm.trans ((congrArg J h.2).trans (map_zero J))⟩
    intro h
    exact ⟨fun g => bij.1 ((act g x).trans (h.1 g)),
      bij.1 ((mon x).trans (h.2.trans (map_zero J).symm))⟩
  let f := (J.comp S.subtype).codRestrict T (fun x => (iff x).mp x.property)
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ h => Subtype.ext (bij.1 (congrArg Subtype.val h)),?_⟩
    intro y
    obtain ⟨x,hx⟩ := bij.2 y.val
    exact ⟨⟨x,(iff x).mpr (hx.symm ▸ y.property)⟩,Subtype.ext hx⟩
  exact (LinearEquiv.ofBijective f hf).finrank_eq

theorem harmonic_alternating_conductor (hd : ∀ g, (ρ g).val.det = 1) (hn : trace N = 0)
    (J : ℕ → Subgroup G) (r : ℕ) :
    adjointWDConductor (harmonicWDStandard ρ) (toLin' N) J r =
    adjointWDConductor (harmonicWDDual ρ) (toLin' (-N)ᵀ) J r := by
  have z : toLin' (0 : M) = (0 : Module.End ℂ V) := map_zero _
  have zd : toLin' (-(0 : M))ᵀ = (0 : Module.End ℂ V) := by rw [neg_zero,transpose_zero,z]
  have wild (H : Subgroup G) : finrank ℂ (adjointFixedKernel (harmonicWDStandard ρ) 0 H) =
      finrank ℂ (adjointFixedKernel (harmonicWDDual ρ) 0 H) := by
    have h := harmonic_alternating_rank ρ 0 hd (trace_zero _ _) H
    rw [z,zd] at h
    exact h
  simp only [adjointWDConductor,adjointFixedCodim,harmonic_alternating_rank ρ N hd hn,wild]

theorem harmonic_single_realization [Fintype G] (hd : ∀ g, (ρ g).val.det = 1)
    (hn : IsNilpotent N) (J : ℕ → Subgroup G) (r : ℕ) (B : ℝ)
    (standard : adjointWDConductor (harmonicWDStandard ρ) (toLin' N) J r ≤ B) :
    adjointWDRealization (harmonicTraceConductor ρ N J r) B := by
  have tr : trace N = 0 := isNilpotent_iff_eq_zero.mp (Matrix.isNilpotent_trace_of_isNilpotent hn)
  apply harmonic_trace_realization ρ N J r B standard
  rw [← harmonic_alternating_conductor ρ N hd tr]
  exact standard

end QuadraticTwists.Hilbert.Hecke
