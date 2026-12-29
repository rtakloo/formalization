import HilbertAdjointCombinedTable
import HilbertAdjointImagePole

/-! §29, lines 6736–6752. Use the full exceptional Rankin
determinants themselves to compute the deleted residue. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter Finset
open scoped Classical Topology
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

theorem adjoint_deletion_det (E : Finset P) (β : P × Fin 3 → ℂ) (D : P → ℂ → ℂ)
    (fac : ∀ w ∈ E, (D w (adjointPrimePower w 1))⁻¹ =
      (1-adjointPrimePower w 1)⁻¹ * adjointTriple β w 1) :
    adjointDeletion E β 1 = ∏ w ∈ E, (1-(Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)⁻¹)⁻¹ *
      D w (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)⁻¹ := by
  unfold adjointDeletion
  rw [Finset.prod_product]
  refine Finset.prod_congr rfl ?_
  intro w hw
  have hq : 1 < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have nz : (1:ℂ) - (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)⁻¹ ≠ 0 := by
    have h := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)
    simpa using Complex.ofReal_ne_zero.mpr h.ne'
  have h := congrArg Inv.inv (fac w hw)
  unfold adjointTriple at h
  simp only [mul_inv, inv_inv] at h
  have pw : adjointPrimePower w 1 = (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)⁻¹ := by
    simp [adjointPrimePower, Complex.cpow_neg]
  rw [← pw] at nz
  rw [← pw, h, inv_mul_cancel_left₀ nz]

variable [IsTotallyReal F]
local notation "V" => InfinitePlace F
theorem adjoint_intrinsic_pole (E : Finset P) (a : P → ℂˣ)
    (ha : ∀ w ∉ E, ‖(a w : ℂ)‖ = 1)
    (D : P → ℂ → ℂ)
    (models : ∀ w ∈ E, ∃ (I : Type) (ρ : I → M) (N : M) (g : Mˣ)
      (hi : ∀ i, ∃ j, (↑g⁻¹ : M) * ρ i * (g : M) = ρ j)
      (back : (↑g⁻¹ : M) * N * (g : M) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ) • N),
      IsNilpotent N ∧
      (N = 0 → ∃ (S : Mˣ) (d : Fin 2 → ℂ),
        (S : M) * (g : M) * (↑S⁻¹ : M) = Matrix.diagonal d ∧ ∀ i, ‖d i‖ = 1) ∧
      ∀ x : ℂ, D w x = LinearMap.det (LinearMap.id - x •
        adjointFrobeniusOn g _ (adjoint_frobenius_kernel ρ N g hi ⟨_,back⟩)))
    (n : V → ℕ) (R : ℂ → ℂ) (c : ℂ) (hm : MeromorphicAt R 1)
    (ho : hm.order = ((-1 : ℤ) : WithTop ℤ))
    (matchR : ∀ᶠ s in 𝓝[{s : ℂ | 1 < s.re}] 1,
      R s = Complex.exp (c*s) *
        ((∏' w : P, if w ∈ E then (D w (adjointPrimePower w s))⁻¹
          else (1-adjointPrimePower w s)⁻¹ * adjointEulerFactor w (a w) s) *
          (Complex.Gammaℝ s ^ Fintype.card V *
            adjointGammaFactor (fun v => n v + 1) s))) :
    let A := limUnder (𝓝[≠] (1 : ℂ)) (fun s => (s-1)*R s) / Complex.exp c /
      adjointGammaFactor (fun v => n v + 1) 1 / (idealClassResidue F : ℂ) *
      ∏ w ∈ E, (1-(Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)⁻¹)⁻¹ *
        D w (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)⁻¹
    (A.re : ℂ) = A ∧ 0 < A.re ∧ adjointRayValue E (fun w => adjointTraceSq (a w)) A := by
  have loc (w : P) (hw : w ∈ E) :
      ∃ b : Fin 3 → ℂ, (∀ i, ‖b i‖ ≤ 1) ∧
        ∀ β : P × Fin 3 → ℂ, (∀ i, β (w,i) = b i) → ∀ s : ℂ,
          (D w (adjointPrimePower w s))⁻¹ =
            (1-adjointPrimePower w s)⁻¹ * adjointTriple β w s := by
    obtain ⟨I,ρ,N,g,hi,back,nil,temp,det⟩ := models w hw
    obtain ⟨b,bound,fac⟩ := adjoint_bounded_local w ρ N g hi nil back temp
    refine ⟨b,bound,fun β eq s => ?_⟩
    rw [det, fac β eq s]
  choose b bound fac using loc
  let β : P × Fin 3 → ℂ := fun j => if h : j.1 ∈ E then b j.1 h j.2
    else ![(a j.1 : ℂ)^2, ((a j.1 : ℂ)^2)⁻¹, 1] j.2
  have eq (w : P) (hw : w ∈ E) (i : Fin 3) : β (w,i) = b w hw i := by
    simp [β,hw]
  have hb : ∀ j, j.1 ∈ E → ‖β j‖ ≤ 1 := by
    rintro ⟨w,i⟩ hw
    rw [eq w hw]
    exact bound w hw i
  have ht : adjointTripleMatch E a β := by
    intro w hw
    exact ⟨Equiv.refl _, by simp [β,hw]⟩
  rw [← adjoint_deletion_det E β D (fun w hw => fac w hw β (eq w hw) 1)]
  apply adjoint_image_pole ha hb ht n R c hm ho
  filter_upwards [matchR] with s hs
  rw [hs]
  congr 2
  apply tprod_congr
  intro w
  by_cases hw : w ∈ E
  · rw [if_pos hw, fac w hw β (eq w hw) s]
  · rw [if_neg hw, adjoint_triple_good E ht w hw s]

end QuadraticTwists.Hilbert.Hecke
