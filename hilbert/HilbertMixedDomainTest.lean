import HilbertMixedDomainCells
import HilbertMixedTestMatch
import HilbertMellinClass

/-! §25, lines 5669–5678. Project the single translated Euler test
from the quotient integral. The product contains the character once. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter Finset Oscillation
open scoped Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "ι" => algebraMap F U
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F

theorem mixed_domain_proj {k : Type} [Field k] (π : U →+* k) (e : F →+* k)
    (he : ∀ x, π (ι x) = e x) (δ : Option F) (p : Uˣ × U) (D : Uˣ) :
    π.mapMatrix (mixedOrbitMatrix ι p.1 (mixedCell δ) p.2 D) =
      mixedMatrix (π p.1.val) (δ.map e) (π p.2) * rowScale (π D.val) 1 := by
  have hi : π (p.1⁻¹).val = (π p.1.val)⁻¹ := by
    change (Units.map π.toMonoidHom p.1⁻¹).val = ((Units.map π.toMonoidHom p.1).val)⁻¹
    rw [map_inv,Units.val_inv_eq_inv_val]
  have hc : π.mapMatrix ((ι).mapMatrix (mixedCell δ)) = mixedCell (δ.map e) := by
    cases δ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [mixedCell,mixed,RingHom.mapMatrix_apply,he]
  rw [mixedOrbitMatrix,map_mul,map_mul,map_mul,hc,mixedMatrix]
  congr 1
  · congr 1
    · congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply,rowScale,hi]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply,unip]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply,rowScale]

variable {S : Set (Ideal (𝓞 F))} {K : ℝ} (r : Places S K → ℕ)
variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))

theorem mixed_matrix_support (δ : Option F) (p : Uˣ × U) (D : Uˣ) :
    (Function.mulSupport fun w => finiteTest r E (originalTests E τ L) w
      (matrixFinite w (mixedOrbitMatrix ι p.1 (mixedCell δ) p.2 D))).Finite := by
  let M := mixedOrbitMatrix ι p.1 (mixedCell δ) p.2 D
  have he : ∀ᶠ w : P in cofinite, ∀ i j, ‖matrixFinite w M i j‖ ≤ 1 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [eventually_cofinite.mpr (integral_cofinite (M i j,0))] with w hw
    exact (completion_le w.maximalIdeal _).mpr hw.1
  have hf : ∀ᶠ w : P in cofinite, finiteTest r E (originalTests E τ L) w (matrixFinite w M) = 1 := by
    have avoid (T : Finset P) : ∀ᶠ w : P in cofinite, w ∉ T := by
      rw [eventually_cofinite]
      simpa using T.finite_toSet
    filter_upwards [he,mellinFinite_norm p.1,mellinFinite_norm D,
      avoid E,
      avoid ((univ : Finset (Places S K)).image goodPlace)]
      with w hw hz hd hE hG
    have hg : ¬ ∃ q : Places S K, goodPlace q = w :=
      fun ⟨q,hq⟩ => hG (mem_image.mpr ⟨q,mem_univ _,hq⟩)
    have hm : integralMatrix w (matrixFinite w M) 0 := by
      refine ⟨1,?_,fun i j => by rw [one_mul]; exact hw i j⟩
      have hh : matrixFinite w M = mixedMatrix (mellinFiniteUnit w p.1).val
          (δ.map (finiteEmbedding w)) (finiteAxisCoord w p.2) * rowScale (mellinFiniteUnit w D).val 1 :=
        mixed_domain_proj (finiteAxisCoord w) (finiteEmbedding w) (fun _ => rfl) δ p D
      rw [hh,Matrix.det_mul,mixedMatrix_det,norm_mul,norm_inv,hz]
      simp [rowScale,Matrix.det_fin_two,hd]
    rw [finiteTest,if_neg (show w ∉ E from hE),dif_neg hg,sphericalMatrix,if_pos hm]
    simp [shellWeight]
  exact eventually_cofinite.mp hf

variable [IsTotallyReal F]
theorem mixed_domain_test (n : V → ℕ) (D : Uˣ)
    (hd : ∀ w, finiteAxisCoord w D.val = finiteDelta E τ L w)
    (hr : ∀ j, realAxisCoord j D.val = 1)
    (ψ : U → ℂ) (hc : ∀ w ∉ E, ∀ y ∈ w.maximalIdeal.adicCompletionIntegers F, τ w y = 1)
    (hp : ∀ y, ψ y = (∏ᶠ w, τ w (y.2 w.maximalIdeal)) * ∏ j, charOne (archCoord j (y.1 j)))
    (δ : Option F) (p : Uˣ × U) :
    mixedDomainTerm ψ (eulerTest n r E (originalTests E τ L)) D δ p =
      (∏ᶠ w : P, mixedTestAt E τ L r w (δ.map (FinitePlace.embedding w.maximalIdeal))
        ((mellinFiniteUnit w p.1).val,finiteAxisCoord w p.2)) *
        ∏ j : V, charOne (realAxisCoord j p.2) * realProjector (n j)
          (mixedMatrix (mellinRealUnit j p.1).val (δ.map (realEmbedding j)) (realAxisCoord j p.2)) := by
  have hχ : (Function.mulSupport fun w => τ w (p.2.2 w.maximalIdeal)).Finite := by
    refine (E.finite_toSet.union (integral_cofinite (p.2,0))).subset ?_
    intro w hw
    by_cases he : w ∈ E
    · exact Or.inl he
    exact Or.inr (fun h => hw (hc w he _ h.1))
  rw [mixedDomainTerm,hp,eulerTest,mul_mul_mul_comm,
    ← finprod_mul_distrib hχ (mixed_matrix_support r E τ L δ p D),← prod_mul_distrib]
  congr 1
  · apply finprod_congr
    intro w
    rw [mixedTestAt,← hd]
    exact congrArg (fun M => τ w (finiteAxisCoord w p.2) * finiteTest r E (originalTests E τ L) w M)
      (mixed_domain_proj (finiteAxisCoord w) (finiteEmbedding w) (fun _ => rfl) δ p D)
  apply prod_congr rfl
  intro j _
  have h := mixed_domain_proj (realAxisCoord j) (realEmbedding j)
    (InfinitePlace.Completion.extensionEmbedding_of_isReal_coe (IsTotallyReal.isReal j)) δ p D
  have ho : rowScale (1:ℝ) 1 = 1 := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [rowScale]
  rw [hr,ho,mul_one] at h
  exact congrArg (fun M => charOne (realAxisCoord j p.2) * realProjector (n j) M) h

end QuadraticTwists.Hilbert.Hecke
