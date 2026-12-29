import HilbertSinglePlace

/-! §25. Global norm and nontriviality from the actual finite product
and the archimedean phase. A single archimedean half-period suffices. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset
open scoped Classical
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F

theorem product_character (v : V) (E : Finset P) (ψ : U → ℂ) (τ : ∀ w : P, fieldAt w → ℂ)
    (hψ : ψ 0 = 1) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (h0 : ∀ w ∉ E, ∀ y ∈ w.maximalIdeal.adicCompletionIntegers F, τ w y = 1)
    (hp : ∀ y, ψ y = (∏ᶠ w, τ w (y.2 w.maximalIdeal)) * ∏ j, charOne (archCoord j (y.1 j))) :
    (∃ y, ψ y ≠ 1) ∧ ∀ z, ‖ψ z‖ = 1 := by
  constructor
  · have hreal : (∏ j : V, charOne (archCoord j 0)) = 1 := by simp [charOne]
    have he : (∏ᶠ w, τ w 0) = 1 := by
      have H : (∏ᶠ w, τ w 0) * (∏ j : V, charOne (archCoord j 0)) = 1 := (hp 0).symm.trans hψ
      rwa [hreal,mul_one] at H
    let y := fun j : V => if j = v then (1:ℝ)/2 else 0
    let x : U := (fun j => (archCoord j).symm (y j),0)
    have hx (j : V) : archCoord j (x.1 j) = y j := (archCoord j).apply_symm_apply _
    have hv : charOne (1/2) = -1 := by
      unfold charOne freq
      push_cast
      rw [show 2 * (Real.pi:ℂ) * (1/2) = Real.pi by ring,Complex.exp_pi_mul_I]
    refine ⟨x,?_⟩
    rw [hp,show (∏ᶠ w, τ w (x.2 w.maximalIdeal)) = 1 from he,one_mul,
      prod_eq_single_of_mem v (mem_univ v)]
    · rw [hx,show y v = 1/2 from if_pos rfl,hv]
      norm_num
    intro j _ hj
    rw [hx,show y j = 0 from if_neg hj]
    simp [charOne]
  intro z
  have hs : (Function.mulSupport fun w => τ w (z.2 w.maximalIdeal)).Finite := by
    refine (E.finite_toSet.union (integral_cofinite (z,0))).subset ?_
    intro w hw
    by_cases h : w ∈ E
    · exact Or.inl h
    exact Or.inr fun hx => hw (h0 w h _ hx.1)
  rw [hp,norm_mul,finprod_eq_prod_of_mulSupport_subset _ (s:=hs.toFinset)
    (fun _ h => hs.mem_toFinset.mpr h),norm_prod,norm_prod]
  simp [hτ,char_norm]

end QuadraticTwists.Hilbert.Hecke
