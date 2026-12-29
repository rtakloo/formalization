import HilbertMixedWeylScalar
import HilbertMixedWeylJoint

/-! §§23 and 25. The direct Weyl Fourier value and its translated
exceptional cell with the self-dual additive normalization. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
variable {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)
local notation "K" => fieldAt w
local notation "M" => ambientKirillov w L.D L.ψ L.P L.h L.H
local notation "R" => ambientRealization w L.D L.ψ L.P L.h L.H
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
set_option maxHeartbeats 900000


local notation "μ" => localHaar w.maximalIdeal

theorem mixed_weyl_fourier {label : L.D.Ω → LocalLabel} {x : L.D.Ω → ℝ}
  (D : LocalFamily w L.D L.ψ L.P L.h L.H label x)
  (unram : ∀ σ, (label σ).1 = 0 → ∃ α β : ℂ, ‖α‖ = 1 ∧ α*β = 1 ∧
    (D.table σ).table.b = (α+β) * (Real.sqrt q:ℂ)⁻¹) (hc : BallConductor (F:=F) w τ d) :
    (∫ u, L.ψ u * (∫ y, mixedOriginal w L (mixedMatrix y⁻¹ (some 0) u) ∂L.P.ν) ∂μ) =
      (↑((1-q⁻¹)⁻¹):ℂ) * (∫ y, mixedOriginal w L (mixedMatrix y⁻¹ (some 0) 0) ∂L.P.ν) := by
  have h := place_normalized_character w L hc
  rw [(mixed_weyl_scalar w L D unram hc).2.2]
  simp_rw [fun u => (mixed_weyl_direct w L D unram u).2]
  exact mixed_fourier w L.ψ h (conductor_character w h).1 _

theorem mixed_weyl_exceptional {label : L.D.Ω → LocalLabel} {x : L.D.Ω → ℝ}
  (D : LocalFamily w L.D L.ψ L.P L.h L.H label x)
  (unram : ∀ σ, (label σ).1 = 0 → ∃ α β : ℂ, ‖α‖ = 1 ∧ α*β = 1 ∧
    (D.table σ).table.b = (α+β) * (Real.sqrt q:ℂ)⁻¹) (hc : BallConductor (F:=F) w τ d) :
    Integrable (mixedExcluded w L 0) (mixedMeasure w L) ∧
    (∫ p, mixedExcluded w L 0 p ∂mixedMeasure w L) =
      (↑(Real.sqrt (q ^ d)) : ℂ) * (↑((1-q⁻¹)⁻¹) *
        (∫ σ, (L.B.A σ:ℂ) * (labelSign (label σ).2:ℂ) ∂L.pl)) := by
  have h := place_normalized_character w L hc
  obtain ⟨hi,he⟩ := mixed_weyl_joint w L hc
  refine ⟨hi,he.trans (congrArg (_ * ·) ?_)⟩
  simp_rw [fun u => (mixed_weyl_spectral w L D unram u).2.2]
  exact mixed_fourier w L.ψ h (conductor_character w h).1 _

theorem mixed_weyl_unshifted (hc : BallConductor (F:=F) w τ d) :
    let g := fun p : K × K => L.ψ p.2 * mixedOriginal w L (mixedMatrix p.1 (some 0) p.2)
    Measurable g ∧ Integrable g (L.P.ν.prod μ) := by
  let N : TracePlace w L.ψ 0 :=
    ⟨L.D,L.ψ,L.P,L.h,L.H,L.homeo,L.pl,L.hp,L.B,1,by simp,by simp,L.dilate⟩
  have h := place_normalized_character w L hc
  have hm := mixed_excluded_measurable w N h 0
  have hi := (mixed_weyl_joint w N h).1
  have he : mixedExcluded w N 0 = fun p : K × K =>
      L.ψ p.2 * mixedOriginal w L (mixedMatrix p.1 (some 0) p.2) := by
    have hr : rowScale (1:K) 1 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rowScale]
    funext p
    unfold mixedExcluded
    change L.ψ p.2 * mixedOriginal w N (mixedMatrix p.1 (some 0) p.2 * rowScale 1 1) = _
    rw [hr,mul_one]
    rfl
  rw [he] at hm hi
  have hv : mixedMeasure w N = L.P.ν.prod μ := by
    simp [mixedMeasure,differentScale,N]
  rw [hv] at hi
  exact ⟨hm,hi⟩

theorem mixed_weyl_direct_joint {label : L.D.Ω → LocalLabel} {x : L.D.Ω → ℝ}
  (D : LocalFamily w L.D L.ψ L.P L.h L.H label x)
  (unram : ∀ σ, (label σ).1 = 0 → ∃ α β : ℂ, ‖α‖ = 1 ∧ α*β = 1 ∧
    (D.table σ).table.b = (α+β) * (Real.sqrt q:ℂ)⁻¹) (hc : BallConductor (F:=F) w τ d) :
    Integrable (fun p : K × K => L.ψ p.2 *
      mixedOriginal w L (mixedMatrix p.1⁻¹ (some 0) p.2)) (L.P.ν.prod μ) := by
  let g := fun p : K × K => L.ψ p.2 * mixedOriginal w L (mixedMatrix p.1 (some 0) p.2)
  obtain ⟨hm,hi⟩ := mixed_weyl_unshifted w L hc
  have hm' := hm.comp (show Measurable (fun p : K × K => (p.1⁻¹,p.2)) from
    measurable_fst.inv.prodMk measurable_snd)
  apply (integrable_prod_iff' hm'.aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall (fun u =>
    (mixed_weyl_direct w L D unram u).1.const_mul (L.ψ u)),?_⟩
  refine ((integrable_prod_iff' hi.aestronglyMeasurable).mp hi).2.congr ?_
  refine Filter.Eventually.of_forall fun u => ?_
  have hr (k : ℤ) (z y : K) (hz : ‖z‖ = q^k) (hy : ‖y‖ = q^k) :
      g (z,u) = g (y,u) := by
    dsimp only [g]
    rw [(mixed_weyl_inversion w L u z).2,(mixed_weyl_inversion w L u y).2]
    apply congrArg (L.ψ u * ·)
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun σ => ?_
    dsimp only
    rw [mixed_weyl_profile w L σ u (D.table σ) (D.fricke σ) (D.compatible σ) k z hz,
      mixed_weyl_profile w L σ u (D.table σ) (D.fricke σ) (D.compatible σ) k y hy]
  have hg : Integrable (fun z => g (z,u)) L.P.ν :=
    (mixed_weyl_spectral w L D unram u).2.1.const_mul (L.ψ u)
  have he := (mixed_shell_inverse w L (fun z => (↑‖g (z,u)‖ : ℂ))
    (by simp [g,mixedOriginal,mixedMatrix_det]) hg.norm.ofReal
    (fun k z y hz hy => by dsimp only; rw [hr k z y hz hy])).2
  rw [integral_complex_ofReal,integral_complex_ofReal,Complex.ofReal_inj] at he
  exact he.symm

theorem mixed_weyl_wt {label : L.D.Ω → LocalLabel} {x : L.D.Ω → ℝ}
  (D : LocalFamily w L.D L.ψ L.P L.h L.H label x)
  (unram : ∀ σ, (label σ).1 = 0 → ∃ α β : ℂ, ‖α‖ = 1 ∧ α*β = 1 ∧
    (D.table σ).table.b = (α+β) * (Real.sqrt q:ℂ)⁻¹) (hc : BallConductor (F:=F) w τ d) :
    (∫ y, ∫ u, L.ψ u * mixedOriginal w L (mixedMatrix y⁻¹ (some 0) u) ∂μ ∂L.P.ν) =
      (↑((1-q⁻¹)⁻¹):ℂ) * (∫ y, mixedOriginal w L (mixedMatrix y⁻¹ (some 0) 0) ∂L.P.ν) := by
  have hi := mixed_weyl_direct_joint w L D unram hc
  rw [← integral_prod _ hi,integral_prod_symm _ hi]
  simp_rw [integral_const_mul]
  exact mixed_weyl_fourier w L D unram hc

end QuadraticTwists.Hilbert.Hecke
