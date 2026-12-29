import HilbertHarmonicSphericalMass
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! §30, lines 6988–7008. Start the convolution polynomial at E₁ − V^(2m).
This incorporates the spherical approximant even in the constant term.
Every further multiplication uses the common smooth companion. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Polynomial
open scoped Classical
set_option maxHeartbeats 1400000

theorem harmonic_shell_polynomial (D : TestDual) (label : D.Ω → LocalLabel)
    (x : D.Ω → ℝ) (h : ∀ σ, D.X σ)
    (S : ∀ σ, ShellOperators (h σ) (label σ).1 (x σ:ℂ) (labelSign (label σ).2:ℂ))
    (H : CommonTests D label x h S) (m : ℕ) (hm : 0 < m) (a : ℝ) (p : ℝ[X]) :
    ∃ T : FamilyOp D, T ∈ testSpace D ∧ ∀ σ v, T σ v =
      (↑(localWeight m (x σ) (label σ) (0,true) *
        p.eval (a * companionValue (x σ) (label σ))) : ℂ) •
          (inner (𝕜:=ℂ) (h σ) v • h σ) := by
  induction p using Polynomial.induction_on with
  | C b =>
    refine ⟨_,(testSpace D).smul_mem (b:ℂ)
      (common_shell D label x h S H m hm (0,true)),?_⟩
    intro σ v
    simp only [Pi.smul_apply,LinearMap.smul_apply,shell_transform (p:=label σ) (S σ) m hm,
      eval_C,Complex.ofReal_mul,smul_smul]
    congr 1
    ring
  | add p q hp hq =>
    obtain ⟨T,ht,et⟩ := hp
    obtain ⟨U,hu,eu⟩ := hq
    refine ⟨_,(testSpace D).add_mem ht hu,?_⟩
    intro σ v
    simp only [Pi.add_apply,LinearMap.add_apply,et,eu,eval_add,mul_add,
      Complex.ofReal_add,add_smul]
  | monomial n b ih =>
    obtain ⟨T,ht,et⟩ := ih
    refine ⟨_,common_product D ht ((testSpace D).smul_mem (a:ℂ) H.companion),?_⟩
    intro σ v
    have hv (u) : ((a:ℂ) • (S σ).V) u =
        (↑(a * companionValue (x σ) (label σ)) : ℂ) • (inner (𝕜:=ℂ) (h σ) u • h σ) := by
      rw [LinearMap.smul_apply,(S σ).companion,Complex.ofReal_mul,companion_complex,smul_smul]
    rw [Pi.mul_apply,Pi.smul_apply,shell_product (S σ).unit (et σ) hv,
      pow_succ,← mul_assoc]
    simp only [eval_mul,eval_X,Complex.ofReal_mul,mul_assoc]

variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
attribute [local instance] localMeas localBorel localProper hHaar
variable {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d) (D : MixedFamily w L)
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)

theorem harmonic_satake_coordinate (σ : L.D.Ω) (hs : (D.label σ).1 = 0) :
    let y := (Real.sqrt q + (Real.sqrt q)⁻¹) * D.x σ
    |y| ≤ 2 ∧ ∃ α β : ℂ, ‖α‖ = 1 ∧ α * β = 1 ∧
      (D.family.table σ).table.b = (α+β) * (Real.sqrt q:ℂ)⁻¹ ∧ (y:ℂ) = α+β := by
  intro y
  obtain ⟨α,β,ha,hm,hb⟩ := D.unram σ hs
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hp := zero_lt_one.trans hq
  have hr := Real.sqrt_pos.mpr hp
  have he : y = (1 + q⁻¹) * D.x σ * Real.sqrt q := by
    unfold y
    field_simp
    nlinarith [congrArg (fun z : ℝ => D.x σ * z) (Real.sq_sqrt hp.le),
      congrArg (fun z : ℝ => q * D.x σ * z) (Real.sq_sqrt hp.le)]
  have ey : (y:ℂ) = α+β := by
    have hx := D.family.satake σ hs
    rw [(D.family.table σ).residue] at hx
    rw [he,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_one,
      Complex.ofReal_inv,← hx,hb,mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'),mul_one]
  refine ⟨?_,α,β,ha,hm,hb,ey⟩
  have hβ := congrArg norm hm
  rw [norm_mul,ha,one_mul,norm_one] at hβ
  rw [← Real.norm_eq_abs,← Complex.norm_real,ey]
  exact (norm_add_le _ _).trans (by rw [ha,hβ]; norm_num)

theorem harmonic_polynomial_test (hc : BallConductor (F:=F) w τ d)
    (χ : ℝ) (hχ : |χ| = 1) (p : ℝ[X]) (M : ℝ) (hp : 0 < M)
    (bound : ∀ t : ℝ, |t| ≤ 2 → p.eval t ^ 2 ≤ M) (m : ℕ) (hm : 0 < m) :
    let y := fun σ => χ * ((Real.sqrt q + (Real.sqrt q)⁻¹) * D.x σ)
    let G := fun σ => (p.eval (y σ))^2 / M
    ∃ B : SpectralTest L.D L.h, ∀ σ,
      B.A σ = (if (D.label σ).1 = 0 then (1 - D.x σ ^ (2*m)) * G σ else 0) ∧
      (0 ≤ B.A σ ∧ B.A σ ≤ 1) ∧
      B.A σ * labelSign (D.label σ).2 = B.A σ ∧
      |B.A σ - (if (D.label σ).1 = 0 then G σ else 0)| ≤ satakeRadius q ^ (2*m) := by
  intro y G
  obtain ⟨U,hu⟩ := realize_unit w L.D L.ψ L.P (place_normalized_character w L hc)
  have H := family_common w L.D L.ψ L.P L.h L.H D.label D.x D.family hu
  let a := -χ * (Real.sqrt q + (Real.sqrt q)⁻¹)
  obtain ⟨T,⟨f,hf,ht⟩,he⟩ := harmonic_shell_polynomial L.D D.label D.x L.h _ H
    m hm a (p^2 * C M⁻¹)
  let A := fun σ => if (D.label σ).1 = 0 then (1 - D.x σ ^ (2*m)) * G σ else 0
  have eq (σ) : localWeight m (D.x σ) (D.label σ) (0,true) *
      eval (a * companionValue (D.x σ) (D.label σ)) (p^2 * C M⁻¹) = A σ := by
    by_cases hs : (D.label σ).1 = 0
    · have e : a * companionValue (D.x σ) (D.label σ) = y σ := by
        simp only [companionValue,hs,if_true,a,y]
        ring
      simp [e,localWeight,hs,A,G,div_eq_mul_inv]
    have hn : (0,true) ≠ D.label σ := fun h => hs (congrArg Prod.fst h.symm)
    simp [A,localWeight,hs,hn]
  refine ⟨⟨f,hf,A,fun σ v => by rw [← ht,he,eq]⟩,?_⟩
  intro σ
  refine ⟨rfl,?_⟩
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  obtain ⟨hr,hr'⟩ := satake_radius hq
  change (0 ≤ A σ ∧ A σ ≤ 1) ∧ A σ * _ = A σ ∧ |A σ - _| ≤ _
  by_cases hs : (D.label σ).1 = 0
  · have hy : |y σ| ≤ 2 := by
      unfold y
      rw [abs_mul,hχ,one_mul]
      exact (harmonic_satake_coordinate w L D σ hs).1
    have hg : 0 ≤ G σ := div_nonneg (sq_nonneg _) hp.le
    have hg' : G σ ≤ 1 := (div_le_one hp).mpr (bound _ hy)
    have hx := family_radius w L.D L.ψ L.P L.h L.H D.label D.x D.family σ
      (D.unram σ) (fun h => (h hs).elim)
    have hb : 0 ≤ D.x σ ^ (2*m) ∧ D.x σ ^ (2*m) ≤ satakeRadius q ^ (2*m) := by
      rw [show D.x σ ^ (2*m) = |D.x σ| ^ (2*m) by rw [pow_mul,pow_mul,sq_abs]]
      exact ⟨by positivity,pow_le_pow_left₀ (abs_nonneg _) hx _⟩
    have hl := hb.2.trans (pow_le_one₀ hr hr'.le)
    have hs' := family_admissible w L.D L.ψ L.P L.h L.H D.label D.x D.family σ hs
    simp only [A,hs,if_true,labelSign,hs',mul_one]
    refine ⟨⟨mul_nonneg (sub_nonneg.mpr hl) hg,
      (mul_le_of_le_one_left hg (sub_le_self _ hb.1)).trans hg'⟩,trivial,?_⟩
    rw [sub_mul,one_mul,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (mul_nonneg hb.1 hg)]
    exact (mul_le_of_le_one_right hb.1 hg').trans hb.2
  simp [A,hs,pow_nonneg hr]

end QuadraticTwists.Hilbert.Hecke
