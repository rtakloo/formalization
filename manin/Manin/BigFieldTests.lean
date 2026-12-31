import Manin.BigConstant
import Manin.FieldTransport

/-! Proposition 11.1. Apply the field calculation to the critical coordinates.
The input to FieldCountInput is the full residue. The factors removed at
the finite exceptional places are restored in FieldLimit, and the local
zeta factors at archimedean places are one. No positivity of the tested
integrals is needed. -/

namespace Manin

open MeasureTheory Filter Topology Asymptotics IsDedekindDomain Set
open scoped NumberField NNReal

variable {Ω : Type*}

theorem big_real_product {w : Ω → ℝ}
    (h : HasProd (fun v => (w v : ℂ)) (∏' v, (w v : ℂ))) :
    HasProd w (∏' v, w v) ∧ (∏' v, (w v : ℂ)) = ((∏' v, w v : ℝ) : ℂ) := by
  have hr : HasProd w (∏' v, (w v : ℂ)).re := by
    unfold HasProd at h ⊢
    simpa only [Function.comp_def,← Complex.ofReal_prod,Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _).comp h
  have hp := hr.multipliable.hasProd
  have hc : HasProd (fun v => (w v : ℂ)) ((∏' v, w v : ℝ) : ℂ) := by
    unfold HasProd at hp ⊢
    simpa only [Function.comp_def,Complex.ofReal_prod] using
      (Complex.continuous_ofReal.tendsto _).comp hp
  exact ⟨hp,hc.tprod_eq⟩

variable {K : Type} [Field K] [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))}
    {V : ℕ → HeightOneSpectrum (𝓞 K)} {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]

noncomputable def bigFieldZeta (E : Type) [Field E] [NumberField E] [Algebra K E]
    (V : ℕ → HeightOneSpectrum (𝓞 K)) : (↥S ⊕ A) ⊕ ℕ → ℝ :=
  Sum.elim (Sum.elim (fun v : ↥S => extensionZeta E v.val) (fun _ => 1))
    (fun n => extensionZeta E (V n))

omit [Fintype A] in
theorem big_field_zeta_pos (E : Type) [Field E] [NumberField E] [Algebra K E]
    (V : ℕ → HeightOneSpectrum (𝓞 K)) (s : (↥S ⊕ A) ⊕ ℕ) :
    0 < bigFieldZeta E V s := by
  rcases s with (v | a) | n
  · exact extensionZeta_pos E v.val
  · exact zero_lt_one
  · exact extensionZeta_pos E (V n)

variable (F : I → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    {ρ : I → ℝ}
    {X : ℕ → Type} [∀ n, MeasurableSpace (X n)]
    {μ : ∀ n, Measure (X n)} [∀ n, IsFiniteMeasure (μ n)] {R : ∀ n, Set (X n)}
    {ε : ℝ} {u : ∀ n, X n → I → ℝ}
    {Z : (↥S ⊕ A) → Type*} [∀ s, MeasurableSpace (Z s)]
    {ν : ∀ s, Measure (Z s)} [∀ s, IsFiniteMeasure (ν s)]
    {v : ∀ s, Z s → I → ℝ}
    (hV : Function.Injective V) (hcov : ∀ w, w ∉ S ↔ ∃ n, V n = w)
    (hc : ∀ j, FieldCountInput (primeModulus (F j) S) (ρ j))
    (hp : ∀ n, μ n (R n) ≠ 0) (hR : ∀ n, MeasurableSet (R n)) (hε : 0 < ε)
    (ha : (fun n => (μ n).real (R n) - 1) =O[atTop] (fun n => placeNorm V n ^ (-(1 + ε))))
    (hu : ∀ n, Measurable (u n)) (hn : ∀ n x, 0 ≤ u n x)
    (h0 : ∀ n, ∀ x ∈ R n, u n x = 0) (hv : ∀ s, Measurable (v s))
    (he : LocalEstimate (placeNorm V) ε (fun j => fieldRow (F j) hcov) μ u (fun _ _ => 1))
    {Y : Type*} [MeasurableSpace Y] {νY : Measure Y} {uY : Y → I → ℝ}
    {p : ↥(restrictedSpace R) × (∀ s, Z s) → Y}
    (hπ : Measurable p)
    (hνY : νY = ((restrictedMeasure hp hR (summable_prime_reference_errors hV hε ha)).prod
      (Measure.pi ν)).map p)
    (huY : Measurable uY)
    (hheight : uY ∘ p = fun y => (∑' n, u n (y.1.val n)) + ∑ s, v s (y.2 s))
    (e : ((↥S ⊕ A) ⊕ ℕ) ≃ Ω)
    {ζ : I → Ω → ℝ} (hζ : ∀ j s, ζ j (e s) = bigFieldZeta (F j) V s)
    {T : Ω → ℝ}

include hc hu hn h0 hv he hπ hνY huY hheight hζ

theorem big_field_tests {φ : ∀ s, Z s → ℝ} {C : (↥S ⊕ A) → ℝ} {f : Y → ℝ}
    (hm : ∀ s, Measurable (φ s)) (hφ : ∀ s x, ‖φ s x‖ ≤ C s)
    (hf : Measurable f) (hweight : f ∘ p = fun y => ∏ s, φ s (y.2 s))
    (hT : ∀ s, T (e (.inl s)) = ∫ x, φ s x ∂ν s)
    (hU : ∀ n, T (e (.inr n)) = (μ n).real univ) :
    VolumeBoxBound νY uY ∧ HasProd (bigEulerFactor T ζ) (∏' w, bigEulerFactor T ζ w) ∧
    ∀ ψ : (I → ℝ) → ℂ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun t => ∫ y, (f y : ℂ) * ψ (uY y - t) ∂νY) atTop
        (𝓝 ((bigLeading ρ T ζ : ℂ) * ∫ x, ψ x)) := by
  let w := fun i : Ω => Complex.ofReal (bigEulerFactor (J := I) T ζ i)
  let a := fun i => ∏ j, (ζ j i : ℂ)
  have hX : ∀ s, a (e s) = (1 : ℂ) * boundaryZeta (V := V) F s := by
    rintro ((v' | t) | n) <;>
      simp [a,hζ,bigFieldZeta,boundaryZeta,exceptionalZeta]
  have hraw : ∀ s, Sum.elim (fun j => ∫ x, (φ j x : ℂ) * 1 ∂ν j)
      (fun i => ∫ _x, (1 : ℂ) ∂μ i) s = (1 : ℂ)⁻¹ * (T (e s) : ℂ) := by
    rintro (s | n)
    · simp only [Sum.elim_inl,mul_one,hT,inv_one,one_mul,integral_complex_ofReal]
    · simp only [Sum.elim_inr,hU,inv_one,one_mul,integral_const,Complex.real_smul,mul_one]
  have hlocal : ∀ i, w i = (a i)⁻¹ * (T i : ℂ) := by
    intro i
    simp only [w,a,bigEulerFactor,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_prod,div_eq_mul_inv,mul_comm]
  have htest : (fun y => (f y : ℂ)) ∘ p = fun y =>
      (∏' _n : ℕ, (1 : ℂ)) * ∏ s, (φ s (y.2 s) : ℂ) * 1 := by
    funext y
    change ((f ∘ p) y : ℂ) = _
    rw [hweight]
    simp [Complex.ofReal_prod]
  obtain ⟨hbox,hprod,hl⟩ := unramified_volume_of_fields (ν := ν)
    (χ := fun _ _ => 1) (ξ := fun _ _ => 1) (φ := fun s x => (φ s x : ℂ)) (C := C)
    (c := 1) (f := fun y => (f y : ℂ)) (lU := fun _ => 1) (lX := a)
    (raw := fun i => (T i : ℂ)) (w := w) (pX := ∏ j, ρ j)
    (b := ((∏ j, ρ j : ℝ) : ℂ) * ∏' i, w i)
    F hV hcov hc hp hR hε ha hu hn h0 hv he
    (fun _ => measurable_const) (fun _ _ => norm_one) (fun _ _ _ => rfl)
    (fun s => (Complex.continuous_ofReal.measurable.comp (hm s)).mul measurable_const)
    (fun _ _ => norm_one) (fun s x => by simpa only [Complex.norm_real] using hφ s x)
    he hπ (by simpa only [one_smul] using hνY) huY hheight
    (Complex.continuous_ofReal.measurable.comp hf) htest e hX hraw hlocal (by simp) rfl
  obtain ⟨hp',hc'⟩ := big_real_product (w := bigEulerFactor T ζ) hprod
  refine ⟨hbox,hp',?_⟩
  simpa only [w,hc',bigLeading,Complex.ofReal_mul] using hl

theorem big_field_plain
    (hT : ∀ s, T (e (.inl s)) = (ν s).real univ)
    (hU : ∀ n, T (e (.inr n)) = (μ n).real univ) :
    VolumeBoxBound νY uY ∧ HasProd (bigEulerFactor T ζ) (∏' w, bigEulerFactor T ζ w) ∧
    ∀ ψ : (I → ℝ) → ℂ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun t => ∫ y, ψ (uY y - t) ∂νY) atTop
        (𝓝 ((bigLeading ρ T ζ : ℂ) * ∫ x, ψ x)) := by
  have h := big_field_tests (ν := ν) (φ := fun _ _ => 1) (C := fun _ => 1)
    (f := fun _ => 1) F hV hcov hc hp hR hε ha hu hn h0 hv he hπ hνY huY hheight e hζ
    (fun _ => measurable_const) (fun _ _ => (norm_one (α := ℝ)).le) measurable_const
    (by funext y; simp) (fun s => by simpa only [integral_const,smul_eq_mul,mul_one] using hT s) hU
  simpa only [Complex.ofReal_one,one_mul] using h

end Manin
