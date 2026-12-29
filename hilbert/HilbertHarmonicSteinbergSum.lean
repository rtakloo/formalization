import HilbertHarmonicGoodLocal
import HilbertHarmonicAxisLevelU
import HilbertHarmonicAxisMatrix

/-! §30, lines 7031–7035. The local Fricke convention is [0,-1/p;1,0].
Consequently the complementary cosets have representatives [j,1;-1,0],
with the same first-column lines as [-j,1;1,0]. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter
open scoped Classical
set_option maxHeartbeats 1600000
local notation "P" => FinitePlace ℚ
local notation "Q" => TraceQuotient ℚ
local notation "Λ" => MonoidHom.range (diagonalPGL ℚ)

def harmonicSteinbergCell (w : P) (j : ℕ) : LocalPGL (fieldAt w) :=
  localClass (detUnit ⟨!![(j:fieldAt w),1;-1,0],by simp [Matrix.det_fin_two]⟩)

def harmonicSteinbergW (w : P) (p : ℕ) (hp : p.Prime) : LocalPGL (fieldAt w) :=
  localClass (detUnit (frickeRep w (p:fieldAt w)⁻¹
    (inv_ne_zero (harmonic_axis_nonzero w p hp.pos)) 1))

theorem harmonic_steinberg_factor (w : P) (p : ℕ) (hp : p.Prime) (j : ℕ) :
    harmonicGoodAt w j p (by exact_mod_cast hp.ne_zero) =
      harmonicSteinbergCell w j * harmonicSteinbergW w p hp := by
  have hn := harmonic_axis_nonzero w p hp.pos
  let a : InvertibleAt w := ⟨!![(p:fieldAt w),-(j:fieldAt w);0,1],
    by simp [Matrix.det_fin_two,hn]⟩
  let b : InvertibleAt w := ⟨!![(j:fieldAt w),1;-1,0],by simp [Matrix.det_fin_two]⟩
  let c := frickeRep w (p:fieldAt w)⁻¹ (inv_ne_zero hn) 1
  let u : InvertibleAt w := ⟨!![(p:fieldAt w)⁻¹,0;0,(p:fieldAt w)⁻¹],
    by simp [Matrix.det_fin_two,hn]⟩
  have hu : localClass (detUnit u) = 1 := by
    apply (QuotientGroup.eq_one_iff (N:=localScalars (fieldAt w)) _).mpr
    refine ⟨Units.mk0 _ (inv_ne_zero hn),?_⟩
    rw [detUnit_val]
    ext i k
    fin_cases i <;> fin_cases k <;> simp [u]
  have he : detUnit a * detUnit u = detUnit b * detUnit c := by
    apply Units.ext
    simp only [Units.val_mul,detUnit_val]
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [a,u,b,c,frickeRep,Matrix.mul_apply,Fin.sum_univ_two,hn]
  have ha : harmonicGoodAt w j p (by exact_mod_cast hp.ne_zero) = localClass (detUnit a) := by
    unfold harmonicGoodAt
    apply congrArg localClass
    apply Units.ext
    simp [detUnit_val,a]
  rw [ha,← mul_one (localClass (detUnit a)),← hu,← map_mul,he,map_mul]
  rfl

variable (p : ℕ) (hp : p.Prime)
local notation "wₚ" => harmonicRatPlace p

def harmonicSteinbergData (N : Ideal (𝓞 ℚ)) (φ : Q → ℂ) (e : ℂ) : Prop :=
  (∀ a ∈ KLLevelSet N, ∀ y, φ (quotientRight Λ (a,1) y) = φ y) ∧
  (∀ x : Q, φ x + (∑ j ∈ Finset.range p, φ (quotientRight Λ
    (ttFiniteInsert wₚ (harmonicSteinbergCell wₚ j),1) x)) = 0) ∧
  (∀ x : Q, φ (quotientRight Λ (ttFiniteInsert wₚ (harmonicSteinbergW wₚ p hp),1) x) = e * φ x)

theorem harmonic_steinberg_raw {N : Ideal (𝓞 ℚ)} {φ : Q → ℂ} {e : ℂ}
    (h : harmonicSteinbergData p hp N φ e) (x : Q) :
    (∑ j ∈ Finset.range p, φ (quotientRight Λ
      (harmonicGoodRep j p (by exact_mod_cast hp.ne_zero)) x)) = -e * φ x := by
  have hu (v : P) (hv : v ≠ wₚ) : ‖finiteEmbedding v (p:ℚ)‖ = 1 := by
    rw [map_natCast]
    exact harmonic_local_other v p hp (fun a => hv ((harmonic_rat_inverse v).symm.trans
      (congrArg harmonicRatPlace a)))
  have he (j : ℕ) : φ (quotientRight Λ
      (harmonicGoodRep j p (by exact_mod_cast hp.ne_zero)) x) =
      e * φ (quotientRight Λ (ttFiniteInsert wₚ (harmonicSteinbergCell wₚ j),1) x) := by
    have hm := harmonic_level_insert_mul wₚ (harmonicSteinbergCell wₚ j) (harmonicSteinbergW wₚ p hp)
    dsimp only at hm
    rw [harmonic_good_insert N φ h.1 wₚ j p _ hu, harmonic_steinberg_factor wₚ p hp j,
      hm, ← quotientRight_apply, h.2.2]
  simp_rw [he]
  rw [← Finset.mul_sum, eq_neg_of_add_eq_zero_left ((add_comm _ _).trans (h.2.1 x)),
    mul_neg, neg_mul]

theorem harmonic_steinberg_pair (n p : ℕ) (hp : p.Prime)
    (φ ψ : Q → ℂ) (η : ℤˣ) {d : ℕ} (χ : DirichletCharacter ℂ d) (hd : ¬ p ∣ d)
    (per : Function.Periodic (harmonicUpperAxis n φ) 1)
    (hol : DifferentiableOn ℂ (harmonicUpperAxis n φ) {z | 0 < z.im})
    (hz : ZeroAtFilter (comap Complex.im atTop) (harmonicUpperAxis n φ))
    (first : harmonicQCoefficient (harmonicUpperAxis n φ) 0 ≠ 0)
    {N M : Ideal (𝓞 ℚ)}
    (orig : harmonicSteinbergData p hp N φ (η.val:ℂ))
    (tw : harmonicSteinbergData p hp M ψ (χ p * (η.val:ℂ))) :
    let e := (p:ℂ)^n * (-(η.val:ℂ))
    let c := fun m => harmonicAxisPositive (harmonicUpperAxis n φ) m /
      harmonicQCoefficient (harmonicUpperAxis n φ) 0
    c 1 = 1 ∧ (χ p * e ≠ 0) ∧ (∀ m : ℕ, 0 < m → c (p*m) = e * c m) ∧
      harmonicTranslateLaw (harmonicUpperAxis n ψ) p 0 (χ p * e) := by
  apply harmonic_level_U_pair n p hp φ ψ η χ hd per hol hz first
    (harmonic_steinberg_raw p hp orig)
  intro x
  rw [harmonic_steinberg_raw p hp tw, mul_neg]

end QuadraticTwists.Hilbert.Hecke
