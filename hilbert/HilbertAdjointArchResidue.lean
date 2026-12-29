import HilbertIdealResidueCount
import HilbertAdjointTrivialZero
import HilbertAdjointHaarNorm

/-! §29, v1 lines 6731–6759. The completed zeta function here is the
product of its local factors, with no conductor power. Compare
Michel–Venkatesh, arXiv:0903.3591, §§2.1.2, 2.2 (2.2)–(2.5),
Lemma 2.2.3, §§3.1.5–7 and 4.1.2–3. The argument computes the data
for their norm comparison. Application of their cuspidal norm theorem
requires identification of the specified pure tensor. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Filter Topology Real
open scoped Classical ENNReal
attribute [local instance] localMeas localBorel localProper
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "dF" => localExponent (differentIdeal ℤ (𝓞 F))
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

theorem adjoint_gamma_real_two : Complex.Gammaℝ 2 = (↑π : ℂ)⁻¹ := by
  rw [Complex.Gammaℝ_def,neg_div,div_self two_ne_zero,Complex.cpow_neg_one,
    Complex.Gamma_one,mul_one]

theorem adjoint_zeta_arch_ratio :
    Complex.Gammaℝ 1 / Complex.Gammaℝ 2 = (↑π : ℂ) := by
  rw [Complex.Gammaℝ_one,adjoint_gamma_real_two,one_div,inv_inv]

/-- Value at one for the real adjoint parameter of weight n+1. -/
def adjointRealAtOne (n : ℕ) : ℝ := π⁻¹ * (2 * ((2*π)^(n+1))⁻¹ * (n.factorial:ℝ))

theorem adjoint_real_at_one_pos (n : ℕ) : 0 < adjointRealAtOne n := by
  unfold adjointRealAtOne
  have hf := Nat.factorial_pos n
  positivity

theorem adjoint_real_at_one (n : ℕ) :
    Complex.Gammaℝ (1+1) * Complex.Gammaℂ (1+↑(n+1:ℕ)-1) = (adjointRealAtOne n : ℂ) := by
  rw [one_add_one_eq_two,adjoint_gamma_real_two,add_sub_cancel_left,
    Complex.Gammaℂ_def,Complex.cpow_neg,Complex.cpow_natCast,adjointRealAtOne]
  simp only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_ofNat,
    Complex.ofReal_natCast,Nat.cast_add,Nat.cast_one,Complex.Gamma_nat_eq_factorial]

theorem adjoint_gamma_product_one (n : V → ℕ) :
    adjointGammaFactor (fun v => n v + 1) 1 = ↑(∏ v, adjointRealAtOne (n v)) := by
  rw [adjointGammaFactor, Complex.ofReal_prod]
  exact prod_congr rfl fun v _ => adjoint_real_at_one _

/-- The normalized real Kirillov factor in the canonical inner product
for the unscaled lowest vector. The sign component contributes once. -/
theorem adjoint_real_normalized (n : ℕ) (he : Even (n+1)) :
    (∫ y : ℝˣ, ‖lowestWhittaker ((n+1)/2) y.val‖^2 ∂mixedRealUnitsMeasure) /
      (π * adjointRealAtOne n) = (2:ℝ)⁻¹ ^ (n+2) := by
  have e : (∫ y : ℝˣ, ‖lowestWhittaker ((n+1)/2) y.val‖^2 ∂mixedRealUnitsMeasure) =
      Real.Gamma (↑(n+1:ℕ)) / (4*π)^(n+1) :=
    (adjoint_real_norm (n+1) (Nat.succ_pos _) he).2
  rw [e,Nat.cast_add,Nat.cast_one,Real.Gamma_nat_eq_factorial,
    adjointRealAtOne,mul_inv_cancel_left₀ pi_ne_zero,
    show 4*π = 2*(2*π) by ring,mul_pow,inv_pow,show n+2 = n+1+1 from rfl,
    pow_succ (2:ℝ) (n+1)]
  have hf : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  field_simp
  ring

/-- Use the product of the local zeta functions only on the right of 1. -/
def adjointCompleteZeta (F : Type) [Field F] [NumberField F] (s : ℂ) :=
  Complex.Gammaℝ s ^ Fintype.card (InfinitePlace F) * ttDeletedZeta (F:=F) ∅ s

def adjointCompleteTwo (F : Type) [Field F] [NumberField F] :=
  (π⁻¹)^Fintype.card (InfinitePlace F) * adjointDeletedTwo (F:=F) ∅

theorem adjoint_complete_two (F : Type) [Field F] [NumberField F] :
    0 < adjointCompleteTwo F ∧ adjointCompleteZeta F 2 = ↑(adjointCompleteTwo F) := by
  have h := adjoint_deleted_two_product (F:=F) ∅
  refine ⟨mul_pos (by positivity) (zero_lt_one.trans_le h.2.1),?_⟩
  rw [adjointCompleteZeta,adjoint_gamma_real_two,adjointCompleteTwo,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv,h.2.2,
    adjointZetaDen,add_zero,mul_one,ttDeletedZeta]

theorem adjoint_complete_residue [IsTotallyReal F] {κ C δ : ℝ}
    (hd : 0 < δ) (hc : 0 ≤ C)
    (h : ∀ Y : ℝ, 1 ≤ Y → |ttIdealCount F Y - κ*Y| ≤ C*Y^(1-δ)) :
    0 < κ ∧ Tendsto (fun x : ℝ => (x:ℂ)*adjointCompleteZeta F (1+x)) (𝓝[>] 0)
      (𝓝 (κ:ℂ)) := by
  refine ⟨ideal_count_positive (ideal_count_limit (F:=F) ∅ hd h),?_⟩
  have hg : ContinuousAt (fun s => Complex.Gammaℝ s) 1 := by
    have hi := Complex.differentiable_Gammaℝ_inv.continuous.continuousAt (x:=1)
    simpa only [inv_inv] using hi.inv₀ (by simp)
  have h1 : Tendsto (fun x : ℝ => 1+(x:ℂ)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (show Continuous (fun x : ℝ => 1+(x:ℂ)) by fun_prop).continuousWithinAt
      (x:=0) (s:=Set.Ioi 0) |>.tendsto
  have h2 := (hg.tendsto.comp h1).pow (Fintype.card V)
  rw [Complex.Gammaℝ_one,one_pow] at h2
  have h3 := h2.mul (tt_zeta_residue hd hc h)
  rw [one_mul] at h3
  exact h3.congr fun x => mul_left_comm _ _ _

/-- Traceless coordinates adapted to the two induced lines. -/
def adjointTraceCoordinates (a b c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![a,b;-c,-a]

theorem adjoint_trace_coordinates (X : Matrix (Fin 2) (Fin 2) ℂ) :
    X.trace = 0 ↔ X = adjointTraceCoordinates (X 0 0) (X 0 1) (-X 1 0) := by
  simp only [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two]
  constructor
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjointTraceCoordinates]
    linear_combination h
  · intro h
    have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) h
    simp [adjointTraceCoordinates] at e
    rw [e,add_neg_cancel]

/-- Restriction to the circle and the action of j on the adjoint of the
two-dimensional real Weil parameter (n odd). The diagonal traceless
line transforms by sign and the other pair has angular exponent 2n. -/
theorem adjoint_weil_generators (n : ℕ) (z a b c : ℂ) (hz : z ≠ 0) :
    let D : Matrix (Fin 2) (Fin 2) ℂ := !![z^n,0;0,(z⁻¹)^n]
    let J : Matrix (Fin 2) (Fin 2) ℂ := !![0,-1;1,0]
    D * adjointTraceCoordinates a b c =
      adjointTraceCoordinates a (z^(2*n)*b) ((z⁻¹)^(2*n)*c) * D ∧
    J * adjointTraceCoordinates a b c = adjointTraceCoordinates (-a) c b * J := by
  dsimp only
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,adjointTraceCoordinates,two_mul,pow_add,inv_pow] <;>
    (try field_simp) <;> ring

/-- Exceptional factors may be complex. Their inverses move outside
the regularized product even when the nonvanishing has yet to be
deduced. At a place in S the regularizer is written as the zeta
quotient times the local adjoint value. -/
theorem adjoint_complex_exceptional {α : Type*} (S : Finset α) (A H : α → ℂ)
    (hH : Multipliable H) :
    (∏' w, H w / (if w ∈ S then A w else 1)) =
      (∏' w, H w) / (∏ w ∈ S, A w) := by
  have q := hasProd_prod_of_ne_finset_one (s := S)
    (f := fun w => (if w ∈ S then A w else 1)⁻¹)
    (fun w hw => by simp [hw])
  rw [prod_inv_distrib, prod_congr (s₂ := S) (g := A) rfl (fun w hw => if_pos hw)] at q
  simpa only [div_eq_mul_inv] using (hH.hasProd.mul q).tprod_eq

theorem adjoint_complex_cancel {x : ℝ} (hx : x ≠ 0) (a d b c : ℝ) (z y : ℂ) :
    ((x : ℂ) = ↑a * (z*y*↑d) * ↑b * (↑c / y)) ↔
      y ≠ 0 ∧ (z.re : ℂ) = z ∧ x = a * (z.re * d) * b * c := by
  by_cases hy : y = 0
  · simp [hy,hx]
  rw [show (a:ℂ) * (z*y*↑d) * ↑b * (↑c / y) = ↑(a*d*b*c) * z by
    simp only [Complex.ofReal_mul]
    field_simp
    ring]
  constructor
  · intro h
    have ha : a*d*b*c ≠ 0 := by
      intro hz
      simp [hz,hx] at h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    rw [Complex.ofReal_re,Complex.re_ofReal_mul] at hr
    rw [Complex.ofReal_im,Complex.im_ofReal_mul] at hi
    refine ⟨hy,Complex.ext (by simp) ?_,?_⟩
    · rw [Complex.ofReal_im]
      exact ((mul_eq_zero.mp hi.symm).resolve_left ha).symm
    · rw [hr]
      ring
  · rintro ⟨_,hz,h⟩
    rw [h,← hz,Complex.ofReal_re]
    push_cast
    ring

section Global
variable {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (η₀ η₁ : Measure G) [η₀.IsHaarMeasure] [η₁.IsHaarMeasure]

omit [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem adjoint_complete_constant_pos [IsTotallyReal F] {κ C δ : ℝ}
    (hd : 0 < δ) (hc : 0 ≤ C)
    (h : ∀ Y : ℝ, 1 ≤ Y → |ttIdealCount F Y - κ*Y| ≤ C*Y^(1-δ)) :
    0 < adjointMVConstant η₀ η₁ (adjointCompleteTwo F) κ :=
  adjoint_mv_constant_pos η₀ η₁ (adjoint_complete_two F).1
    (adjoint_complete_residue hd hc h).1

/-- Compare the complex product identity on the original measures
with the simultaneous real input of adjoint_norm_enlargement. J is
fixed throughout the enlargement and omits precisely the places in S.
The factors at S are allowed to be complex. Their cancellation leaves
the input with dummy local values one at S, and forces J to be real. -/
theorem adjoint_complete_comparison {ι : Type*} (s : Finset ι)
    (u : Set G) (φ : ι → Finset P → G → ℂ)
    (κ : ℝ) (v₀ : V) (n : V → ℕ)
    (m : V → Measure ℝˣ) [∀ v, (m v).IsHaarMeasure]
    (hm : ∀ v, m v (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (S U : Finset P)
    (τ : ∀ w : P, fieldAt w → ℂ) (d : P → ℕ)
    (L : ∀ w ∈ U, TracePlace w (τ w) (d w))
    (σ : ι → ∀ w hw, (L w hw).D.Ω) (A₀ : ι → P → ℂ)
    (g : ι → ∀ w : P, w ∉ S → AdjointGoodData w)
    (ρ : ι → Finset P → ℂ) (J : ι → ℂ)
    (μ : ∀ w : P, Measure (fieldAt w)ˣ) [∀ w, (μ w).IsHaarMeasure]
    (δ : ∀ w : P, (fieldAt w)ˣ)
    (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) = differentScale dF w)
    (hφ : ∀ T, S ⊆ T → T ⊆ U → ∀ i ∈ s, (∫ x in u, ‖φ i T x‖^2 ∂η₀) = 1) :
    (∀ T : Finset P, ∀ h : S ⊆ T, ∀ ht : T ⊆ U, ∀ i ∈ s,
      (↑(∫ x in u, ‖φ i T x‖^2 ∂η₁) : ℂ) =
        2 * adjointCompleteZeta F 2 * ↑(Real.sqrt (absDiscWW F)) / ↑κ *
        ((J i * ∏ w ∈ S, A₀ i w) * adjointGammaFactor (fun v => n v + 1) 1) *
        (∏ v, (↑(∫ y : ℝˣ, ‖(if v = v₀ then ρ i T else 1) *
            lowestWhittaker ((n v+1)/2) y.val‖^2 ∂m v) : ℂ) /
          ((Complex.Gammaℝ 1 / Complex.Gammaℝ 2) *
          (Complex.Gammaℝ (1+1) * Complex.Gammaℂ (1+↑(n v+1:ℕ)-1)))) *
        (∏' w, adjointMVFinite T τ d (fun w => L w.val (ht w.property))
          (fun w => σ i w.val (ht w.property)) (adjointNormLocal S (g i) (fun _ => 1))
          (fun v hv => g i v (fun h' => hv (h h'))) μ δ w /
          (if w ∈ S then A₀ i w else 1))) ↔
    (∀ T : Finset P, ∀ h : S ⊆ T, ∀ ht : T ⊆ U, ∀ i ∈ s,
      (∀ w ∈ S, A₀ i w ≠ 0) ∧ ((J i).re : ℂ) = J i ∧
      1 = adjointMVConstant η₀ η₁ (adjointCompleteTwo F) κ * ‖ρ i T‖^2 *
      ((J i).re * (∏ v, adjointRealAtOne (n v))) *
      (∏ v, (∫ y : ℝˣ, ‖lowestWhittaker ((n v+1)/2) y.val‖^2 ∂mixedRealUnitsMeasure) /
        (π * adjointRealAtOne (n v))) *
      (∏' w, adjointFiniteRatio T τ d (fun w => L w.val (ht w.property))
        (fun w => σ i w.val (ht w.property)) (adjointNormLocal S (g i) (fun _ => 1))
        adjointZetaOne adjointZetaTwo (fun v hv => g i v (fun h' => hv (h h'))) w).re) := by
  refine forall_congr' fun T => forall_congr' fun h => forall_congr' fun ht =>
    forall_congr' fun i => forall_congr' fun hi => ?_
  let LT := fun w : T => L w.val (ht w.property)
  let σT := fun w : T => σ i w.val (ht w.property)
  let A := adjointNormLocal S (g i) (fun _ => 1)
  let gT := fun v (hv : v ∉ T) => g i v (fun h' => hv (h h'))
  rw [← adjoint_mv_comparison η₀ η₁ u (φ i T) (hφ T h ht i hi) (adjointCompleteTwo F)
    κ ((J i).re * (∏ v, adjointRealAtOne (n v))) v₀ (ρ i T) n
    (fun _ => π) (fun v => adjointRealAtOne (n v)) m hm T τ d LT σT A gT μ δ hμ]
  have hx : (∫ x in u, ‖φ i T x‖^2 ∂η₁) ≠ 0 := by
    rw [adjoint_haar_domain η₀ η₁,hφ T h ht i hi,mul_one]
    exact_mod_cast (Measure.haarScalarFactor_pos_of_isHaarMeasure η₁ η₀).ne'
  have p := adjoint_mv_product T τ d LT σT A gT μ δ hμ
  rw [adjoint_complex_exceptional S (A₀ i) _ p.multipliable,
    (adjoint_complete_two F).2,adjoint_gamma_product_one,
    p.tprod_eq,
    (adjoint_finite_hasProd T τ d LT σT A adjointZetaOne adjointZetaTwo gT).tprod_eq,
    Complex.re_ofReal_mul,Complex.ofReal_re,← prod_ne_zero_iff]
  simp only [adjoint_zeta_arch_ratio,adjoint_real_at_one]
  simp only [← Complex.ofReal_prod,
    ← Complex.ofReal_mul,← Complex.ofReal_div,show (2:ℂ) = ↑(2:ℝ) by norm_num]
  exact adjoint_complex_cancel hx _ _ _ _ _ _

end Global
end QuadraticTwists.Hilbert.Hecke
