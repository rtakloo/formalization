import HilbertAdjointCombinedTable
import HilbertAdjointDeletionDisk
import HilbertAdjointRightEdge

/-! §29, 6920–6939. A uniform strip bound with the exceptional factors
specified by full local Rankin determinants. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter Asymptotics
open scoped Classical Topology
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

def adjointDetModels (E : Finset P) (D : P → ℂ → ℂ) : Prop :=
  ∀ w ∈ E, ∃ (I : Type) (ρ : I → Mat) (N : Mat) (g : Matˣ)
      (hi : ∀ i, ∃ j, (↑g⁻¹ : Mat) * ρ i * (g : Mat) = ρ j)
      (back : (↑g⁻¹ : Mat) * N * (g : Mat) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ) • N),
      IsNilpotent N ∧
      (N = 0 → ∃ (S : Matˣ) (d : Fin 2 → ℂ),
        (S : Mat) * (g : Mat) * (↑S⁻¹ : Mat) = Matrix.diagonal d ∧ ∀ i, ‖d i‖ = 1) ∧
      ∀ s : ℂ, D w s =
        LinearMap.det (LinearMap.id - adjointPrimePower w s •
          adjointFrobeniusOn g _ (adjoint_frobenius_kernel ρ N g hi ⟨_,back⟩))

theorem adjoint_det_polynomial (E : Finset P) (D : P → ℂ → ℂ)
    (models : adjointDetModels E D) :
    ∃ β : P × Fin 3 → ℂ, (∀ j, j.1 ∈ E → ‖β j‖ ≤ 1) ∧
      ∀ s : ℂ, 0 < s.re → (∏ w ∈ E, D w s / (1-adjointPrimePower w s)) =
        adjointDeletion E β s := by
  have loc (w : P) (hw : w ∈ E) :
      ∃ b : Fin 3 → ℂ, (∀ i, ‖b i‖ ≤ 1) ∧ ∀ s : ℂ,
        D w s = (1-adjointPrimePower w s) *
          ∏ i : Fin 3, (1-b i * adjointPrimePower w s) := by
    obtain ⟨I,ρ,N,g,hi,back,nil,temp,det⟩ := models w hw
    obtain ⟨b,bound,fac⟩ := adjoint_bounded_local w ρ N g hi nil back temp
    refine ⟨b,bound,fun s => ?_⟩
    rw [det]
    apply inv_injective
    rw [mul_inv]
    exact fac (fun j => b j.2) (fun _ => rfl) s
  choose b bound fac using loc
  let β : P × Fin 3 → ℂ := fun j => if h : j.1 ∈ E then b j.1 h j.2 else 0
  refine ⟨β,?_,fun s hs => ?_⟩
  · intro j hj
    simpa [β,hj] using bound j.1 hj j.2
  rw [adjointDeletion,prod_product]
  apply prod_congr rfl
  intro w hw
  have hq : 1 < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hn : ‖adjointPrimePower w s‖ < 1 := by
    rw [show ‖adjointPrimePower w s‖ = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ (-s.re) by
      simpa [adjointPrimePower] using
        Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hq) (-s)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos hs)
  have nz : 1-adjointPrimePower w s ≠ 0 := sub_ne_zero.mpr (by
    intro h
    rw [← h,norm_one] at hn
    exact lt_irrefl _ hn)
  rw [fac w hw, mul_div_cancel_left₀ _ nz]
  simp [β,hw]

theorem adjoint_det_strip (E : Finset P) (η C ε : ℝ) (M : ℕ)
    (hη : 0 < η) (hs : η < 1/8) (hc : 0 ≤ C) (he : 0 < ε) :
    ∀ᶠ K : ℝ in atTop, ∀ (a : P → ℂˣ) (D : P → ℂ → ℂ) (f : ℂ → ℂ) (A B : ℝ),
      let S := {z : ℂ | 1-η ≤ z.re ∧ |z.im| ≤ 2 * Real.log K ^ 2}
      let L := fun s => f s * ∏ w ∈ E, D w s / (1-adjointPrimePower w s)
      adjointDetModels E D → (∀ w ∉ E, ‖(a w : ℂ)‖ = 1) →
      (∀ s : ℂ, 1 < s.re → HasProd (fun w : {w : P // w ∉ E} =>
        adjointEulerFactor w.val (a w.val) s) (L s)) →
      Differentiable ℂ f → (∀ z ∈ S, f z ≠ 0) →
      (∃ c < Real.pi/3, ∃ B₁, f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓
        𝓟 (Complex.re ⁻¹' Set.Ioo (-1) 2)] fun z => Real.exp (B₁ * Real.exp (c * |z.im|))) →
      A ≤ K^C → B ≤ K^C →
      (∀ z : ℂ, z.re = 2 → ‖f z‖ ≤ A) →
      (∀ z : ℂ, z.re = -1 → ‖f z‖ ≤ B * (2+|z.im|)^M) →
      ∀ y : ℂ, 1-η/4 ≤ y.re → |y.im| ≤ Real.log K ^ 2 → ‖L y‖ ≤ K^ε := by
  let R := ∏ w ∈ E, (1 + adjointQ (F:=F) w)^3
  have hr : 0 ≤ R := by
    unfold R adjointQ
    exact prod_nonneg fun _ _ => by positivity
  let T := C + 1 + ((3*M : ℕ) : ℝ)
  have ht : 0 < T := by unfold T; positivity
  filter_upwards [adjoint_tempered_strip E η T ε hη hs ht he, eventually_ge_atTop (6:ℝ),
    eventually_ge_atTop (2^M * R), eventually_ge_atTop (Real.exp (adjointLogCap E 2))]
    with K strip hk cost cap
  intro a D f A B S L models ha hp hf hz order hA hB right left y hy hi
  obtain ⟨β,hb,eq⟩ := adjoint_det_polynomial E D models
  let G := fun s => f s * adjointDeletion (F:=F) E β s
  have prod (s : ℂ) (h : 1 < s.re) : HasProd (fun w : {w : P // w ∉ E} =>
      adjointEulerFactor w.val (a w.val) s) (G s) := by
    simpa only [L,G,eq s (by linarith)] using hp s h
  have hk1 : 1 ≤ K := by linarith
  have kp : 0 < K := by linarith
  obtain ⟨hol,nz⟩ := adjoint_deletion_control E β hb
  change ‖f y * _‖ ≤ _
  rw [eq y (by linarith)]
  apply strip a G ha prod (hf.mul hol).differentiableOn _ _ y hy hi
  · intro z h
    exact mul_ne_zero (hz z h) (nz z (by linarith [h.1])).1
  intro z h
  by_cases h2 : z.re ≤ 2
  · refine (adjoint_deletion_convexity E β hb f hf A B M order right left z
      (by linarith [h.1]) h2).trans ?_
    have m : max A (B * 2^M) ≤ K^C * 2^M := max_le
      (hA.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))))
      (mul_le_mul_of_nonneg_right hB (by positivity))
    have hlog := pow_le_pow_left₀ (Real.log_nonneg hk1) (Real.log_le_self kp.le) 2
    have h3 : 5 + |z.im| ≤ K^3 := by
      nlinarith [h.2,mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg K)]
    unfold T
    rw [Real.rpow_add kp,Real.rpow_add kp,Real.rpow_one,Real.rpow_natCast,pow_mul]
    have base := (mul_le_mul_of_nonneg_right m hr).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left cost (Real.rpow_nonneg kp.le C) :
        K^C * 2^M * R ≤ K^C * K)
    exact mul_le_mul base (pow_le_pow_left₀ (by positivity) h3 M) (by positivity) (by positivity)
  · obtain ⟨p,b⟩ := adjoint_euler_log_bound E a ha 2 (by norm_num) z (by linarith)
    rw [(prod z (by linarith)).unique p,Complex.norm_exp]
    exact (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans b)).trans
      (cap.trans (Real.self_le_rpow_of_one_le hk1 (by unfold T; linarith [Nat.cast_nonneg (α:=ℝ) (3*M)])))

end QuadraticTwists.Hilbert.Hecke
