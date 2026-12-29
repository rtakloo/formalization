import HilbertAdjointDetStrip
import HilbertAdjointRayUnique

/-! §29, 6940–6958. The full function need only satisfy an Euler identity
on a real ray. D takes the local variable q^(-s), as in the pole calculation. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter Finset Asymptotics
open scoped Classical Topology
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

def adjointDetProduct (E : Finset P) (D : P → ℂ → ℂ) (s : ℂ) :=
  ∏ w ∈ E, D w (adjointPrimePower w s) / (1-adjointPrimePower w s)

def adjointDetRay (E : Finset P) (a : P → ℂˣ) (D : P → ℂ → ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ B : ℝ, ∀ x : ℝ, B < x → f x =
    (∏' w : {w : P // w ∉ E}, adjointEulerFactor w.val (a w.val) x) *
      (adjointDetProduct E D x)⁻¹

theorem adjoint_det_ray_table (E : Finset P) (a : P → ℂˣ) (D : P → ℂ → ℂ) (f : ℂ → ℂ)
    (models : adjointDetModels E (fun w s => D w (adjointPrimePower w s)))
    (ha : ∀ w ∉ E, ‖(a w : ℂ)‖ = 1) (ray : adjointDetRay E a D f) :
    ∃ β : P × Fin 3 → ℂ, (∀ j, j.1 ∈ E → ‖β j‖ ≤ 1) ∧
      adjointTripleMatch E a β ∧ adjointFullRay β f ∧
      ∀ s : ℂ, 0 < s.re → adjointDetProduct E D s = adjointDeletion E β s := by
  obtain ⟨γ,hγ,eq⟩ := adjoint_det_polynomial E _ models
  let β : P × Fin 3 → ℂ := fun j => if j.1 ∈ E then γ j
    else ![(a j.1 : ℂ)^2, ((a j.1 : ℂ)^2)⁻¹, 1] j.2
  have hm : adjointTripleMatch E a β := by
    intro w hw
    exact ⟨Equiv.refl _,by simp [β,hw],by simp [β,hw],by simp [β,hw]⟩
  have hd (s : ℂ) (hs : 0 < s.re) : adjointDetProduct E D s = adjointDeletion E β s := by
    refine (eq s hs).trans ?_
    unfold adjointDeletion
    apply prod_congr rfl
    intro j hj
    simp [β,(mem_product.mp hj).1]
  refine ⟨β,fun j hj => by simpa [β,hj] using hγ j hj,hm,?_,hd⟩
  obtain ⟨B,hB⟩ := ray
  refine ⟨max B 1,fun x hx => ?_⟩
  obtain ⟨xb,x1⟩ := max_lt_iff.mp hx
  have p := (adjoint_euler_log_bound E a ha x x1 x le_rfl).1
  have q : HasProd (fun w : {w : P // w ∉ E} => adjointTriple β w.val x)
      (Complex.exp (adjointEulerLog E a x)) :=
    p.congr_fun fun w => adjoint_triple_good E hm _ w.property _
  have r := HasProd.compl_mul (s:=(E : Set P)) (f:=fun w => adjointTriple β w x)
    q (E.hasProd _)
  rw [hB x xb, p.tprod_eq, hd x (zero_lt_one.trans x1), r.tprod_eq, adjoint_triple_bad]

theorem adjoint_det_short [IsTotallyReal F] (E : Finset P) (η C : ℝ) (M : ℕ)
    (hη : 0 < η) (hs : η < 1/8) (hc : 0 ≤ C) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ K : ℝ in atTop, ∀ (a : P → ℂˣ) (D : P → ℂ → ℂ) (f : ℂ → ℂ) (A B : ℝ),
      let S := {z : ℂ | 1-η ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 2 * Real.log K ^ 2}
      adjointDetModels E (fun w s => D w (adjointPrimePower w s)) →
      (∀ w ∉ E, ‖(a w : ℂ)‖ = 1) → adjointDetRay E a D f →
      Differentiable ℂ f → (∀ z ∈ S, f z ≠ 0) →
      (∃ c < Real.pi/3, ∃ B₁, f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓
        𝓟 (Complex.re ⁻¹' Set.Ioo (-1) 2)] fun z => Real.exp (B₁ * Real.exp (c * |z.im|))) →
      A ≤ K^C → B ≤ K^C →
      (∀ z : ℂ, z.re = 2 → ‖f z‖ ≤ A) →
      (∀ z : ℂ, z.re = -1 → ‖f z‖ ≤ B * (2+|z.im|)^M) →
      adjointRayValue E (fun w => adjointTraceSq (a w)) (f 1 * adjointDetProduct E D 1) ∧
      ∀ J : ℂ, adjointRayValue E (fun w => adjointTraceSq (a w)) J →
        J = f 1 * adjointDetProduct E D 1 ∧
        ‖J / adjointZetaDen E 0 - ∑ m ∈ awayIdeals (mixedPrimeSet E) (K^(1/8:ℝ)),
          adjointSmoothCoeff K m * wwEulerCoeff E (fun w => (a w:ℂ)) (m^2)‖ ≤ e K := by
  let R := ∏ w ∈ E, (1 + adjointQ (F:=F) w)^3
  have hr : 0 ≤ R := by
    unfold R adjointQ
    exact prod_nonneg fun _ _ => by positivity
  obtain ⟨U,_,count⟩ := ideal_linear_count F
  obtain ⟨d,tend,short⟩ := adjoint_short_approx E η (C+2) U hη hs (by positivity) count
  refine ⟨adjointShortError η d,tend,?_⟩
  filter_upwards [short,eventually_ge_atTop (14^M * R),eventually_ge_atTop (Real.exp 1),
    (isLittleO_log_rpow_rpow_atTop ((2*M : ℕ) : ℝ) (by norm_num : (0:ℝ) < 1)).bound
      (by norm_num : (0:ℝ) < 1)] with K hshort cost hK poly
  intro a D f A B S models ha ray hf hz order hA hB right left
  obtain ⟨β,hb,hm,hfRay,eq⟩ := adjoint_det_ray_table E a D f models ha ray
  have hj : adjointRayValue E (fun w => adjointTraceSq (a w))
      (f 1 * adjointDeletion E β 1) :=
    ⟨a,β,f,fun w hw => ⟨ha w hw,rfl⟩,hb,hm,hfRay,hf.differentiableOn,hf.continuous.continuousAt,rfl⟩
  rw [eq 1 (by simp)]
  refine ⟨hj,fun J h => ?_⟩
  have idJ := adjoint_ray_value_unique E h hj
  refine ⟨idJ,?_⟩
  rw [idJ]
  obtain ⟨hol,nz⟩ := adjoint_deletion_control E β hb
  refine hshort a (fun s => f s * adjointDeletion E β s) ha
    (adjoint_ray_product E ha hb hm hf hfRay) (hf.mul hol).differentiableOn ?_ ?_
  · rintro z ⟨lo,up,im⟩
    exact mul_ne_zero (hz z ⟨lo,up,im⟩) (nz z (by linarith)).1
  rintro z ⟨lo,up,im⟩
  refine (adjoint_deletion_convexity E β hb f hf A B M order right left z
    (by linarith) up).trans ?_
  have kp := (Real.exp_pos 1).trans_le hK
  have lg : 1 ≤ Real.log K := (Real.le_log_iff_exp_le kp).mpr hK
  have pl : (Real.log K ^ 2)^M ≤ K := by
    rw [← pow_mul]
    simpa only [Real.rpow_natCast,Real.rpow_one,one_mul,Real.norm_eq_abs,abs_of_pos kp,
      abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ Real.log K) (2*M))] using poly
  have m : max A (B * 2^M) ≤ K^C * 2^M := max_le
    (hA.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))))
    (mul_le_mul_of_nonneg_right hB (by positivity))
  calc
    _ ≤ K^C * 2^M * R * (7 * Real.log K ^ 2)^M :=
      mul_le_mul (mul_le_mul_of_nonneg_right m hr)
        (pow_le_pow_left₀ (by positivity) (by nlinarith) M) (by positivity) (by positivity)
    _ = K^C * (14^M * R) * (Real.log K ^ 2)^M := by
      rw [mul_pow,show (14:ℝ) = 2*7 by norm_num,mul_pow]
      ring
    _ ≤ K^C * K * K := mul_le_mul (mul_le_mul_of_nonneg_left cost (by positivity))
      pl (by positivity) (by positivity)
    _ = _ := by rw [Real.rpow_add kp,Real.rpow_two]; ring

end QuadraticTwists.Hilbert.Hecke
