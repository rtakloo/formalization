import Manin.UnitaryExampleChart

/-! Example 9.4. Homogenization in a frame of the twisting line
transported by its torus linearization. The coordinate s is the
canonical section in that frame. Its value may be zero. -/
namespace Manin
variable {K : Type*} [Field K] (σ : K ≃+* K)

/-- The first weight of the inverse adjoint action. The central
weight is its product with its conjugate. -/
noncomputable def unitaryExampleWeight (b : K) : K := σ b / b^2

theorem unitary_example_weight_mul (b c : K) :
    unitaryExampleWeight σ (b*c) = unitaryExampleWeight σ b * unitaryExampleWeight σ c := by
  simp only [unitaryExampleWeight,map_mul,mul_pow,div_eq_mul_inv,mul_inv_rev]
  ring

theorem unitary_example_weight_inverse (hs : Function.Involutive σ) {b : K} (hb : b ≠ 0) :
    b^2 / σ b * unitaryExampleWeight σ b = 1 ∧
    b * σ b * (unitaryExampleWeight σ b * σ (unitaryExampleWeight σ b)) = 1 := by
  have hb' : σ b ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hb
  simp only [unitaryExampleWeight,map_div₀,map_pow,hs b]
  constructor <;> field_simp
  ring

theorem unitary_example_diag_mul (a b : K) :
    unitaryExampleDiag σ a * unitaryExampleDiag σ b = unitaryExampleDiag σ (a*b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unitaryExampleDiag,Matrix.mul_apply,Fin.sum_univ_succ,div_eq_mul_inv,mul_inv_rev] <;>
    ring

/-- The affine operation has a free translation parameter q. For
homogeneous coordinates q is the product of r and the section s. -/
noncomputable def unitaryExampleAffine (q b : K) (p z : K × K) : K × K :=
  let w := unitaryExampleWeight σ b
  (w*z.1 + q*p.1, w*σ w*z.2 + q*p.2 + (p.1*σ (w*z.1) - w*z.1*σ p.1)/2)

noncomputable def unitaryExampleHom (s b : K) (p : K × K) (t : K × K × K) : K × K × K :=
  (t.1,unitaryExampleAffine σ (t.1*s) b p t.2)

theorem unitary_example_affine_comp {q : K} (hq : σ q = q) (b c : K) (p u z : K × K) :
    unitaryExampleAffine σ q c u (unitaryExampleAffine σ q b p z) =
      unitaryExampleAffine σ q (b*c) (unitaryExampleAffine σ 1 c u p) z := by
  apply Prod.ext <;>
    simp only [unitaryExampleAffine,unitary_example_weight_mul,map_mul,map_add,map_one,hq] <;> ring

theorem unitary_example_hom_identity (s : K) (t : K × K × K) :
    unitaryExampleHom σ s 1 (0,0) t = t := by
  rcases t with ⟨r,x,u⟩
  simp [unitaryExampleHom,unitaryExampleAffine,unitaryExampleWeight]

theorem unitary_example_hom_comp {s : K} (hs : σ s = s) (b c : K)
    (p u : K × K) (t : K × K × K) (hr : σ t.1 = t.1) :
    unitaryExampleHom σ s c u (unitaryExampleHom σ s b p t) =
      unitaryExampleHom σ s (b*c) (unitaryExampleAffine σ 1 c u p) t :=
  Prod.ext rfl (unitary_example_affine_comp σ
    (q := t.1*s) (by rw [map_mul,hr,hs]) b c p u t.2)

/-- Scaling both the twisting coordinate and the section is a change
of frame. This identity also applies when the section vanishes. -/
theorem unitary_example_affine_scale {a : K} (ha : σ a = a) (q b : K) (p z : K × K) :
    unitaryExampleAffine σ (a*q) b p (a • z) = a • unitaryExampleAffine σ q b p z := by
  rcases z with ⟨x,u⟩
  change unitaryExampleAffine σ (a*q) b p (a*x,a*u) =
    (a*(unitaryExampleAffine σ q b p (x,u)).1,a*(unitaryExampleAffine σ q b p (x,u)).2)
  apply Prod.ext <;> simp only [unitaryExampleAffine,map_mul,ha] <;> ring

theorem unitary_example_hom_transition {a : K} (ha : σ a = a) (s b : K)
    (p : K × K) (t : K × K × K) :
    unitaryExampleHom σ (a*s) b p (t.1,a • t.2) =
      (t.1,a • (unitaryExampleHom σ s b p t).2) := by
  refine Prod.ext rfl ?_
  change unitaryExampleAffine σ (t.1*(a*s)) b p (a • t.2) =
    a • unitaryExampleAffine σ (t.1*s) b p t.2
  rw [mul_left_comm,unitary_example_affine_scale σ ha]

theorem unitary_example_hom_scale {a : K} (ha : σ a = a) (s b : K)
    (p : K × K) (t : K × K × K) :
    unitaryExampleHom σ s b p (a • t) = a • unitaryExampleHom σ s b p t := by
  refine Prod.ext rfl ?_
  change unitaryExampleAffine σ (a*t.1*s) b p (a • t.2) =
    a • unitaryExampleAffine σ (t.1*s) b p t.2
  rw [mul_assoc,unitary_example_affine_scale σ ha]

theorem unitary_example_hom_add (s b : K) (p : K × K) (t u : K × K × K) :
    unitaryExampleHom σ s b p (t+u) =
      unitaryExampleHom σ s b p t + unitaryExampleHom σ s b p u := by
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;>
    simp only [unitaryExampleHom,unitaryExampleAffine,Prod.fst_add,Prod.snd_add,
      mul_add,map_add] <;> ring

/-- The translation summand disappears both over the zero locus of s
and on the hyperplane at infinity. The linear bracket summand survives. -/
theorem unitary_example_hom_zero {s : K} (b : K) (p : K × K) (t : K × K × K)
    (h : s = 0 ∨ t.1 = 0) :
    unitaryExampleHom σ s b p t = (t.1,unitaryExampleAffine σ 0 b p t.2) := by
  have hz : t.1*s = 0 := mul_eq_zero.mpr h.symm
  simp only [unitaryExampleHom,hz]

theorem unitary_example_hom_infinity (s b : K) (p : K × K) (t : K × K × K) :
    (unitaryExampleHom σ s b p t).1 = 0 ↔ t.1 = 0 := Iff.rfl

theorem unitary_example_hom_open {s : K} (hs : σ s = s) (b : K) (p z : K × K) :
    unitaryExampleHom σ s b p (1,s • z) = (1,s • unitaryExampleAffine σ 1 b p z) := by
  refine Prod.ext rfl ?_
  change unitaryExampleAffine σ (1*s) b p (s • z) = s • unitaryExampleAffine σ 1 b p z
  rw [mul_comm (1 : K) s,unitary_example_affine_scale σ hs]

variable [CharZero K]

theorem unitary_example_exp_move (hs : Function.Involutive σ) {b : K} (hb : b ≠ 0)
    (x u : K) :
    unitaryExampleExp σ x u * unitaryExampleDiag σ b =
      unitaryExampleDiag σ b *
        unitaryExampleExp σ (unitaryExampleWeight σ b*x)
          (unitaryExampleWeight σ b*σ (unitaryExampleWeight σ b)*u) := by
  obtain ⟨hx,hu⟩ := unitary_example_weight_inverse σ hs hb
  rw [unitary_example_exp_conjugate σ hs hb,← mul_assoc,hx,one_mul,
    ← mul_assoc _ _ u,hu,one_mul]

/-- On the exponential chart the pair appearing in homogeneous
coordinates is exactly the unipotent part of the right product. -/
theorem unitary_example_action_matrix (hs : Function.Involutive σ) (a : K)
    {b : K} (hb : b ≠ 0) (p z : K × K) :
    (unitaryExampleDiag σ a * unitaryExampleExp σ z.1 z.2) *
      (unitaryExampleDiag σ b * unitaryExampleExp σ p.1 p.2) =
      unitaryExampleDiag σ (a*b) *
        unitaryExampleExp σ (unitaryExampleAffine σ 1 b p z).1
          (unitaryExampleAffine σ 1 b p z).2 := by
  rw [mul_assoc,← mul_assoc (unitaryExampleExp σ z.1 z.2),unitary_example_exp_move σ hs hb,
    mul_assoc (unitaryExampleDiag σ b),unitary_example_bch,← mul_assoc,
    unitary_example_diag_mul]
  simp only [unitaryExampleAffine,one_mul]

end Manin
