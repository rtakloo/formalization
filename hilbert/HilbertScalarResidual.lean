import HilbertProjectiveMap
import HilbertIntegralUnits

/-! §24. Detect a scalar by the entries of M − M₀₀·1. Squaring
and dividing by det makes each entry invariant under every nonzero
scalar, even at a place where the determinant is negative. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
variable {K : Type} [Field K]

def scalarResidual (M : LocalMat K) (i j : Fin 2) :=
  (M i j - M 0 0 * (1 : LocalMat K) i j)^2 / M.det

theorem residual_scale (M : LocalMat K) (a : Kˣ) (i j : Fin 2) :
    scalarResidual (a.val • M) i j = scalarResidual M i j := by
  rw [scalarResidual,scalarResidual,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,
    smul_eq_mul,mul_assoc,← mul_sub,mul_pow,Matrix.det_smul,Fintype.card_fin]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 a.ne_zero)

def projectiveResidual (x : LocalPGL K) (i j : Fin 2) : K :=
  Quotient.lift (fun g : (LocalMat K)ˣ => scalarResidual g.val i j) (by
    intro g h he
    obtain ⟨a,ha⟩ := local_class_scale (g:=g) (h:=h) (Quotient.sound he)
    change scalarResidual g.val i j = scalarResidual h.val i j
    rw [ha,residual_scale]) x

theorem residual_one (i j : Fin 2) :
    projectiveResidual (1 : LocalPGL K) i j = 0 := by
  change scalarResidual (1 : LocalMat K) i j = 0
  simp [scalarResidual]

theorem residual_zero {x : LocalPGL K} (hx : ∀ i j, projectiveResidual x i j = 0) :
    x = 1 := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  have hg : g.val = g.val 0 0 • (1 : LocalMat K) := by
    ext i j
    have he : scalarResidual g.val i j = 0 := hx i j
    rw [scalarResidual,div_eq_zero_iff] at he
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (he.resolve_right (local_det_ne g)))
  have hn : g.val 0 0 ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at hg
    exact local_det_ne g (by rw [hg,Matrix.det_zero]; infer_instance)
  exact (QuotientGroup.eq_one_iff (N:=localScalars K) g).mpr ⟨Units.mk0 _ hn,hg⟩

theorem residual_map {L : Type} [Field L] (φ : K →+* L) (x : LocalPGL K) (i j : Fin 2) :
    projectiveResidual (pglMap φ x) i j = φ (projectiveResidual x i j) := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  change scalarResidual (φ.mapMatrix g.val) i j = φ (scalarResidual g.val i j)
  rw [scalarResidual,scalarResidual,← RingHom.map_det,map_div₀,map_pow,map_sub,map_mul]
  simp [RingHom.mapMatrix_apply,Matrix.one_apply,apply_ite φ]

theorem residual_integral {L : Type} [NormedField L] [IsUltrametricDist L]
    {x : LocalPGL L} (hx : x ∈ integralPGL L) (i j : Fin 2) :
    ‖projectiveResidual x i j‖ ≤ 1 := by
  obtain ⟨g,⟨he,hd⟩,rfl⟩ := (integral_PGL_iff L x).mp hx
  change ‖scalarResidual g.val i j‖ ≤ 1
  rw [scalarResidual,norm_div,hd,div_one,norm_pow]
  refine pow_le_one₀ (norm_nonneg _) ?_
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (he i j) ?_)
  rw [norm_neg,norm_mul]
  exact mul_le_one₀ (he 0 0) (norm_nonneg _) (by by_cases h : i = j <;> simp [Matrix.one_apply,h])

end QuadraticTwists.Hilbert.Hecke
