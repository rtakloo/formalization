import HilbertAdjointConductorCap
import HilbertAdjointFrobenius
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! §29, lines 6879–6889. The trace-free summand of the parameter tensored
with its dual, in the coordinates used for the local Euler determinant. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Matrix Module Finset
open scoped TensorProduct Classical
set_option maxHeartbeats 4000000
local notation "V" => adjointSpace 2
local notation "W" => adjointSpace 3
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

def harmonicOuter : V ⊗[ℂ] V →ₗ[ℂ] M :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun x y : V => vecMulVec x y)
    (by intros; ext; simp [vecMulVec_apply,add_mul])
    (by intros; ext; simp [vecMulVec_apply,mul_assoc])
    (by intros; ext; simp [vecMulVec_apply,mul_add])
    (by intros; ext; simp [vecMulVec_apply,mul_left_comm]))

theorem harmonic_outer_bijective : Function.Bijective harmonicOuter := by
  have surj : Function.Surjective harmonicOuter := by
    intro X
    refine ⟨(fun i => X i 0) ⊗ₜ[ℂ] ![1,0] + (fun i => X i 1) ⊗ₜ[ℂ] ![0,1],?_⟩
    rw [map_add]
    change vecMulVec _ _ + vecMulVec _ _ = X
    ext i j
    fin_cases j <;> simp [vecMulVec_apply]
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr surj,surj⟩
  simp [finrank_tensorProduct,finrank_matrix,adjointSpace]

def harmonicOuterEquiv := LinearEquiv.ofBijective harmonicOuter harmonic_outer_bijective

theorem harmonic_outer_map (A B : M) (z : V ⊗[ℂ] V) :
    harmonicOuter (TensorProduct.map (toLin' A) (toLin' Bᵀ) z) =
      A * harmonicOuter z * B := by
  induction z with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,mul_add,add_mul]
  | tmul x y =>
    rw [TensorProduct.map_tmul]
    change vecMulVec (A *ᵥ x) (Bᵀ *ᵥ y) = A * vecMulVec x y * B
    ext i j
    simp only [vecMulVec_apply,mulVec,dotProduct,mul_apply,Fin.sum_univ_two,transpose_apply]
    ring

def harmonicTraceless : W →ₗ[ℂ] M where
  toFun x := !![x 0,x 1;x 2,-x 0]
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' c x := by ext i j; fin_cases i <;> fin_cases j <;> simp

def harmonicEntries : M →ₗ[ℂ] W where
  toFun X := ![X 0 0,X 0 1,X 1 0]
  map_add' X Y := by ext i; fin_cases i <;> rfl
  map_smul' c X := by ext i; fin_cases i <;> rfl

theorem harmonic_traceless_injective : Function.Injective harmonicTraceless := by
  apply Function.LeftInverse.injective (g := harmonicEntries)
  intro x
  ext i
  fin_cases i <;> rfl

theorem harmonic_trace_zero (x : W) : trace (harmonicTraceless x) = 0 := by
  rw [trace_fin_two]
  exact add_neg_cancel _

theorem harmonic_traceless_entries (X : M) (h : trace X = 0) :
    harmonicTraceless (harmonicEntries X) = X := by
  rw [trace_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;> try rfl
  exact (eq_neg_of_add_eq_zero_right h).symm

variable {G : Type} [Group G] (ρ : G →* Mˣ) (N : M)

def harmonicWDStandard : Representation ℂ G V where
  toFun g := toLin' (ρ g).val
  map_one' := by rw [map_one,Units.val_one,toLin'_one]; rfl
  map_mul' g h := by rw [map_mul,Units.val_mul,toLin'_mul]; rfl

def harmonicWDDual : Representation ℂ G V where
  toFun g := toLin' (((ρ g)⁻¹).val)ᵀ
  map_one' := by simp; rfl
  map_mul' g h := by rw [map_mul,_root_.mul_inv_rev,Units.val_mul,transpose_mul,toLin'_mul]; rfl

def harmonicConjugate (g : Mˣ) : W →ₗ[ℂ] W where
  toFun x := harmonicEntries (g.val * harmonicTraceless x * (g⁻¹).val)
  map_add' x y := by rw [map_add,mul_add,add_mul,map_add]
  map_smul' c x := by simp only [map_smul, mul_smul_comm,smul_mul_assoc,RingHom.id_apply]

theorem harmonic_conjugate_apply (g : Mˣ) (x : W) :
    harmonicTraceless (harmonicConjugate g x) = g.val * harmonicTraceless x * (g⁻¹).val :=
  harmonic_traceless_entries _ ((trace_units_conj g _).trans (harmonic_trace_zero x))

def harmonicWDAdjoint : Representation ℂ G W where
  toFun g := harmonicConjugate (ρ g)
  map_one' := by
    apply LinearMap.ext; intro x
    apply harmonic_traceless_injective
    change harmonicTraceless (harmonicConjugate (ρ 1) x) = harmonicTraceless x
    rw [harmonic_conjugate_apply,map_one]
    simp
  map_mul' g h := by
    apply LinearMap.ext; intro x
    apply harmonic_traceless_injective
    change harmonicTraceless (harmonicConjugate (ρ (g*h)) x) =
      harmonicTraceless (harmonicConjugate (ρ g) (harmonicConjugate (ρ h) x))
    simp only [harmonic_conjugate_apply,map_mul,_root_.mul_inv_rev,Units.val_mul,mul_assoc]

def harmonicWDMonodromy : Module.End ℂ W where
  toFun x := harmonicEntries (N * harmonicTraceless x - harmonicTraceless x * N)
  map_add' x y := by rw [map_add,mul_add,add_mul,add_sub_add_comm,map_add]
  map_smul' c x := by simp only [map_smul,mul_smul_comm,smul_mul_assoc,← smul_sub,RingHom.id_apply]

theorem harmonic_commutator_apply (x : W) :
    harmonicTraceless (harmonicWDMonodromy N x) = N * harmonicTraceless x - harmonicTraceless x * N :=
  harmonic_traceless_entries _ (by rw [trace_sub,trace_mul_comm,sub_self])

def harmonicWDInclusion : W →ₗ[ℂ] V ⊗[ℂ] V :=
  harmonicOuterEquiv.symm.toLinearMap.comp harmonicTraceless

theorem harmonic_outer_inclusion (x : W) :
    harmonicOuter (harmonicWDInclusion x) = harmonicTraceless x :=
  harmonicOuterEquiv.apply_symm_apply _

theorem harmonic_wd_intertwining :
    Function.Injective harmonicWDInclusion ∧
    (∀ g x, harmonicWDInclusion (harmonicWDAdjoint ρ g x) =
      ((harmonicWDStandard ρ).tprod (harmonicWDDual ρ)) g (harmonicWDInclusion x)) ∧
    ∀ x, harmonicWDInclusion (harmonicWDMonodromy N x) =
      adjointTensorN (toLin' N) (toLin' (-N)ᵀ) (harmonicWDInclusion x) := by
  refine ⟨harmonicOuterEquiv.symm.injective.comp harmonic_traceless_injective,?_,?_⟩
  · intro g x
    apply harmonic_outer_bijective.1
    change harmonicOuter (harmonicWDInclusion (harmonicConjugate (ρ g) x)) =
      harmonicOuter (TensorProduct.map (toLin' (ρ g).val) (toLin' ((ρ g)⁻¹).valᵀ)
        (harmonicWDInclusion x))
    rw [harmonic_outer_inclusion,harmonic_conjugate_apply,harmonic_outer_map,harmonic_outer_inclusion]
  intro x
  apply harmonic_outer_bijective.1
  rw [harmonic_outer_inclusion,harmonic_commutator_apply]
  have a := harmonic_outer_map N 1 (harmonicWDInclusion x)
  have b := harmonic_outer_map 1 (-N) (harmonicWDInclusion x)
  simp only [transpose_one,toLin'_one,harmonic_outer_inclusion,mul_one,one_mul] at a b
  simp only [adjointTensorN,LinearMap.add_apply,map_add,a,b,mul_neg,sub_eq_add_neg]

theorem harmonic_fixed_trace_iff (H : Subgroup G) (x : W) :
    x ∈ adjointFixedKernel (harmonicWDAdjoint ρ) (harmonicWDMonodromy N) H ↔
    harmonicTraceless x ∈ adjointInertialTraceFree (fun g : H => (ρ g.val).val) N := by
  have fixed (g : H) : harmonicConjugate (ρ g.val) x = x ↔
      (ρ g.val).val * harmonicTraceless x = harmonicTraceless x * (ρ g.val).val := by
    rw [← harmonic_traceless_injective.eq_iff,harmonic_conjugate_apply]
    constructor
    · intro h
      have h' := congrArg (fun A : M => A * (ρ g.val).val) h
      simpa only [mul_assoc,Units.inv_mul,mul_one] using h'
    intro h
    rw [h,mul_assoc,Units.mul_inv,mul_one]
  have mono : harmonicWDMonodromy N x = 0 ↔ N * harmonicTraceless x = harmonicTraceless x * N := by
    rw [← harmonic_traceless_injective.eq_iff,harmonic_commutator_apply,map_zero,sub_eq_zero]
  exact ⟨fun h => ⟨⟨fun g => (fixed g).mp (h.1 g),mono.mp h.2⟩,harmonic_trace_zero x⟩,
    fun h => ⟨fun g => (fixed g).mpr (h.1.1 g),mono.mpr h.1.2⟩⟩

theorem harmonic_fixed_trace_rank (H : Subgroup G) :
    finrank ℂ (adjointFixedKernel (harmonicWDAdjoint ρ) (harmonicWDMonodromy N) H) =
    finrank ℂ (adjointInertialTraceFree (fun g : H => (ρ g.val).val) N) := by
  let A := adjointFixedKernel (harmonicWDAdjoint ρ) (harmonicWDMonodromy N) H
  let B := adjointInertialTraceFree (fun g : H => (ρ g.val).val) N
  let f := (harmonicTraceless.comp A.subtype).codRestrict B
    (fun x => (harmonic_fixed_trace_iff ρ N H x).mp x.property)
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ h => Subtype.ext (harmonic_traceless_injective (congrArg Subtype.val h)),?_⟩
    intro y
    have eq := harmonic_traceless_entries y.val y.property.2
    refine ⟨⟨harmonicEntries y.val,(harmonic_fixed_trace_iff ρ N H _).mpr ?_⟩,Subtype.ext eq⟩
    rw [eq]
    exact y.property
  exact (LinearEquiv.ofBijective f hf).finrank_eq

/-- All ranks are taken on the determinant's trace-free kernels. The wild
part uses zero monodromy, as in the lower-numbering conductor formula. -/
def harmonicTraceConductor (J : ℕ → Subgroup G) (r : ℕ) : ℝ :=
  (3 - (finrank ℂ (adjointInertialTraceFree (fun g : J 0 => (ρ g.val).val) N) : ℝ)) +
    ∑ i ∈ range r, ((Nat.card (J (i+1)):ℝ) / Nat.card (J 0)) *
      (3 - (finrank ℂ (adjointInertialTraceFree (fun g : J (i+1) => (ρ g.val).val) 0) : ℝ))

theorem harmonic_trace_realization [Fintype G] (J : ℕ → Subgroup G) (r : ℕ) (B : ℝ)
    (standard : adjointWDConductor (harmonicWDStandard ρ) (toLin' N) J r ≤ B)
    (dual : adjointWDConductor (harmonicWDDual ρ) (toLin' (-N)ᵀ) J r ≤ B) :
    adjointWDRealization (harmonicTraceConductor ρ N J r) B := by
  obtain ⟨inj,act,comm⟩ := harmonic_wd_intertwining ρ N
  refine ⟨G,inferInstance,inferInstance,harmonicWDStandard ρ,harmonicWDDual ρ,
    harmonicWDAdjoint ρ,toLin' N,toLin' (-N)ᵀ,harmonicWDMonodromy N,harmonicWDInclusion,
    J,r,inj,act,comm,standard,dual,?_⟩
  have zero : harmonicWDMonodromy 0 = 0 := by
    apply LinearMap.ext
    intro x
    apply harmonic_traceless_injective
    simp [harmonic_commutator_apply]
  have rank (H : Subgroup G) := harmonic_fixed_trace_rank ρ 0 H
  rw [zero] at rank
  have dim : finrank ℂ W = 3 := by simp [adjointSpace]
  simp only [harmonicTraceConductor,adjointWDConductor,adjointFixedCodim,dim,
    harmonic_fixed_trace_rank,rank,Nat.cast_ofNat]

end QuadraticTwists.Hilbert.Hecke
