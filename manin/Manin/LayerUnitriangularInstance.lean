import Manin.LayerDifferentCompletion
import Manin.LayerPlaces
import Mathlib.Data.Matrix.Notation
import Mathlib.GroupTheory.Nilpotent

/-! The nonabelian quadratic BCH calculation for the upper unitriangular group
of 3-by-3 matrices. The group law and Lie bracket are verified as matrix
operations. Scalar extension gives the logarithm in the exact tensor product
required by the finite-place application. -/

namespace Manin
open Filter IsDedekindDomain LieModule TensorProduct Polynomial
open scoped NumberField Matrix
noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-! ### The matrix group and integral points -/

/-- Matrix entries in the order (1,2), (2,3), (1,3). -/
@[ext] structure LayerUT (K : Type*) where
  x : K
  y : K
  z : K

instance layerUTGroup : Group (LayerUT K) where
  one := ⟨0,0,0⟩
  mul g h := ⟨g.x + h.x, g.y + h.y, g.z + h.z + g.x * h.y⟩
  inv g := ⟨-g.x, -g.y, g.x * g.y - g.z⟩
  mul_assoc a b c := by
    ext
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
    · change a.z+b.z+a.x*b.y+c.z+(a.x+b.x)*c.y = a.z+(b.z+c.z+b.x*c.y)+a.x*(b.y+c.y)
      ring
  one_mul a := by
    refine LayerUT.ext (zero_add _) (zero_add _) ?_
    change 0+a.z+0*a.y = a.z
    ring
  mul_one a := by
    refine LayerUT.ext (add_zero _) (add_zero _) ?_
    change a.z+0+a.x*0 = a.z
    ring
  inv_mul_cancel a := by
    refine LayerUT.ext (neg_add_cancel _) (neg_add_cancel _) ?_
    change a.x*a.y-a.z+a.z+(-a.x)*a.y = 0
    ring

theorem layerUT_mul (g h : LayerUT K) :
    g*h = ⟨g.x+h.x,g.y+h.y,g.z+h.z+g.x*h.y⟩ := rfl

theorem layerUT_one : (1 : LayerUT K) = ⟨0,0,0⟩ := rfl

theorem layerUT_inv (g : LayerUT K) :
    g⁻¹ = ⟨-g.x,-g.y,g.x*g.y-g.z⟩ := rfl

def layerUTMat (g : LayerUT K) : Matrix (Fin 3) (Fin 3) K :=
  !![1,g.x,g.z; 0,1,g.y; 0,0,1]

theorem layerUT_mat_injective : Function.Injective (layerUTMat (K := K)) := by
  intro g h e
  exact LayerUT.ext (congrArg (fun A => A 0 1) e) (congrArg (fun A => A 1 2) e)
    (congrArg (fun A => A 0 2) e)

theorem layerUT_mat_mul (g h : LayerUT K) :
    layerUTMat (g * h) = layerUTMat g * layerUTMat h := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [layerUTMat, Matrix.mul_apply, Fin.sum_univ_succ, layerUT_mul] <;> ring

theorem layerUT_mat_one : layerUTMat (1 : LayerUT K) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply, layerUTMat, layerUT_one]

theorem layerUT_mat_inverse (g : LayerUT K) :
    layerUTMat g * layerUTMat g⁻¹ = 1 ∧ layerUTMat g⁻¹ * layerUTMat g = 1 := by
  rw [← layerUT_mat_mul, ← layerUT_mat_mul, mul_inv_cancel, inv_mul_cancel, layerUT_mat_one]
  exact ⟨rfl, rfl⟩

/-- Integral points in the matrix coordinates. -/
def layerUTIntegral (O : Subring K) : Subgroup (LayerUT K) where
  carrier := {g | g.x ∈ O ∧ g.y ∈ O ∧ g.z ∈ O}
  one_mem' := ⟨O.zero_mem,O.zero_mem,O.zero_mem⟩
  mul_mem' := by
    rintro g h ⟨gx,gy,gz⟩ ⟨hx,hy,hz⟩
    exact ⟨O.add_mem gx hx,O.add_mem gy hy,O.add_mem (O.add_mem gz hz) (O.mul_mem gx hy)⟩
  inv_mem' := by
    rintro g ⟨gx,gy,gz⟩
    exact ⟨O.neg_mem gx,O.neg_mem gy,O.sub_mem (O.mul_mem gx gy) gz⟩

/-! ### Strictly upper triangular matrices and the Lie lower central series -/

/-- Strictly upper triangular matrices, in the same entry order. -/
def LayerUTLie (K : Type*) := K × K × K

instance layerUTLieRing : LieRing (LayerUTLie K) where
  toAddCommGroup := inferInstanceAs (AddCommGroup (K × K × K))
  bracket x y := (0,0,x.1 * y.2.1 - y.1 * x.2.1)
  add_lie x y z := by
    refine Prod.ext (zero_add _).symm (Prod.ext (zero_add _).symm ?_)
    change (x.1+y.1)*z.2.1-z.1*(x.2.1+y.2.1) =
      x.1*z.2.1-z.1*x.2.1 + (y.1*z.2.1-z.1*y.2.1)
    ring
  lie_add x y z := by
    refine Prod.ext (zero_add _).symm (Prod.ext (zero_add _).symm ?_)
    change x.1*(y.2.1+z.2.1)-(y.1+z.1)*x.2.1 =
      x.1*y.2.1-y.1*x.2.1 + (x.1*z.2.1-z.1*x.2.1)
    ring
  lie_self x := by
    exact Prod.ext rfl (Prod.ext rfl (sub_self (x.1*x.2.1)))
  leibniz_lie x y z := by
    refine Prod.ext (zero_add _).symm (Prod.ext (zero_add _).symm ?_)
    change x.1*0-0*x.2.1 = 0*z.2.1-z.1*0 + (y.1*0-0*y.2.1)
    ring

instance layerUTLieAlgebra : LieAlgebra K (LayerUTLie K) where
  toModule := inferInstanceAs (Module K (K × K × K))
  lie_smul t x y := by
    refine Prod.ext (mul_zero t).symm (Prod.ext (mul_zero t).symm ?_)
    change x.1*(t*y.2.1)-(t*y.1)*x.2.1 = t*(x.1*y.2.1-y.1*x.2.1)
    ring

theorem layerUT_lie (x y : LayerUTLie K) :
    ⁅x,y⁆ = ((0,0,x.1*y.2.1-y.1*x.2.1) : LayerUTLie K) := rfl

def layerUTLieMat (x : LayerUTLie K) : Matrix (Fin 3) (Fin 3) K :=
  !![0,x.1,x.2.2; 0,0,x.2.1; 0,0,0]

theorem layerUT_lie_mat (x y : LayerUTLie K) :
    layerUTLieMat ⁅x,y⁆ = layerUTLieMat x * layerUTLieMat y -
      layerUTLieMat y * layerUTLieMat x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [layerUTLieMat, layerUT_lie, Matrix.mul_apply, Fin.sum_univ_succ]

def layerUTCenter (K : Type*) [Field K] : LieIdeal K (LayerUTLie K) where
  carrier := {x | x.1 = 0 ∧ x.2.1 = 0}
  zero_mem' := ⟨rfl,rfl⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    change x.1 + y.1 = 0 ∧ x.2.1 + y.2.1 = 0
    simp [hx,hy,hx',hy']
  smul_mem' := by
    rintro a x ⟨hx,hx'⟩
    change a*x.1 = 0 ∧ a*x.2.1 = 0
    simp [hx,hx']
  lie_mem := by intros; exact ⟨rfl,rfl⟩

theorem layerUT_derived :
    LieModule.lowerCentralSeries K (LayerUTLie K) (LayerUTLie K) 1 = layerUTCenter K := by
  rw [show (1 : ℕ) = 0+1 from rfl, LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
  refine le_antisymm ((LieSubmodule.lie_le_iff _ _ _).mpr fun _ _ _ _ => ⟨rfl,rfl⟩) ?_
  rintro ⟨x,y,z⟩ ⟨hx,hy⟩
  change x = 0 at hx
  change y = 0 at hy
  subst x
  subst y
  let a : LayerUTLie K := (z,0,0)
  let b : LayerUTLie K := (0,1,0)
  have e : ((0,0,z) : LayerUTLie K) = ⁅a,b⁆ := by
    rw [layerUT_lie]
    simp [a,b]
  rw [e]
  exact LieSubmodule.lie_mem_lie (x := a) (m := b) (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)

theorem layerUT_class_two :
    LieModule.lowerCentralSeries K (LayerUTLie K) (LayerUTLie K) 2 = ⊥ := by
  rw [show (2 : ℕ) = 1+1 from rfl, LieModule.lowerCentralSeries_succ, layerUT_derived]
  refine bot_unique ((LieSubmodule.lie_le_iff _ _ _).mpr ?_)
  rintro x _ y ⟨hy,hy'⟩
  rw [LieSubmodule.mem_bot, layerUT_lie]
  change y.1 = 0 at hy
  change y.2.1 = 0 at hy'
  simp [hy, hy']

theorem layerUT_nilpotent : LieModule.IsNilpotent (LayerUTLie K) (LayerUTLie K) :=
  (LieModule.isNilpotent_iff K _ _).mpr ⟨2,layerUT_class_two⟩

/-! ### Exponential, logarithm and the positive commutator -/

def layerUTLog (g : LayerUT K) : LayerUTLie K :=
  (g.x, g.y, g.z - g.x*g.y/2)

def layerUTExp (x : LayerUTLie K) : LayerUT K :=
  ⟨x.1, x.2.1, x.2.2 + x.1*x.2.1/2⟩

theorem layerUT_log_exp (x : LayerUTLie K) : layerUTLog (layerUTExp x) = x := by
  exact Prod.ext rfl (Prod.ext rfl (add_sub_cancel_right x.2.2 (x.1*x.2.1/2)))

theorem layerUT_exp_log (g : LayerUT K) : layerUTExp (layerUTLog g) = g := by
  exact LayerUT.ext rfl rfl (sub_add_cancel g.z (g.x*g.y/2))

theorem layerUT_log_mul [CharZero K] (g h : LayerUT K) :
    layerUTLog (g*h) = layerUTLog g + layerUTLog h +
      (2 : K)⁻¹ • ⁅layerUTLog g, layerUTLog h⁆ := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change g.x+h.x = g.x+h.x+2⁻¹*0
    ring
  · change g.y+h.y = g.y+h.y+2⁻¹*0
    ring
  · change g.z+h.z+g.x*h.y-(g.x+h.x)*(g.y+h.y)/2 =
      g.z-g.x*g.y/2+(h.z-h.x*h.y/2)+2⁻¹*(g.x*h.y-h.x*g.y)
    ring

theorem layerUT_log_inv [CharZero K] (g : LayerUT K) :
    layerUTLog g⁻¹ = -layerUTLog g := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change g.x*g.y-g.z-(-g.x)*(-g.y)/2 = -(g.z-g.x*g.y/2)
  ring

theorem layerUT_commutator (g h : LayerUT K) :
    g*h*g⁻¹*h⁻¹ = ⟨0,0,g.x*h.y-h.x*g.y⟩ := by
  rw [layerUT_inv, layerUT_inv, layerUT_mul, layerUT_mul, layerUT_mul]
  ext <;> dsimp <;> ring

theorem layerUT_log_commutator (g h : LayerUT K) :
    layerUTLog (g*h*g⁻¹*h⁻¹) = ⁅layerUTLog g, layerUTLog h⁆ := by
  rw [layerUT_commutator, layerUT_lie]
  simp [layerUTLog]

theorem layerUT_noncommutative :
    ∃ g h : LayerUT K, g*h*g⁻¹*h⁻¹ ≠ 1 := by
  refine ⟨⟨1,0,0⟩,⟨0,1,0⟩,?_⟩
  rw [layerUT_commutator, layerUT_one]
  simp

theorem layerUT_mat_exp (x : LayerUTLie K) :
    layerUTMat (layerUTExp x) =
      1 + layerUTLieMat x + (2 : K)⁻¹ • (layerUTLieMat x * layerUTLieMat x) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [layerUTMat, layerUTExp, layerUTLieMat, Matrix.mul_apply, Matrix.one_apply,
      Fin.sum_univ_succ, div_eq_mul_inv, mul_comm]

theorem layerUT_mat_log (g : LayerUT K) :
    layerUTLieMat (layerUTLog g) =
      (layerUTMat g - 1) - (2 : K)⁻¹ • ((layerUTMat g - 1) * (layerUTMat g - 1)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [layerUTMat, layerUTLog, layerUTLieMat, Matrix.mul_apply, Matrix.one_apply,
      Fin.sum_univ_succ, div_eq_mul_inv, mul_comm]

theorem layerUT_matrix_iff (M : Matrix (Fin 3) (Fin 3) K) :
    M ∈ Set.range layerUTMat ↔ (∀ i, M i i = 1) ∧ ∀ i j, j < i → M i j = 0 := by
  constructor
  · rintro ⟨g,rfl⟩
    constructor
    · intro i
      fin_cases i <;> simp [layerUTMat]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact (by exfalso; revert hij; decide)
  · rintro ⟨hd,hl⟩
    refine ⟨⟨M 0 1,M 1 2,M 0 2⟩,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact (hd _).symm | exact (hl _ _ (by decide)).symm

theorem layerUT_integral_iff (O : Subring K) (g : LayerUT K) :
    g ∈ layerUTIntegral O ↔ ∀ i j, layerUTMat g i j ∈ O := by
  constructor
  · rintro ⟨hx,hy,hz⟩ i j
    fin_cases i <;> fin_cases j <;> first | exact hx | exact hy | exact hz | exact O.one_mem |
      exact O.zero_mem
  · exact fun h => ⟨h 0 1,h 1 2,h 0 2⟩

/-! ### Group lower central series -/

def layerUTVertical (K : Type*) [Field K] : Subgroup (LayerUT K) where
  carrier := {g | g.x = 0 ∧ g.y = 0}
  one_mem' := ⟨rfl,rfl⟩
  mul_mem' := by
    rintro g h ⟨gx,gy⟩ ⟨hx,hy⟩
    change g.x+h.x = 0 ∧ g.y+h.y = 0
    simp [gx,gy,hx,hy]
  inv_mem' := by
    rintro g ⟨gx,gy⟩
    change -g.x = 0 ∧ -g.y = 0
    simp [gx,gy]

theorem layerUT_group_derived :
    _root_.lowerCentralSeries (LayerUT K) 1 = layerUTVertical K := by
  change ⁅(⊤ : Subgroup (LayerUT K)),⊤⁆ = _
  refine le_antisymm (Subgroup.commutator_le.mpr ?_) ?_
  · intro g _ h _
    change g*h*g⁻¹*h⁻¹ ∈ layerUTVertical K
    rw [layerUT_commutator]
    exact ⟨rfl,rfl⟩
  · rintro ⟨x,y,z⟩ ⟨hx,hy⟩
    change x = 0 at hx
    change y = 0 at hy
    subst x
    subst y
    let g : LayerUT K := ⟨z,0,0⟩
    let h : LayerUT K := ⟨0,1,0⟩
    have e : (⟨0,0,z⟩ : LayerUT K) = g*h*g⁻¹*h⁻¹ := by rw [layerUT_commutator]; simp [g,h]
    rw [e]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)

theorem layerUT_group_class_two :
    _root_.lowerCentralSeries (LayerUT K) 2 = ⊥ := by
  change ⁅_root_.lowerCentralSeries (LayerUT K) 1,(⊤ : Subgroup (LayerUT K))⁆ = ⊥
  rw [layerUT_group_derived]
  refine bot_unique (Subgroup.commutator_le.mpr ?_)
  rintro g ⟨gx,gy⟩ h _
  change g*h*g⁻¹*h⁻¹ ∈ (⊥ : Subgroup (LayerUT K))
  rw [Subgroup.mem_bot,layerUT_commutator,layerUT_one]
  simp [gx,gy]

theorem layerUT_log_derived (g : LayerUT K) :
    layerUTLog g ∈ LieModule.lowerCentralSeries K (LayerUTLie K) (LayerUTLie K) 1 ↔
      g ∈ _root_.lowerCentralSeries (LayerUT K) 1 := by
  rw [layerUT_derived,layerUT_group_derived]
  rfl

/-! ### Scalar extension, logarithm and the exponential line -/

def layerUTX (K : Type*) [Field K] : LayerUTLie K := (1,0,0)
def layerUTY (K : Type*) [Field K] : LayerUTLie K := (0,1,0)
def layerUTZ (K : Type*) [Field K] : LayerUTLie K := (0,0,1)

theorem layerUT_decompose (x : LayerUTLie K) :
    x = x.1 • layerUTX K + x.2.1 • layerUTY K + x.2.2 • layerUTZ K := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change x.1 = x.1*1+x.2.1*0+x.2.2*0
    simp
  · change x.2.1 = x.1*0+x.2.1*1+x.2.2*0
    simp
  · change x.2.2 = x.1*0+x.2.1*0+x.2.2*1
    simp

/-- Coordinates over F in the extension of scalars of the rational Lie algebra. -/
def layerUTTensor (K F : Type*) [Field K] [Field F] [Algebra K F] :
    LayerUTLie F →ₗ[F] F ⊗[K] LayerUTLie K where
  toFun x := x.1 ⊗ₜ[K] layerUTX K + x.2.1 ⊗ₜ[K] layerUTY K + x.2.2 ⊗ₜ[K] layerUTZ K
  map_add' x y := by
    have hx : (x+y).1 = x.1+y.1 := rfl
    have hy : (x+y).2.1 = x.2.1+y.2.1 := rfl
    have hz : (x+y).2.2 = x.2.2+y.2.2 := rfl
    simp only [hx,hy,hz,add_tmul]
    abel
  map_smul' t x := by
    have hx : (t • x).1 = t*x.1 := rfl
    have hy : (t • x).2.1 = t*x.2.1 := rfl
    have hz : (t • x).2.2 = t*x.2.2 := rfl
    simp only [hx,hy,hz,RingHom.id_apply,smul_add,smul_tmul',smul_eq_mul]

theorem layerUT_tensor_lie (x y : LayerUTLie F) :
    layerUTTensor K F ⁅x,y⁆ = ⁅layerUTTensor K F x, layerUTTensor K F y⁆ := by
  have e : ⁅layerUTX K,layerUTY K⁆ = layerUTZ K := by
    simp [layerUT_lie,layerUTX,layerUTY,layerUTZ]
  have f : ⁅layerUTX K,layerUTZ K⁆ = 0 := by
    simp [layerUT_lie,layerUTX,layerUTZ]
  have g : ⁅layerUTY K,layerUTZ K⁆ = 0 := by
    simp [layerUT_lie,layerUTY,layerUTZ]
  have e' : ⁅layerUTY K,layerUTX K⁆ = -layerUTZ K := by rw [← lie_skew, e]
  have f' : ⁅layerUTZ K,layerUTX K⁆ = 0 := by rw [← lie_skew, f, neg_zero]
  have g' : ⁅layerUTZ K,layerUTY K⁆ = 0 := by rw [← lie_skew, g, neg_zero]
  rw [layerUT_lie x y]
  simp [layerUTTensor, add_lie, lie_add, LieAlgebra.ExtendScalars.bracket_tmul,
    e,f,g,e',f',g',sub_tmul,tmul_neg,sub_eq_add_neg,mul_comm]
  rw [add_tmul,neg_tmul,add_comm]

def layerUTLineVector (ξ : LayerUTLie K) (t : F) : LayerUTLie F :=
  (t * algebraMap K F ξ.1, t * algebraMap K F ξ.2.1, t * algebraMap K F ξ.2.2)

theorem layerUT_tensor_line (ξ : LayerUTLie K) (t : F) :
    layerUTTensor K F (layerUTLineVector ξ t) = t ⊗ₜ[K] ξ := by
  conv_rhs => rw [layerUT_decompose ξ]
  simp [layerUTTensor, layerUTLineVector, tmul_add, tmul_smul, smul_tmul',
    Algebra.smul_def, mul_comm]

theorem layerUT_tensor_surjective : Function.Surjective (layerUTTensor K F) := by
  intro y
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0,map_zero _⟩
  | tmul t x => exact ⟨_,layerUT_tensor_line x t⟩
  | add x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,map_add _ _ _⟩

theorem layerUT_tensor_injective : Function.Injective (layerUTTensor K F) := by
  let p : LayerUTLie K →ₗ[K] K := LinearMap.fst K K (K × K)
  let q : LayerUTLie K →ₗ[K] K := (LinearMap.fst K K K).comp (LinearMap.snd K K (K × K))
  let r : LayerUTLie K →ₗ[K] K := (LinearMap.snd K K K).comp (LinearMap.snd K K (K × K))
  intro x y h
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simpa [layerUTTensor, layerBaseChange_tmul, show p (layerUTX K) = 1 from rfl,
      show p (layerUTY K) = 0 from rfl, show p (layerUTZ K) = 0 from rfl] using
      congrArg (layerBaseChange F p) h
  · simpa [layerUTTensor, layerBaseChange_tmul, show q (layerUTX K) = 0 from rfl,
      show q (layerUTY K) = 1 from rfl, show q (layerUTZ K) = 0 from rfl] using
      congrArg (layerBaseChange F q) h
  · simpa [layerUTTensor, layerBaseChange_tmul, show r (layerUTX K) = 0 from rfl,
      show r (layerUTY K) = 0 from rfl, show r (layerUTZ K) = 1 from rfl] using
      congrArg (layerBaseChange F r) h

def layerUTLocalLog (K : Type*) [Field K] [Algebra K F] (g : LayerUT F) :
    F ⊗[K] LayerUTLie K := layerUTTensor K F (layerUTLog g)

theorem layerUT_local_log_bijective :
    Function.Bijective (layerUTLocalLog K (F := F)) := by
  refine ⟨fun g h e => ?_, fun x => ?_⟩
  · have hgh := layerUT_tensor_injective (K := K) (F := F) e
    rw [← layerUT_exp_log g, ← layerUT_exp_log h, hgh]
  · obtain ⟨y,rfl⟩ := layerUT_tensor_surjective (K := K) (F := F) x
    exact ⟨layerUTExp y, by rw [layerUTLocalLog, layerUT_log_exp]⟩

theorem layerUT_local_bch [CharZero F] (n : ℕ) :
    LayerBCH (layerUTLocalLog K (F := F)) ((2 : F)⁻¹) n := by
  intro g h _
  simp only [layerUTLocalLog, layerUT_log_mul, map_add, map_smul, layerUT_tensor_lie, sub_self]
  exact LieSubmodule.zero_mem _

theorem layerUT_local_inv [CharZero F] (g : LayerUT F) :
    layerUTLocalLog K g⁻¹ = -layerUTLocalLog K g := by
  rw [layerUTLocalLog, layerUTLocalLog, layerUT_log_inv, map_neg]

def layerUTLine (ξ : LayerUTLie K) (t : F) := layerUTExp (layerUTLineVector ξ t)

theorem layerUT_local_line (ξ : LayerUTLie K) (t : F) :
    layerUTLocalLog K (layerUTLine ξ t) = t • ((1 : F) ⊗ₜ[K] ξ) := by
  rw [layerUTLocalLog, layerUTLine, layerUT_log_exp, layerUT_tensor_line, smul_tmul',
    smul_eq_mul, mul_one]

theorem layerUT_line_add [CharZero F] (ξ : LayerUTLie K) (s t : F) :
    layerUTLine ξ (s+t) = layerUTLine ξ s * layerUTLine ξ t := by
  rw [layerUT_mul]
  ext <;> simp [layerUTLine,layerUTExp,layerUTLineVector] <;> ring

def layerUTCoord (g : LayerUT F) : Fin 3 → F := ![g.x,g.y,g.z]

def layerUTPoly (ξ : LayerUTLie K) : Fin 3 → Polynomial K :=
  ![X*C ξ.1, X*C ξ.2.1, X*C ξ.2.2 + X*C ξ.1*(X*C ξ.2.1)*C ((2 : K)⁻¹)]

theorem layerUT_aeval (ξ : LayerUTLie K) (t : F) (i : Fin 3) :
    layerUTCoord (layerUTLine ξ t) i = aeval t (layerUTPoly ξ i) := by
  fin_cases i <;> simp [layerUTCoord, layerUTLine, layerUTExp, layerUTLineVector, layerUTPoly,
    div_eq_mul_inv, show algebraMap K F 2 = 2 by
      rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]] <;> ring

/-- A nonzero detecting homomorphism as in (5.2), with ξ = E₂₃. -/
theorem layerUT_detects :
    let f : LayerUT K → K := fun g => (⁅layerUTLog g,layerUTY K⁆ : LayerUTLie K).2.2
    (∀ g, f g = g.x) ∧ (∃ g, f g ≠ 0) ∧ ∀ g h, f (g*h) = f g + f h := by
  have e (g : LayerUT K) : (⁅layerUTLog g,layerUTY K⁆ : LayerUTLie K).2.2 = g.x := by
    simp [layerUT_lie, layerUTLog, layerUTY]
  refine ⟨e, ⟨⟨1,0,0⟩,?_⟩, ?_⟩
  · simp [e]
  · intro g h
    simp [e, layerUT_mul]

/-! ### Compatibility with every lower central level -/

/-- All lower central levels, including those strictly past the class. -/
theorem layerUT_log_series (g : LayerUT K) (n : ℕ) :
    layerUTLog g ∈ LieModule.lowerCentralSeries K (LayerUTLie K) (LayerUTLie K) n ↔
      g ∈ _root_.lowerCentralSeries (LayerUT K) n := by
  match n with
  | 0 => simp
  | 1 => exact layerUT_log_derived g
  | n + 2 =>
    have e : LieModule.lowerCentralSeries K (LayerUTLie K) (LayerUTLie K) (n+2) = ⊥ :=
      bot_unique ((LieModule.antitone_lowerCentralSeries K (LayerUTLie K) (LayerUTLie K)
        (show 2 ≤ n+2 by omega)).trans (le_of_eq layerUT_class_two))
    have f : _root_.lowerCentralSeries (LayerUT K) (n+2) = ⊥ :=
      bot_unique ((_root_.lowerCentralSeries_antitone (show 2 ≤ n+2 by omega)).trans
        (le_of_eq layerUT_group_class_two))
    rw [e,f,LieSubmodule.mem_bot,Subgroup.mem_bot]
    constructor
    · intro h
      rw [← layerUT_exp_log g,h]
      rw [show (0 : LayerUTLie K) = (0,0,0) from rfl]
      simp [layerUTExp,layerUT_one]
    · rintro rfl
      simp [layerUTLog,layerUT_one]

theorem layerUT_local_series (g : LayerUT F) (n : ℕ) :
    layerUTLocalLog K g ∈ LieModule.lowerCentralSeries F
      (F ⊗[K] LayerUTLie K) (F ⊗[K] LayerUTLie K) n ↔
        g ∈ _root_.lowerCentralSeries (LayerUT F) n := by
  let f : LayerUTLie F →ₗ⁅F⁆ (F ⊗[K] LayerUTLie K) :=
    { layerUTTensor K F with map_lie' := fun {_ _} => layerUT_tensor_lie _ _ }
  have hs : Function.Surjective f := layerUT_tensor_surjective
  have hi : Function.Injective f := layerUT_tensor_injective
  rw [← LieIdeal.lowerCentralSeries_map_eq n hs, ← layerUT_log_series]
  constructor
  · intro h
    obtain ⟨x,hx⟩ := LieIdeal.mem_map_of_surjective hs h
    exact hi (show f x = f (layerUTLog g) from hx) ▸ x.property
  · exact fun h => LieIdeal.mem_map (f := f) h

/-! ### Application over all finite completions -/

variable [NumberField K]

section
-- Use the same completion field instance as LayerPlaces while elaborating
-- the application. The normed field instance is restored at the section end.
attribute [-instance] NumberField.instNormedFieldValuedAdicCompletion

def layerUTSubgroup (v : HeightOneSpectrum (𝓞 K)) : Subgroup (LayerUT (v.adicCompletion K)) :=
  layerUTIntegral (v.adicCompletionIntegers K).toSubring

def layerUTAt (v : HeightOneSpectrum (𝓞 K)) :
    LayerUT (v.adicCompletion K) → v.adicCompletion K ⊗[K] LayerUTLie K :=
  layerUTLocalLog K

theorem layerUT_hb (n : ℕ) (v : HeightOneSpectrum (𝓞 K)) :
    ∃ a : v.adicCompletion K, a+a = 1 ∧ LayerBCH (layerUTAt v) a n := by
  letI : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  exact ⟨2⁻¹, by norm_num, layerUT_local_bch n⟩

theorem layerUT_hi (v : HeightOneSpectrum (𝓞 K)) (g : LayerUT (v.adicCompletion K)) :
    layerUTAt v (@Inv.inv _ (layerUTGroup (K := v.adicCompletion K)).toInv g) = -layerUTAt v g := by
  letI : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  exact layerUT_local_inv g

theorem layerUT_hh (ξ : LayerUTLie K) (v : HeightOneSpectrum (𝓞 K)) (t : v.adicCompletion K) :
    layerUTAt v (layerUTLine ξ t) = t • ((1 : v.adicCompletion K) ⊗ₜ[K] ξ) :=
  layerUT_local_line ξ t

theorem layerUT_hpoly (ξ : LayerUTLie K) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ (t : v.adicCompletion K) i,
      layerUTCoord (layerUTLine ξ t) i = aeval t (layerUTPoly ξ i) :=
  Eventually.of_forall fun _ t i => layerUT_aeval ξ t i

theorem layerUT_hU :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ g : LayerUT (v.adicCompletion K),
      (∀ i, layerUTCoord g i ∈ v.adicCompletionIntegers K) → g ∈ layerUTSubgroup v :=
  Eventually.of_forall fun _ _ h => ⟨h 0,h 1,h 2⟩

theorem layerUT_coefficients (ξ : LayerUTLie K) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ i n,
      algebraMap K (v.adicCompletion K) ((layerUTPoly ξ i).coeff n) ∈ v.adicCompletionIntegers K := by
  apply eventually_all.mpr
  intro i
  have h := (eventually_all_finset (layerUTPoly ξ i).support).mpr
    (fun n _ => cofinite_coefficient_integral ((layerUTPoly ξ i).coeff n))
  filter_upwards [h] with v hv n
  by_cases hn : n ∈ (layerUTPoly ξ i).support
  · exact hv n hn
  rw [Polynomial.not_mem_support_iff.mp hn, map_zero]
  exact zero_mem _

theorem layerUT_integral_line (ξ : LayerUTLie K) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ t ∈ v.adicCompletionIntegers K,
      layerUTLine ξ t ∈ layerUTSubgroup v :=
  cofinite_exp_line_mem (layerUTPoly ξ) (fun _ => layerUTCoord)
    (fun _ => layerUTLine ξ) (fun v => (layerUTSubgroup v : Set _))
    (layerUT_hpoly ξ) (layerUT_hU (K := K))

set_option maxHeartbeats 360000 in
theorem layerUT_cofinite {n : ℕ} {ξ : LayerUTLie K}
    (hξ : ξ ∈ LieModule.lowerCentralSeries K (LayerUTLie K) (LayerUTLie K) n)
    (θ : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K → ℂ)
    (D : ∀ v : HeightOneSpectrum (𝓞 K), Set (v.adicCompletion K))
    (htate : ∀ v : HeightOneSpectrum (𝓞 K), ∀ x : v.adicCompletion K,
      (∀ t ∈ v.adicCompletionIntegers K, θ v (t * x) = 1) →
      ∀ d ∈ D v, d * x ∈ v.adicCompletionIntegers K)
    (hdiff : ∀ v, ∀ d ∈ differentIdeal ℤ (𝓞 K),
      algebraMap (𝓞 K) (v.adicCompletion K) d ∈ D v) :
    ∀ᶠ v in cofinite, LocalLayer (K := K) (L := LayerUTLie K)
      (N := fun v => LayerUT (v.adicCompletion K)) θ n layerUTAt
      (fun w => (w.adicCompletionIntegers K).toSubring.toAddSubgroup)
      (fun w => (layerUTSubgroup w : Set _))
      (fun w => {z | layerUTAt w z ∈ LieModule.lowerCentralSeries (w.adicCompletion K)
        (w.adicCompletion K ⊗[K] LayerUTLie K) (w.adicCompletion K ⊗[K] LayerUTLie K) (n+1)}) ξ v :=
  cofinite_localLayer (K := K) (L := LayerUTLie K) (ι := Fin 3)
    (N := fun v => LayerUT (v.adicCompletion K)) (lv := layerUTAt)
    (U := fun w => (layerUTSubgroup w : Set _)) hξ θ D htate hdiff
    (layerUT_hb (K := K) n) (layerUT_hi (K := K))
    (fun _ => layerUTLine ξ) (layerUT_hh ξ) (layerUTPoly ξ)
    (fun _ => layerUTCoord) (layerUT_hpoly ξ) (layerUT_hU (K := K))

end

set_option maxHeartbeats 360000 in
/-- The trace character and the actual next lower central subgroup of UT₃. -/
theorem layerUT_standard {n : ℕ} {ξ : LayerUTLie K}
    (hξ : ξ ∈ LieModule.lowerCentralSeries K (LayerUTLie K) (LayerUTLie K) n) :
    ∀ᶠ v in cofinite, LocalLayer (K := K) (L := LayerUTLie K)
      (N := fun v => LayerUT (v.adicCompletion K)) (fun v => layerTraceCharacter v) n layerUTAt
      (fun w => (w.adicCompletionIntegers K).toSubring.toAddSubgroup)
      (fun w => (layerUTSubgroup w : Set _))
      (fun w => (_root_.lowerCentralSeries (LayerUT (w.adicCompletion K)) (n+1) : Set _)) ξ v := by
  have e : (fun w : HeightOneSpectrum (𝓞 K) =>
      (_root_.lowerCentralSeries (LayerUT (w.adicCompletion K)) (n+1) : Set _)) =
      (fun w => {z | layerUTAt w z ∈ LieModule.lowerCentralSeries (w.adicCompletion K)
        (w.adicCompletion K ⊗[K] LayerUTLie K) (w.adicCompletion K ⊗[K] LayerUTLie K) (n+1)}) := by
    funext w
    ext g
    exact (layerUT_local_series (K := K) g (n+1)).symm
  rw [e]
  exact layerUT_cofinite hξ (fun v => layerTraceCharacter v) layerDifferent layer_htate layer_hdiff

end
end Manin
