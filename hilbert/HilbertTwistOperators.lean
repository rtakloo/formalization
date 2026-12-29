import HilbertShellAlgebra
import HilbertRealizedMask

/-! §23. Pull a shell operator back through the twisting isometry,
apply the same symmetric compact mask on both sides and multiply
on the common line. The resulting identities hold for each vector. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset
open scoped Classical
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  {h : X} {k : Y} {x y : ℝ} {p : JointLabel} (V : X ≃ₗᵢ[ℂ] Y) (M : Module.End ℂ X)
local notation "ip" => inner (𝕜:=ℂ)

def pullOperator (A : Module.End ℂ Y) : Module.End ℂ X :=
  V.symm.toLinearEquiv.toLinearMap.comp (A.comp V.toLinearEquiv.toLinearMap)

def twistOperator (A : Module.End ℂ Y) : Module.End ℂ X := M * pullOperator V A * M

theorem twist_line (hs : M.IsSymmetric) (hm : M (V.symm k) = h)
    {A : Module.End ℂ Y} {a : ℂ} (ha : ∀ v, A v = a • (ip k v • k)) (v : X) :
    twistOperator V M A v = a • (ip h v • h) := by
  change M (V.symm (A (V (M v)))) = _
  have he := V.symm.inner_map_map k (V (M v))
  rw [LinearIsometryEquiv.symm_apply_apply] at he
  rw [ha,map_smul,map_smul,← he,map_smul,twist_projection M hs _ _ hm]

variable (S : ShellOperators h p.1.1 (x:ℂ) (labelSign p.1.2:ℂ))
  (T : ShellOperators k p.2.1 (y:ℂ) (labelSign p.2.2:ℂ))

def jointOperator (m : ℕ) (U : Finset JointLabel) : Module.End ℂ X :=
  ∑ u ∈ U, shellOp S m u.1 * twistOperator V M (shellOp T m u.2)

theorem joint_transform (hs : M.IsSymmetric) (hm : M (V.symm k) = h)
    (m : ℕ) (hm0 : 0 < m) (U : Finset JointLabel) (v : X) :
    jointOperator (p:=p) V M S T m U v =
      (↑(∑ u ∈ U, jointWeight m x y p u):ℂ) • (ip h v • h) := by
  rw [jointOperator,LinearMap.sum_apply,Complex.ofReal_sum,sum_smul]
  refine sum_congr rfl fun u _ => ?_
  rw [jointWeight,Complex.ofReal_mul]
  exact shell_product S.unit (shell_transform (p:=p.1) S m hm0 u.1)
    (twist_line V M hs hm (shell_transform (p:=p.2) T m hm0 u.2)) v

end QuadraticTwists.Hilbert.Hecke
