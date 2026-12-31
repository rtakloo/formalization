import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Basic

/-! §§7–8. A continuous section of the logarithm separates its kernel
from the logarithmic coordinates. Characters of the kernel extend
uniquely by requiring them to be trivial on the section. -/

namespace Manin

variable {A L : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [AddCommGroup L] [TopologicalSpace L]
    (ℓ : A →ₜ* Multiplicative L) (σ : Multiplicative L →ₜ* A)
    (hσ : ∀ u, ℓ (σ u) = u)

/-- The kernel coordinate of a point is obtained by dividing by the
section at its logarithm. -/
noncomputable def torusSplit : A ≃ₜ* ℓ.toMonoidHom.ker × Multiplicative L where
  toFun a := (⟨a / σ (ℓ a), by
    change ℓ (a / σ (ℓ a)) = 1
    rw [map_div, hσ, div_self']⟩, ℓ a)
  invFun p := p.1.val * σ p.2
  left_inv a := div_mul_cancel _ _
  right_inv p := by
    have hk : ℓ p.1.val = 1 := p.1.property
    have he : ℓ (p.1.val * σ p.2) = p.2 := by rw [map_mul, hk, hσ, one_mul]
    refine Prod.ext ?_ he
    apply Subtype.ext
    change p.1.val * σ p.2 / σ (ℓ (p.1.val * σ p.2)) = p.1.val
    rw [he, mul_div_cancel_right]
  map_mul' a b := by
    refine Prod.ext ?_ (map_mul ℓ a b)
    apply Subtype.ext
    change a * b / σ (ℓ (a * b)) = a / σ (ℓ a) * (b / σ (ℓ b))
    rw [map_mul, map_mul, mul_div_mul_comm]
  continuous_toFun := by
    refine Continuous.prodMk ?_ (map_continuous ℓ)
    apply Continuous.subtype_mk
    exact continuous_id.div' ((map_continuous σ).comp (map_continuous ℓ))
  continuous_invFun :=
    (continuous_subtype_val.comp continuous_fst).mul ((map_continuous σ).comp continuous_snd)

@[simp]
theorem torusSplit_fst (a : A) : (torusSplit ℓ σ hσ a).1.val = a / σ (ℓ a) := rfl

@[simp]
theorem torusSplit_snd (a : A) : (torusSplit ℓ σ hσ a).2 = ℓ a := rfl

@[simp]
theorem torusSplit_symm (p : ℓ.toMonoidHom.ker × Multiplicative L) :
    (torusSplit ℓ σ hσ).symm p = p.1.val * σ p.2 := rfl

@[simp]
theorem torusSplit_kernel (c : ℓ.toMonoidHom.ker) :
    torusSplit ℓ σ hσ c.val = (c, 1) := by
  have hc : ℓ c.val = 1 := c.property
  refine Prod.ext (Subtype.ext ?_) hc
  change c.val / σ (ℓ c.val) = c.val
  rw [hc, map_one, div_one]

@[simp]
theorem torusSplit_section (u : Multiplicative L) :
    torusSplit ℓ σ hσ (σ u) = (1, u) := by
  refine Prod.ext (Subtype.ext ?_) (hσ u)
  change σ u / σ (ℓ (σ u)) = 1
  rw [hσ, div_self']

variable {B : Type*} [Monoid B] [TopologicalSpace B] (χ : ℓ.toMonoidHom.ker →ₜ* B)

/-- The extension is a continuous homomorphism with values in the
original target, in particular for circle-valued characters. -/
noncomputable def torusExtend : A →ₜ* B where
  toFun a := χ (torusSplit ℓ σ hσ a).1
  map_one' := by
    rw [map_one]
    exact map_one χ
  map_mul' a b := by
    rw [map_mul]
    exact map_mul χ _ _
  continuous_toFun := (map_continuous χ).comp (map_continuous (torusSplit ℓ σ hσ)).fst

theorem torusExtend_continuous : Continuous (torusExtend ℓ σ hσ χ) :=
  map_continuous _

theorem torusExtend_apply (a : A) :
    torusExtend ℓ σ hσ χ a = χ (torusSplit ℓ σ hσ a).1 := rfl

@[simp]
theorem torusExtend_kernel (c : ℓ.toMonoidHom.ker) :
    torusExtend ℓ σ hσ χ c.val = χ c := by
  rw [torusExtend_apply, torusSplit_kernel]

@[simp]
theorem torusExtend_section (u : Multiplicative L) :
    torusExtend ℓ σ hσ χ (σ u) = 1 := by
  rw [torusExtend_apply, torusSplit_section]
  exact map_one χ

theorem torusExtend_unique (ψ : A →ₜ* B)
    (hk : ∀ c : ℓ.toMonoidHom.ker, ψ c.val = χ c) (hs : ∀ u, ψ (σ u) = 1) :
    ψ = torusExtend ℓ σ hσ χ := by
  apply ContinuousMonoidHom.ext
  intro a
  let c := (torusSplit ℓ σ hσ a).1
  have he : c.val * σ (ℓ a) = a := div_mul_cancel _ _
  calc
    ψ a = ψ (c.val * σ (ℓ a)) := congrArg ψ he.symm
    _ = χ c := by rw [map_mul, hk, hs, mul_one]
    _ = torusExtend ℓ σ hσ χ a := rfl

theorem torusExtend_ne_one (hχ : χ ≠ 1) : torusExtend ℓ σ hσ χ ≠ 1 := by
  intro h
  apply hχ
  apply ContinuousMonoidHom.ext
  intro c
  exact (torusExtend_kernel ℓ σ hσ χ c).symm.trans
    (congrArg (fun f : A →ₜ* B => f c.val) h)

/-- In particular a boundary norm map sends the positive diagonal to
the trivial locus whenever its image lies in the given section. -/
theorem torusExtend_on_diagonal {T P : Type*} (q : T → A) (arch : P → T)
    (hd : ∀ t, q (arch t) ∈ Set.range σ) (t : P) :
    torusExtend ℓ σ hσ χ (q (arch t)) = 1 := by
  obtain ⟨u, hu⟩ := hd t
  rw [← hu, torusExtend_section]

end Manin
