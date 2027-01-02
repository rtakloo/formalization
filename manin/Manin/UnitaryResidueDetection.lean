import Manin.UnitarySelectedArithmetic
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions

/-! §18, The central isogeny (v1 lines 5149–5160). A residue character
on the absolute Galois group of a boundary constant field has finite
image. Frobenius coverage detects its values on that image. Compatibility
with localization at the underlying places then puts the localization
kernel in the compactification image by purity.

The boundary fields, character identifications, decomposition groups,
Chebotarev coverage, local comparison maps and purity remain inputs. -/

namespace Manin

universe u

/-- A continuous character of a compact group into a discrete abelian group
is trivial if its restrictions to the subgroups giving Frobenius coverage
are trivial. Apply coverage to the finite image of the character itself. -/
theorem unitary_residue_character_trivial {Γ W : Type*} {A : Type u}
    [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
    [CommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    (χ : Γ →* A) (hχ : Continuous χ) (D : W → Subgroup Γ)
    (hcover : ∀ {K : Type u} [Group K] [Finite K] [TopologicalSpace K]
      [DiscreteTopology K] (π : Γ →* K), Continuous π → Function.Surjective π →
        ∀ y : K, ∃ w, ∃ f ∈ (D w).map π, IsConj f y)
    (hlocal : ∀ w, χ.comp (D w).subtype = 1) : χ = 1 := by
  letI : Finite χ.range := (isCompact_range hχ).finite_of_discrete
  have hπ : Continuous χ.rangeRestrict := hχ.subtype_mk fun x ↦ ⟨x, rfl⟩
  ext x
  obtain ⟨w, f, ⟨y, hy, rfl⟩, hf⟩ :=
    hcover χ.rangeRestrict hπ χ.rangeRestrict_surjective (χ.rangeRestrict x)
  have he : χ y = χ x := congrArg Subtype.val (isConj_iff_eq.mp hf)
  exact he.symm.trans (DFunLike.congr_fun (hlocal w) ⟨y, hy⟩)

variable {B V ι : Type*} {L : V → Type*} {R Γ W : ι → Type*} {A : ι → Type u}
  [AddCommGroup B] [∀ v, AddCommGroup (L v)] [∀ i, AddCommGroup (R i)]
  [∀ i, Group (Γ i)] [∀ i, TopologicalSpace (Γ i)] [∀ i, CompactSpace (Γ i)]
  [∀ i, CommGroup (A i)] [∀ i, TopologicalSpace (A i)] [∀ i, DiscreteTopology (A i)]
  (loc : B →+ ∀ v, L v) (res : B →+ ∀ i, R i)
  (ρ : ∀ i, R i →+ Additive (Γ i →* A i)) (hρ : ∀ i, Function.Injective (ρ i))
  (hcont : ∀ i r, Continuous (ρ i r).toMul)
  (D : ∀ i, W i → Subgroup (Γ i)) (base : ∀ i, W i → V)
  (ψ : ∀ i w, L (base i w) →+ Additive (D i w →* A i))
  (hcompat : ∀ i w b, (ρ i (res b i)).toMul.comp (D i w).subtype =
    (ψ i w (loc b (base i w))).toMul)
  (hcover : ∀ i, ∀ {K : Type u} [Group K] [Finite K] [TopologicalSpace K]
    [DiscreteTopology K] (π : Γ i →* K), Continuous π → Function.Surjective π →
      ∀ y : K, ∃ w, ∃ f ∈ (D i w).map π, IsConj f y)

include hρ hcont hcompat hcover

/-- Each restricted residue character is obtained from the localization
at the place below by a homomorphism. Local triviality therefore kills
the character on every subgroup used in Frobenius coverage. -/
theorem unitary_residue_localization_ker_le : loc.ker ≤ res.ker := by
  intro b hb
  have hloc := AddMonoidHom.mem_ker.mp hb
  apply AddMonoidHom.mem_ker.mpr
  funext i
  apply hρ i
  rw [Pi.zero_apply, map_zero]
  change (ρ i (res b i)).toMul = 1
  refine unitary_residue_character_trivial _ (hcont i (res b i)) (D i) (hcover i) ?_
  intro w
  rw [hcompat, hloc, Pi.zero_apply, map_zero]
  rfl

/-- With the purity kernel identified, every locally trivial class comes
from the compactification. -/
theorem unitary_sha_le_compactification {X : Type*} [AddCommGroup X] (ext : X →+ B)
    (hpurity : ext.range = res.ker) : loc.ker ≤ ext.range :=
  unitary_selected_local_le ext res
    (unitary_residue_localization_ker_le loc res ρ hρ hcont D base ψ hcompat hcover) hpurity

end Manin
