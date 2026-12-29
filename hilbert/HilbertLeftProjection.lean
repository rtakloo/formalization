import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Bases

/-! §24. Inversion presents the quotient by left translation as the
usual coset space. No normality of the subgroup is required. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Topology Set Filter
variable {G : Type} [Group G] (Γ : Subgroup G)

def leftProjection (x : G) : G ⧸ Γ := QuotientGroup.mk x⁻¹

theorem leftProjection_fiber (x y : G) :
    leftProjection Γ x = leftProjection Γ y ↔ ∃ γ : Γ, x = γ • y := by
  rw [leftProjection,leftProjection,QuotientGroup.eq,inv_inv]
  constructor
  · intro h
    exact ⟨⟨x * y⁻¹,h⟩,(inv_mul_cancel_right x y).symm⟩
  rintro ⟨γ,rfl⟩
  change (γ.val * y) * y⁻¹ ∈ Γ
  rw [mul_inv_cancel_right]
  exact γ.property

theorem leftProjection_smul (γ : Γ) (x : G) :
    leftProjection Γ (γ • x) = leftProjection Γ x :=
  (leftProjection_fiber Γ _ _).mpr ⟨γ,rfl⟩

theorem leftProjection_surj : Function.Surjective (leftProjection Γ) := by
  intro y
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨x⁻¹,by rw [leftProjection,inv_inv]⟩

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem leftProjection_cont : Continuous (leftProjection Γ) :=
  QuotientGroup.continuous_mk.comp continuous_inv

theorem leftProjection_open : IsOpenMap (leftProjection Γ) :=
  QuotientGroup.isOpenMap_coe.comp (isOpenMap_inv G)

variable [DiscreteTopology Γ]

theorem leftProjection_chart (x : G) :
    ∃ U : Set G, x ∈ U ∧ IsOpen U ∧ InjOn (leftProjection Γ) U := by
  have ho : IsOpen ({1} : Set Γ) := isOpen_discrete _
  obtain ⟨V,hV,hΓ⟩ := isOpen_induced_iff (f := fun a : Γ => (a : G)) |>.mp ho
  have hv : (1 : G) ∈ V := by
    change (1 : Γ) ∈ (fun a : Γ => (a : G)) ⁻¹' V
    rw [hΓ]
    exact mem_singleton _
  have hn : {z : G × G | z.1 * z.2⁻¹ ∈ V} ∈ 𝓝 (x,x) :=
    (hV.preimage (continuous_fst.mul continuous_snd.inv)).mem_nhds (by simpa)
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp hn
  refine ⟨interior (A ∩ B),mem_interior_iff_mem_nhds.mpr (inter_mem hA hB),isOpen_interior,?_⟩
  intro a ha b hb he
  obtain ⟨γ,rfl⟩ := (leftProjection_fiber Γ _ _).mp he
  have hg : (γ.val * b) * b⁻¹ ∈ V := hAB (show (γ • b,b) ∈ A ×ˢ B from
    ⟨(interior_subset ha).1,(interior_subset hb).2⟩)
  rw [mul_inv_cancel_right] at hg
  have hc : γ ∈ (fun a : Γ => (a : G)) ⁻¹' V := hg
  rw [hΓ,mem_singleton_iff] at hc
  rw [hc,one_smul]

theorem leftProjection_hausdorff [T2Space G] : T2Space (G ⧸ Γ) := by
  have h : IsOpenQuotientMap (QuotientGroup.mk : G → G ⧸ Γ) :=
    QuotientGroup.isOpenQuotientMap_mk
  apply t2_iff_isClosed_diagonal.mpr
  apply (h.prodMap h).isQuotientMap.isClosed_preimage.mp
  have he : Prod.map (QuotientGroup.mk : G → G ⧸ Γ) (QuotientGroup.mk : G → G ⧸ Γ)
      ⁻¹' diagonal (G ⧸ Γ) = (fun p : G × G => p.1⁻¹ * p.2) ⁻¹' (Γ : Set G) := by
    ext p
    exact QuotientGroup.eq
  rw [he]
  exact (Subgroup.isClosed_of_discrete (H:=Γ)).preimage (continuous_fst.inv.mul continuous_snd)

end QuadraticTwists.Hilbert.Hecke
