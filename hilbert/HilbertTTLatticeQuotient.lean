import HilbertTTLatticeDomain

/-! §27, v1 lines 6403–6433. Coordinates in the ideal basis reduce ℝ^V
modulo the embedded ideal onto the unit torus. The reduction is an open
quotient map vanishing at the origin, and two points with the same image
differ by a lattice point. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Oscillation Real
open scoped Classical nonZeroDivisors
set_option maxHeartbeats 1600000

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

def ttIndexEquiv (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Module.Free.ChooseBasisIndex ℤ I ≃ InfinitePlace F :=
  Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_basis (ttLatticeBasis I),Module.finrank_fintype_fun_eq_card])

def ttTorusBasis (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Basis (InfinitePlace F) ℝ (InfinitePlace F → ℝ) :=
  (ttLatticeBasis I).reindex (ttIndexEquiv I)

def ttTorusMap (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (x : InfinitePlace F → ℝ) :
    UnitAddTorus (InfinitePlace F) :=
  fun v => (((ttTorusBasis I).repr x v : ℝ) : UnitAddCircle)

theorem tt_torus_domain (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ZSpan.fundamentalDomain (ttTorusBasis I) = ZSpan.fundamentalDomain (ttLatticeBasis I) :=
  ZSpan.fundamentalDomain_reindex (ttLatticeBasis I) (ttIndexEquiv I)

theorem tt_torus_zero (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : ttTorusMap I 0 = 0 := by
  funext v
  simp [ttTorusMap]

theorem tt_torus_quotient (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Topology.IsQuotientMap (ttTorusMap I) := by
  have ho : IsOpenMap (Pi.map (fun (_ : InfinitePlace F) (t : ℝ) => (t : UnitAddCircle))) :=
    IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
      (Filter.Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)
  have hc : Continuous (Pi.map (fun (_ : InfinitePlace F) (t : ℝ) => (t : UnitAddCircle))) :=
    Continuous.piMap (fun _ => QuotientAddGroup.continuous_mk)
  have hs : Function.Surjective
      (Pi.map (fun (_ : InfinitePlace F) (t : ℝ) => (t : UnitAddCircle))) :=
    Function.Surjective.piMap (fun _ => QuotientAddGroup.mk_surjective)
  have he : ttTorusMap I = Pi.map (fun (_ : InfinitePlace F) (t : ℝ) => (t : UnitAddCircle)) ∘
      (ttTorusBasis I).equivFunL := rfl
  rw [he]
  exact (ho.comp (ttTorusBasis I).equivFunL.toHomeomorph.isOpenMap).isQuotientMap
    (hc.comp (ttTorusBasis I).equivFunL.continuous)
    (hs.comp (ttTorusBasis I).equivFunL.surjective)

theorem tt_torus_kernel (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (x y : InfinitePlace F → ℝ)
    (h : ttTorusMap I x = ttTorusMap I y) : x-y ∈ (ttArchMap I.val).range := by
  rw [← tt_lattice_span I,Submodule.mem_toAddSubgroup,
    ← Basis.range_reindex (ttLatticeBasis I) (ttIndexEquiv I)]
  change x-y ∈ Submodule.span ℤ (Set.range (ttTorusBasis I))
  rw [Basis.mem_span_iff_repr_mem]
  intro v
  have hv : (((ttTorusBasis I).repr x v : ℝ) : UnitAddCircle) =
      (((ttTorusBasis I).repr y v : ℝ) : UnitAddCircle) := congrFun h v
  have h0 : ((((ttTorusBasis I).repr x v - (ttTorusBasis I).repr y v : ℝ)) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub,hv,sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp h0
  refine ⟨n,?_⟩
  rw [map_sub,Finsupp.sub_apply,← hn]
  simp

theorem tt_torus_lattice (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (x : InfinitePlace F → ℝ)
    (z : (ttArchMap I.val).range) : ttTorusMap I (z.val+x) = ttTorusMap I x := by
  have hall : ∀ w ∈ (ttArchMap I.val).range,
      w ∈ Submodule.span ℤ (Set.range (ttTorusBasis I)) := by
    intro w h
    rw [← tt_lattice_span I,Submodule.mem_toAddSubgroup,
      ← Basis.range_reindex (ttLatticeBasis I) (ttIndexEquiv I)] at h
    exact h
  have hz := hall z.val z.property
  funext v
  obtain ⟨n,hn⟩ := (Basis.mem_span_iff_repr_mem ℤ (ttTorusBasis I) z.val).mp hz v
  change ((((ttTorusBasis I).repr (z.val+x) v : ℝ)) : UnitAddCircle) =
    (((ttTorusBasis I).repr x v : ℝ) : UnitAddCircle)
  rw [map_add,Finsupp.add_apply,AddCircle.coe_add,← hn]
  have h1 : ((algebraMap ℤ ℝ n : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).mpr ⟨n,by simp⟩
  rw [h1,zero_add]

end QuadraticTwists.Hilbert.Hecke
