import Manin.UnitaryBoundaryConnecting
import Manin.UnitaryContinuousH1Quot
import Manin.UnitaryH2Inflation

/-! §8, Lemma 8.2 (v1 lines 2568–2580). The kernel of the map on continuous
degree-two cohomology comes from the finite quotient through which the action
factors. This uses descent in degree one and reflection of coboundaries in
degree two. The geometric boundary sequence and the Galois and Brauer group
identifications are separate. -/

namespace Manin

open CategoryTheory groupCohomology

variable {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace Γ] (s : Γ →* G)

section ContinuousTwo

variable (A : Rep ℤ G) [TopologicalSpace A] [DiscreteTopology A]

/-- Continuous two-cocycles for the action through the quotient. -/
noncomputable def unitaryContinuousTwoCocycles : Submodule ℤ (Γ × Γ → A) where
  carrier := {z | Continuous z ∧ ∀ x y t, A.ρ (s x) (z (y, t)) - z (x * y, t) +
    z (x, y * t) - z (x, y) = 0}
  zero_mem' := ⟨continuous_const, fun x y t ↦ by simp⟩
  add_mem' := by
    rintro z w ⟨hz, hzc⟩ ⟨hw, hwc⟩
    refine ⟨(continuous_of_discreteTopology (f := fun p : A × A ↦ p.1 + p.2)).comp
      (hz.prodMk hw), fun x y t ↦ ?_⟩
    simp only [Pi.add_apply, map_add]
    calc
      _ = (A.ρ (s x) (z (y, t)) - z (x * y, t) + z (x, y * t) - z (x, y)) +
          (A.ρ (s x) (w (y, t)) - w (x * y, t) + w (x, y * t) - w (x, y)) := by abel
      _ = 0 := by rw [hzc, hwc, add_zero]
  smul_mem' := by
    rintro n z ⟨hz, hzc⟩
    refine ⟨(continuous_of_discreteTopology (f := fun a : A ↦ n • a)).comp hz, fun x y t ↦ ?_⟩
    simp only [Pi.smul_apply, map_zsmul, ← smul_sub, ← smul_add, hzc, smul_zero]

/-- Two-coboundaries with a continuous primitive. -/
noncomputable def unitaryContinuousTwoCoboundaries :
    Submodule ℤ (unitaryContinuousTwoCocycles s A) where
  carrier := {z | ∃ f : Γ → A, Continuous f ∧ ∀ x y,
    A.ρ (s x) (f y) - f (x * y) + f x = z.val (x, y)}
  zero_mem' := ⟨0, continuous_const, fun x y ↦ by simp⟩
  add_mem' := by
    rintro z w ⟨f, hf, hzf⟩ ⟨g, hg, hwg⟩
    refine ⟨f + g, (continuous_of_discreteTopology (f := fun p : A × A ↦ p.1 + p.2)).comp
      (hf.prodMk hg), fun x y ↦ ?_⟩
    change A.ρ (s x) (f y + g y) - (f (x * y) + g (x * y)) + (f x + g x) =
      z.val (x, y) + w.val (x, y)
    rw [map_add, ← hzf, ← hwg]
    abel
  smul_mem' := by
    rintro n z ⟨f, hf, hzf⟩
    refine ⟨n • f, (continuous_of_discreteTopology (f := fun a : A ↦ n • a)).comp hf,
      fun x y ↦ ?_⟩
    change A.ρ (s x) (n • f y) - n • f (x * y) + n • f x = n • z.val (x, y)
    rw [map_zsmul, ← hzf, smul_add, smul_sub]

/-- Continuous cohomology in degree two for the action through the quotient. -/
abbrev unitaryContinuousH2 :=
  unitaryContinuousTwoCocycles s A ⧸ unitaryContinuousTwoCoboundaries s A

variable [TopologicalSpace G] [DiscreteTopology G]

private noncomputable def continuous_two_pullback (hs : Continuous s) :
    twoCocycles A →+ unitaryContinuousTwoCocycles s A where
  toFun z := ⟨fun p ↦ z (s p.1, s p.2), by
    refine ⟨continuous_of_discreteTopology.comp (hs.prodMap hs), fun x y t ↦ ?_⟩
    dsimp only
    rw [map_mul, map_mul]
    exact (mem_twoCocycles_def _).mp z.property (s x) (s y) (s t)⟩
  map_add' _ _ := rfl
  map_zero' := rfl

variable [CompactSpace Γ] [IsAddTorsionFree A]

/-- Inflation is injective and is given by precomposition on representatives. -/
theorem unitary_continuous_h2_inflation (hs : Continuous s) (hss : Function.Surjective s) :
    ∃ ι : H2 A →+ unitaryContinuousH2 s A, Function.Injective ι ∧
      ∀ z : twoCocycles A, ι (H2π A z) = (unitaryContinuousTwoCoboundaries s A).mkQ
        ⟨fun p ↦ z (s p.1, s p.2), (continuous_two_pullback s A hs z).property⟩ := by
  let p : twoCocycles A →+ H2 A := AddMonoidHom.mk' (H2π A) (map_add (H2π A).hom)
  let ev : twoCocycles A →+ unitaryContinuousH2 s A :=
    (unitaryContinuousTwoCoboundaries s A).mkQ.toAddMonoidHom.comp (continuous_two_pullback s A hs)
  have hp : Function.Surjective p := (ModuleCat.epi_iff_surjective (H2π A)).mp inferInstance
  have hker (z : twoCocycles A) : p z = 0 ↔ ev z = 0 := by
    change H2π A z = 0 ↔ (unitaryContinuousTwoCoboundaries s A).mkQ
      (continuous_two_pullback s A hs z) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact unitary_h2_inflation_eq_zero_iff s A hss hs z
  have hle : p.ker ≤ ev.ker := fun z ↦ (hker z).mp
  let ι := p.liftOfSurjective hp ⟨ev, hle⟩
  have hι (z : twoCocycles A) : ι (p z) = ev z :=
    p.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hp) ⟨ev, hle⟩ z
  refine ⟨ι, (injective_iff_map_eq_zero ι).mpr ?_, hι⟩
  intro x hx
  obtain ⟨z, rfl⟩ := hp x
  exact (hker z).mpr ((hι z).symm.trans hx)

end ContinuousTwo

variable {M D P : Rep ℤ G} [TopologicalSpace M] [DiscreteTopology M]
    [TopologicalSpace D] [DiscreteTopology D] [TopologicalSpace P] [DiscreteTopology P]

private noncomputable def continuous_two_map (i : M ⟶ D) :
    unitaryContinuousTwoCocycles s M →ₗ[ℤ] unitaryContinuousTwoCocycles s D where
  toFun z := ⟨fun t ↦ i.hom (z.val t), by
    refine ⟨continuous_of_discreteTopology.comp z.property.1, fun x y t ↦ ?_⟩
    rw [← Rep.hom_comm_apply, ← map_sub, ← map_add, ← map_sub, z.property.2, map_zero]⟩
  map_add' z w := Subtype.ext (funext fun t ↦ map_add i.hom.hom (z.val t) (w.val t))
  map_smul' n z := Subtype.ext (funext fun t ↦ map_zsmul i.hom.hom n (z.val t))

/-- The map on continuous degree-two cohomology induced by a coefficient morphism. -/
noncomputable def unitaryContinuousH2Map (i : M ⟶ D) :
    unitaryContinuousH2 s M →ₗ[ℤ] unitaryContinuousH2 s D :=
  (unitaryContinuousTwoCoboundaries s M).mapQ (unitaryContinuousTwoCoboundaries s D)
    (continuous_two_map s i) (by
      rintro z ⟨f, hf, hzf⟩
      refine ⟨fun t ↦ i.hom (f t), continuous_of_discreteTopology.comp hf, fun x y ↦ ?_⟩
      rw [← Rep.hom_comm_apply, ← map_sub, ← map_add, hzf]
      rfl)

variable [CompactSpace Γ] [TopologicalSpace G] [DiscreteTopology G]
    [IsAddTorsionFree M] [IsAddTorsionFree P]

/-- The continuous connecting map has the usual formula for any continuous
lift and its range is the kernel of the map induced by the injection. -/
theorem unitary_continuous_boundary_connecting (hs : Continuous s)
    (hss : Function.Surjective s) (i : M ⟶ D) (q : D ⟶ P)
    (hi : Function.Injective i.hom) (hq : Function.Surjective q.hom)
    (hex : Function.Exact i.hom q.hom) (hD : Subsingleton (H1 D)) :
    ∃ δ : (unitaryContinuousOneCocycles s P ⧸ unitaryContinuousOneCoboundaries s P) →+
        unitaryContinuousH2 s M,
      Function.Injective δ ∧ Function.Exact δ (unitaryContinuousH2Map s i) ∧
      ∀ (c : unitaryContinuousOneCocycles s P) (f : Γ → D)
        (z : unitaryContinuousTwoCocycles s M), Continuous f →
        (∀ x, q.hom (f x) = c.val x) →
        (∀ x y, i.hom (z.val (x, y)) = D.ρ (s x) (f y) - f (x * y) + f x) →
        δ ((unitaryContinuousOneCoboundaries s P).mkQ c) =
          (unitaryContinuousTwoCoboundaries s M).mkQ z := by
  obtain ⟨ι, hι, hιπ⟩ := unitary_continuous_h2_inflation s M hs hss
  obtain ⟨d, hd, hu, _⟩ := unitary_boundary_connecting i q hi hq hex
  let e := unitaryContinuousH1Equiv s P hs hss
  let δ := ι.comp (d.comp e.toAddEquiv.toAddMonoidHom)
  have hdinj : Function.Injective d := by
    apply (injective_iff_map_eq_zero d).mpr
    intro x hx
    obtain ⟨y, rfl⟩ := (hu x).mp hx
    rw [hD.elim y 0]
    exact map_zero (H1Map (MonoidHom.id G) q).hom
  have formula (c : unitaryContinuousOneCocycles s P) (f : Γ → D)
      (z : unitaryContinuousTwoCocycles s M) (hf : Continuous f)
      (hc : ∀ x, q.hom (f x) = c.val x)
      (hz : ∀ x y, i.hom (z.val (x, y)) = D.ρ (s x) (f y) - f (x * y) + f x) :
      δ ((unitaryContinuousOneCoboundaries s P).mkQ c) =
        (unitaryContinuousTwoCoboundaries s M).mkQ z := by
    obtain ⟨u, rfl⟩ := (unitaryContinuousOnePullback_bijective s P hs hss).2 c
    choose b hb using fun g ↦ hq (u g)
    obtain ⟨w, hw⟩ := unitary_boundary_lift_cocycle i q hi hex u b hb
    change ι (d (unitaryContinuousH1Equiv s P hs hss _)) = _
    rw [unitaryContinuousH1Equiv_pullback, hd u b w hb hw, hιπ]
    let w' := continuous_two_pullback s M hs w
    change (unitaryContinuousTwoCoboundaries s M).mkQ w' = _
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have lift (x : Γ) : b (s x) - f x ∈ Set.range i.hom := by
      apply (hex _).mp
      rw [map_sub, hb, hc]
      exact sub_self _
    let r := Function.invFun i.hom
    have hr (x : Γ) : i.hom (r (b (s x) - f x)) = b (s x) - f x :=
      Function.invFun_eq (lift x)
    have hcont : Continuous (fun x ↦ b (s x) - f x) :=
      (continuous_of_discreteTopology (f := fun p : D × D ↦ p.1 - p.2)).comp
        ((continuous_of_discreteTopology.comp hs).prodMk hf)
    refine ⟨fun x ↦ r (b (s x) - f x), (continuous_of_discreteTopology (f := r)).comp hcont,
      fun x y ↦ ?_⟩
    apply hi
    change i.hom _ = i.hom (w (s x, s y) - z.val (x, y))
    rw [map_add, map_sub, Rep.hom_comm_apply, hr, hr, hr, map_sub, map_sub, hw, hz,
      dOne_apply, map_mul]
    abel
  refine ⟨δ, hι.comp (hdinj.comp e.injective), ?_, formula⟩
  intro y
  obtain ⟨z, rfl⟩ := (unitaryContinuousTwoCoboundaries s M).mkQ_surjective y
  change (unitaryContinuousTwoCoboundaries s D).mkQ (continuous_two_map s i z) = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨f, hf, hz⟩
    have hc (x y : Γ) : q.hom (f (x * y)) = P.ρ (s x) (q.hom (f y)) + q.hom (f x) := by
      have h := (hex _).mpr ⟨z.val (x, y), rfl⟩
      change q.hom (i.hom (z.val (x, y))) = 0 at h
      have hzf : D.ρ (s x) (f y) - f (x * y) + f x = i.hom (z.val (x, y)) := hz x y
      rw [← hzf, map_add, map_sub, Rep.hom_comm_apply, sub_add_eq_add_sub, sub_eq_zero] at h
      exact h.symm
    let c : unitaryContinuousOneCocycles s P :=
      ⟨fun x ↦ q.hom (f x), continuous_of_discreteTopology.comp hf, hc⟩
    exact ⟨_, formula c f z hf (fun _ ↦ rfl) (fun x y ↦ (hz x y).symm)⟩
  · rintro ⟨x, hx⟩
    obtain ⟨u, hu'⟩ := (ModuleCat.epi_iff_surjective (H1π P)).mp inferInstance (e x)
    choose b hb using fun g ↦ hq (u g)
    obtain ⟨w, hw⟩ := unitary_boundary_lift_cocycle i q hi hex u b hb
    change ι (d (e x)) = _ at hx
    rw [← hu', hd u b w hb hw, hιπ] at hx
    let w' := continuous_two_pullback s M hs w
    change (unitaryContinuousTwoCoboundaries s M).mkQ w' = _ at hx
    have hzero : (unitaryContinuousH2Map s i) ((unitaryContinuousTwoCoboundaries s M).mkQ w') =
        0 := by
      change (unitaryContinuousTwoCoboundaries s D).mkQ (continuous_two_map s i w') = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine ⟨b ∘ s, continuous_of_discreteTopology.comp hs, fun x y ↦ ?_⟩
      change D.ρ (s x) (b (s y)) - b (s (x * y)) + b (s x) = i.hom (w (s x, s y))
      rw [hw, dOne_apply, map_mul]
    rw [hx] at hzero
    exact (Submodule.Quotient.mk_eq_zero _).mp hzero

/-- For a permutation lattice the continuous boundary kernel has order
equal to that of first cohomology of the quotient representation. -/
theorem unitary_continuous_boundary_kernel_order [Finite G] [Module.Finite ℤ P]
    {Ω : Type} [Finite Ω] [MulAction G Ω] (hs : Continuous s) (hss : Function.Surjective s)
    (i : M ⟶ D) (q : D ⟶ P) (hi : Function.Injective i.hom)
    (hq : Function.Surjective q.hom) (hex : Function.Exact i.hom q.hom)
    (e : D ≃ₗ[ℤ] (Ω → ℤ)) (he : ∀ g m j, e (D.ρ g m) j = e m (g⁻¹ • j)) :
    Finite (unitaryContinuousH2Map s i).toAddMonoidHom.ker ∧
      Nat.card (unitaryContinuousH2Map s i).toAddMonoidHom.ker = Nat.card (H1 P) := by
  obtain ⟨δ, hinj, hδ, _⟩ := unitary_continuous_boundary_connecting s hs hss i q hi hq hex
    (unitary_permutation_h1 D e he)
  have hr : Function.Exact δ (unitaryContinuousH2Map s i).toAddMonoidHom := hδ
  let φ := (AddMonoidHom.ofInjective hinj).trans
    (AddEquiv.addSubgroupCongr (AddMonoidHom.exact_iff.mp hr).symm)
  let ψ := (unitaryContinuousH1Equiv s P hs hss).symm.toEquiv.trans φ.toEquiv
  letI := unitary_lattice_h1_finite P
  exact ⟨Finite.of_equiv _ ψ, (Nat.card_congr ψ).symm⟩

end Manin
