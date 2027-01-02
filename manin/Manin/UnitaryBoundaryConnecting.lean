import Manin.UnitaryLatticeCohomology
import Mathlib.Algebra.Exact
import Mathlib.RepresentationTheory.GroupCohomology.Functoriality

/-! §8, Lemma 8.2 (v1 lines 2568–2580). For an exact sequence of integral
representations the connecting map takes a class in degree one to the class
of the differential of any lift. The geometric identification of (pic) and
the comparison with continuous Galois cohomology are separate. -/

namespace Manin

open CategoryTheory groupCohomology

variable {G : Type} [Group G] {M D P : Rep ℤ G}

private theorem boundary_dOne_map (i : M ⟶ D) (b : G → M) (x : G × G) :
    i.hom (dOne M b x) = dOne D (fun g ↦ i.hom (b g)) x := by
  rw [dOne_apply, dOne_apply, map_add, map_sub, Rep.hom_comm_apply]

/-- The differential of any lift of a one-cocycle comes from a two-cocycle
in the kernel representation. -/
theorem unitary_boundary_lift_cocycle (i : M ⟶ D) (q : D ⟶ P)
    (hi : Function.Injective i.hom) (hex : Function.Exact i.hom q.hom)
    (c : oneCocycles P) (b : G → D) (hb : ∀ g, q.hom (b g) = c g) :
    ∃ z : twoCocycles M, ∀ x, i.hom (z x) = dOne D b x := by
  have h (x : G × G) : ∃ m : M, i.hom m = dOne D b x := by
    apply (hex _).mp
    rw [boundary_dOne_map, show (fun g ↦ q.hom (b g)) = c.val from funext hb]
    exact congrFun (show dOne P c.val = 0 from c.property) x
  choose z hz using h
  refine ⟨⟨z, (mem_twoCocycles_def z).mpr ?_⟩, hz⟩
  intro g k t
  apply hi
  rw [map_sub, map_add, map_sub, Rep.hom_comm_apply, hz, hz, hz, hz, map_zero]
  have hzero : dTwo D (dOne D b) = 0 := DFunLike.congr_fun (dTwo_comp_dOne D) b
  exact congrFun hzero (g, k, t)

private theorem boundary_lift_class (i : M ⟶ D) (q : D ⟶ P)
    (hi : Function.Injective i.hom) (hq : Function.Surjective q.hom)
    (hex : Function.Exact i.hom q.hom)
    {c c' : oneCocycles P} {b b' : G → D} {z z' : twoCocycles M}
    (hc : H1π P c = H1π P c')
    (hb : ∀ g, q.hom (b g) = c g) (hb' : ∀ g, q.hom (b' g) = c' g)
    (hz : ∀ x, i.hom (z x) = dOne D b x) (hz' : ∀ x, i.hom (z' x) = dOne D b' x) :
    H2π M z = H2π M z' := by
  have h : H1π P (c - c') = 0 := by
    change (H1π P).hom (c - c') = 0
    rw [map_sub, sub_eq_zero]
    exact hc
  obtain ⟨p, hp⟩ := (H1π_eq_zero_iff _).mp h
  obtain ⟨d, hd⟩ := hq p
  have lift (g : G) : ∃ m : M, i.hom m = (b - b' - dZero D d) g := by
    apply (hex _).mp
    change q.hom (b g - b' g - (D.ρ g d - d)) = 0
    rw [map_sub, map_sub, map_sub, Rep.hom_comm_apply, hb, hb', hd]
    exact sub_eq_zero.mpr (congrFun hp g).symm
  choose a ha using lift
  change (H2π M).hom z = (H2π M).hom z'
  rw [← sub_eq_zero, ← map_sub]
  apply (H2π_eq_zero_iff _).mpr
  refine ⟨a, ?_⟩
  funext x
  apply hi
  have hzero : dOne D (dZero D d) = 0 := DFunLike.congr_fun (dOne_comp_dZero D) d
  change i.hom (dOne M a x) = i.hom (z x - z' x)
  rw [boundary_dOne_map, show (fun g ↦ i.hom (a g)) = b - b' - dZero D d from funext ha,
    map_sub, map_sub, hzero, sub_zero, map_sub, hz, hz']
  rfl

/-- The connecting map is additive and its class formula holds for every
representative and every choice of lift. -/
theorem unitary_boundary_connecting_apply (i : M ⟶ D) (q : D ⟶ P)
    (hi : Function.Injective i.hom) (hq : Function.Surjective q.hom)
    (hex : Function.Exact i.hom q.hom) :
    ∃ δ : H1 P →+ H2 M, ∀ (c : oneCocycles P) (b : G → D) (z : twoCocycles M),
      (∀ g, q.hom (b g) = c g) → (∀ x, i.hom (z x) = dOne D b x) →
      δ (H1π P c) = H2π M z := by
  have reps : Function.Surjective (H1π P) :=
    (ModuleCat.epi_iff_surjective (H1π P)).mp inferInstance
  choose c hc using reps
  have lifts (x : H1 P) (g : G) : ∃ d : D, q.hom d = c x g := hq _
  choose b hb using lifts
  choose z hz using fun x ↦ unitary_boundary_lift_cocycle i q hi hex (c x) (b x) (hb x)
  have class_eq (x : H1 P) (c' : oneCocycles P) (b' : G → D) (z' : twoCocycles M)
      (hc' : H1π P c' = x) (hb' : ∀ g, q.hom (b' g) = c' g)
      (hz' : ∀ t, i.hom (z' t) = dOne D b' t) : H2π M (z x) = H2π M z' :=
    boundary_lift_class i q hi hq hex ((hc x).trans hc'.symm) (hb x) hb' (hz x) hz'
  let δ : H1 P →+ H2 M :=
    { toFun := fun x ↦ H2π M (z x)
      map_add' := fun x y ↦ by
        change H2π M (z (x + y)) = (H2π M).hom (z x) + (H2π M).hom (z y)
        rw [← map_add]
        apply class_eq _ (c x + c y) (b x + b y)
        · change (H1π P).hom (c x + c y) = _
          rw [map_add, hc, hc]
        · intro g
          change q.hom (b x g + b y g) = c x g + c y g
          rw [map_add, hb, hb]
        · intro t
          change i.hom (z x t + z y t) = _
          rw [map_add, hz, hz, map_add]
          rfl
      map_zero' := by
        rw [class_eq 0 0 0 0]
        · exact map_zero (H2π M).hom
        · exact map_zero (H1π P).hom
        · intro g
          exact map_zero q.hom.hom
        · intro t
          change i.hom 0 = dOne D 0 t
          rw [map_zero, map_zero]
          rfl }
  exact ⟨δ, fun c' b' z' hb' hz' ↦ class_eq _ c' b' z' rfl hb' hz'⟩

private theorem boundary_h1_map (q : D ⟶ P) (a : oneCocycles D) :
    H1Map (MonoidHom.id G) q (H1π D a) = H1π P (mapOneCocycles (MonoidHom.id G) q a) ∧
      ∀ g, mapOneCocycles (MonoidHom.id G) q a g = q.hom (a g) := by
  refine ⟨H1π_comp_H1Map_apply _ _ _, fun g ↦ ?_⟩
  exact congrFun (mapOneCocycles_comp_subtype_apply (MonoidHom.id G) q a) g

private theorem boundary_h2_map (i : M ⟶ D) (z : twoCocycles M) :
    H2Map (MonoidHom.id G) i (H2π M z) = H2π D (mapTwoCocycles (MonoidHom.id G) i z) ∧
      ∀ x, mapTwoCocycles (MonoidHom.id G) i z x = i.hom (z x) := by
  refine ⟨H2π_comp_H2Map_apply _ _ _, fun x ↦ ?_⟩
  exact congrFun (mapTwoCocycles_comp_subtype_apply (MonoidHom.id G) i z) x

/-- Exactness on both sides of the connecting homomorphism for integral representations. -/
theorem unitary_boundary_connecting (i : M ⟶ D) (q : D ⟶ P)
    (hi : Function.Injective i.hom) (hq : Function.Surjective q.hom)
    (hex : Function.Exact i.hom q.hom) :
    ∃ δ : H1 P →+ H2 M,
      (∀ (c : oneCocycles P) (b : G → D) (z : twoCocycles M),
        (∀ g, q.hom (b g) = c g) → (∀ x, i.hom (z x) = dOne D b x) →
        δ (H1π P c) = H2π M z) ∧
      Function.Exact (H1Map (MonoidHom.id G) q) δ ∧
      Function.Exact δ (H2Map (MonoidHom.id G) i) := by
  obtain ⟨δ, hδ⟩ := unitary_boundary_connecting_apply i q hi hq hex
  refine ⟨δ, hδ, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (H1π P)).mp inferInstance x
      choose b hb using fun g ↦ hq (c g)
      obtain ⟨z, hz⟩ := unitary_boundary_lift_cocycle i q hi hex c b hb
      rw [hδ c b z hb hz] at hx
      obtain ⟨m, hm⟩ := (H2π_eq_zero_iff _).mp hx
      let a : G → D := b - fun g ↦ i.hom (m g)
      have ha : a ∈ oneCocycles D := by
        change dOne D a = 0
        funext t
        change dOne D (b - fun g ↦ i.hom (m g)) t = 0
        rw [map_sub, Pi.sub_apply, ← boundary_dOne_map, congrFun hm t, hz, sub_self]
      let a' : oneCocycles D := ⟨a, ha⟩
      refine ⟨H1π D a', (boundary_h1_map q a').1.trans (congrArg (H1π P) ?_)⟩
      apply oneCocycles_ext
      intro g
      rw [(boundary_h1_map q a').2]
      change q.hom (b g - i.hom (m g)) = c g
      rw [map_sub, hb, (hex _).mpr ⟨m g, rfl⟩, sub_zero]
    · rintro ⟨y, rfl⟩
      obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (H1π D)).mp inferInstance y
      rw [(boundary_h1_map q a).1, hδ _ a.val 0 (fun g ↦ ((boundary_h1_map q a).2 g).symm)]
      · exact map_zero (H2π M).hom
      · intro t
        change i.hom 0 = dOne D a.val t
        rw [map_zero]
        exact (congrFun (show dOne D a.val = 0 from a.property) t).symm
  · intro x
    constructor
    · intro hx
      obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (H2π M)).mp inferInstance x
      rw [(boundary_h2_map i z).1] at hx
      obtain ⟨b, hb⟩ := (H2π_eq_zero_iff _).mp hx
      have hz (t : G × G) : i.hom (z t) = dOne D b t :=
        ((boundary_h2_map i z).2 t).symm.trans (congrFun hb t).symm
      let c : oneCocycles P := ⟨fun g ↦ q.hom (b g), by
        change dOne P _ = 0
        funext t
        rw [← boundary_dOne_map, ← hz]
        exact (hex _).mpr ⟨z t, rfl⟩⟩
      exact ⟨H1π P c, hδ c b z (fun _ ↦ rfl) hz⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (H1π P)).mp inferInstance y
      choose b hb using fun g ↦ hq (c g)
      obtain ⟨z, hz⟩ := unitary_boundary_lift_cocycle i q hi hex c b hb
      rw [hδ c b z hb hz, (boundary_h2_map i z).1]
      apply (H2π_eq_zero_iff _).mpr
      refine ⟨b, funext fun t ↦ (hz t).symm.trans ((boundary_h2_map i z).2 t).symm⟩

/-- The induced degree-two map on the underlying additive groups. -/
noncomputable def unitaryBoundaryH2Map (i : M ⟶ D) : H2 M →+ H2 D :=
  AddMonoidHom.mk' (H2Map (MonoidHom.id G) i) (map_add (H2Map (MonoidHom.id G) i).hom)

/-- Vanishing of first cohomology in the middle term identifies the kernel
of the degree-two map with first cohomology of the quotient. -/
theorem unitary_boundary_kernel_equiv (i : M ⟶ D) (q : D ⟶ P)
    (hi : Function.Injective i.hom) (hq : Function.Surjective q.hom)
    (hex : Function.Exact i.hom q.hom) (hD : Subsingleton (H1 D)) :
    Nonempty (H1 P ≃+ (unitaryBoundaryH2Map i).ker) := by
  obtain ⟨δ, _, hu, hδ⟩ := unitary_boundary_connecting i q hi hq hex
  have hinj : Function.Injective δ := by
    apply (injective_iff_map_eq_zero δ).mpr
    intro x hx
    obtain ⟨y, rfl⟩ := (hu x).mp hx
    rw [hD.elim y 0]
    exact map_zero (H1Map (MonoidHom.id G) q).hom
  have hr : Function.Exact δ (unitaryBoundaryH2Map i) := hδ
  exact ⟨(AddMonoidHom.ofInjective hinj).trans
    (AddEquiv.addSubgroupCongr (AddMonoidHom.exact_iff.mp hr).symm)⟩

/-- The finite quotient calculation of the boundary kernel order for a
permutation lattice and a finitely generated quotient. -/
theorem unitary_boundary_kernel_order [Finite G] [Module.Finite ℤ P]
    {Ω : Type} [Finite Ω] [MulAction G Ω] (i : M ⟶ D) (q : D ⟶ P)
    (hi : Function.Injective i.hom) (hq : Function.Surjective q.hom)
    (hex : Function.Exact i.hom q.hom) (e : D ≃ₗ[ℤ] (Ω → ℤ))
    (he : ∀ g m j, e (D.ρ g m) j = e m (g⁻¹ • j)) :
    Finite (unitaryBoundaryH2Map i).ker ∧
      Nat.card (unitaryBoundaryH2Map i).ker = Nat.card (H1 P) := by
  letI := unitary_lattice_h1_finite P
  obtain ⟨φ⟩ := unitary_boundary_kernel_equiv i q hi hq hex (unitary_permutation_h1 D e he)
  exact ⟨Finite.of_equiv _ φ.toEquiv, (Nat.card_congr φ.toEquiv).symm⟩

end Manin
