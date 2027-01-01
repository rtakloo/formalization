import Manin.HomCharacterIndex
import Manin.HomSmoothedUnfolding

/-! The character lattices of the stabilizers G_z and the measure da of §13.

In §13 the logarithm Log_z is written in the basis of X*_F(G_z) given by the chosen lifts, and da is
Lebesgue measure dual to this lattice. The comparison in §15 uses one measure da for all rational
orbits, the one in (1.5). Here this is derived from the following data.

* G acts on U on the right, compatibly with the Galois group, and z = o·a is a rational point. Then
  χ ↦ χ(a · a⁻¹) identifies X*(H) with X*(G_z). It does not depend on a and is Galois equivariant,
  because σ(a)a⁻¹ lies in H and characters are invariant under inner automorphisms. So it identifies
  the characters over F.
* G_z acts on the fiber at z of a linearized bundle by the transported character.
* The height coordinates are negative logarithms of adelic norms of a rational frame. This gives the
  sign in (13.2).
* Two bases of a lattice differ by a matrix of determinant ±1, and a family that generates a
  sublattice of index n gives the factor 1/n.

Not proved here, and visible as hypotheses: that the varieties of the manuscript provide these data,
the exact sequences of Proposition 1.1, the equivariance of X*(H) → P_U, and the class of the
homogeneous bundle of a character. Surjectivity of Log_z and the identity (13.5), with the mass
τ(G_z), are not treated. -/

namespace Manin

open MeasureTheory Set
open scoped ENNReal

/-! ### Transport of characters to a stabilizer -/

section Geometry

variable {Γ G K U : Type*} [Group Γ] [Group G] [MulDistribMulAction Γ G] [Field K]
    [MulSemiringAction Γ K] [MulAction Γ U]

/-- The geometric points of U = H\G with the right action of G, the base point o, and the Galois
action. -/
structure HomRightSpace (Γ : Type*) {G U : Type*} [Group Γ] [Group G] [MulDistribMulAction Γ G]
    [MulAction Γ U] (mv : U → G → U) (o : U) : Prop where
  one : ∀ u, mv u 1 = u
  mul : ∀ u g g', mv u (g * g') = mv (mv u g) g'
  transitive : ∀ u, ∃ a, mv o a = u
  galois : ∀ (σ : Γ) u g, σ • mv u g = mv (σ • u) (σ • g)
  base : ∀ σ : Γ, σ • o = o

/-- Closure properties of the regular functions on G over the algebraic closure. -/
structure HomRegularFunctions (Γ : Type*) {G K : Type*} [Group Γ] [Group G]
    [MulDistribMulAction Γ G] [Field K] [MulSemiringAction Γ K] (R : Set (G → K)) : Prop where
  one : (fun _ => 1) ∈ R
  mul : ∀ f ∈ R, ∀ f' ∈ R, (fun g => f g * f' g) ∈ R
  inv : ∀ f ∈ R, (fun g => f g⁻¹) ∈ R
  left : ∀ f ∈ R, ∀ a, (fun g => f (a * g)) ∈ R
  right : ∀ f ∈ R, ∀ a, (fun g => f (g * a)) ∈ R
  galois : ∀ f ∈ R, ∀ σ : Γ, (fun g => σ • f (σ⁻¹ • g)) ∈ R

variable {mv : U → G → U} {o : U} {R : Set (G → K)}

/-- The stabilizer G_u of a point. For u = o this is H. -/
def homStab (hU : HomRightSpace Γ mv o) (u : U) : Subgroup G where
  carrier := {g | mv u g = u}
  one_mem' := hU.one u
  mul_mem' := fun {g g'} hg hg' => by
    change mv u (g * g') = u
    rw [hU.mul, show mv u g = u from hg, show mv u g' = u from hg']
  inv_mem' := fun {g} hg => by
    change mv u g⁻¹ = u
    have h1 : mv (mv u g) g⁻¹ = u := by rw [← hU.mul, mul_inv_cancel, hU.one]
    rwa [show mv u g = u from hg] at h1

/-- The algebraic characters X*(S) of a closed subgroup S: those that extend to a regular function
on G. -/
def homCharacters (hR : HomRegularFunctions Γ R) (S : Subgroup G) :
    AddSubgroup (Additive (S →* Kˣ)) where
  carrier := {χ | ∃ f ∈ R, ∀ s : S, f s = (χ.toMul s : K)}
  zero_mem' := ⟨_, hR.one, fun _ => rfl⟩
  add_mem' := by
    rintro χ χ' ⟨f, hf, h⟩ ⟨f', hf', h'⟩
    exact ⟨_, hR.mul f hf f' hf', fun s => by rw [h, h']; rfl⟩
  neg_mem' := by
    rintro χ ⟨f, hf, h⟩
    refine ⟨_, hR.inv f hf, fun s => ?_⟩
    have h1 := h s⁻¹
    rw [map_inv] at h1
    exact h1

/-- The group X*(S), as a type of its own. -/
def HomChar (hR : HomRegularFunctions Γ R) (S : Subgroup G) : Type _ := homCharacters hR S

instance (hR : HomRegularFunctions Γ R) (S : Subgroup G) : AddCommGroup (HomChar hR S) :=
  { inferInstanceAs (AddGroup (homCharacters hR S)) with
    add_comm := fun χ χ' => Subtype.ext (mul_comm χ.val.toMul χ'.val.toMul) }

/-- The underlying homomorphism of an algebraic character. -/
def HomChar.hom {hR : HomRegularFunctions Γ R} {S : Subgroup G} (χ : HomChar hR S) : S →* Kˣ :=
  χ.val.toMul

/-- Characters with the same values are equal. -/
theorem hom_char_ext {hR : HomRegularFunctions Γ R} {S : Subgroup G} {χ χ' : HomChar hR S}
    (h : ∀ x, χ.hom x = χ'.hom x) : χ = χ' :=
  Subtype.ext (Additive.toMul.injective (MonoidHom.ext h))

/-- X*(H) has no torsion for connected H, if characters have closed fibers. G carries the Zariski
topology. This is the hypothesis `ht` below. -/
theorem hom_char_torsionFree {hR : HomRegularFunctions Γ R} {S : Subgroup G} [TopologicalSpace G]
    [PreconnectedSpace S] (hc : ∀ (χ : HomChar hR S) c, IsClosed (χ.hom ⁻¹' {c})) (χ : HomChar hR S)
    (n : ℕ) (hn : n ≠ 0) (h : n • χ = 0) : χ = 0 :=
  hom_char_ext fun x => DFunLike.congr_fun (hom_character_torsion (hc χ) hn fun y =>
    congrArg (fun χ : HomChar hR S => χ.hom y) h) x

/-- χ' is the Galois conjugate σχ, that is χ'(σs) = σ(χ(s)). -/
def HomGaloisConj (σ : Γ) {S : Subgroup G} (χ χ' : S →* Kˣ) : Prop :=
  ∀ s s' : S, (s' : G) = σ • (s : G) → (χ' s' : K) = σ • (χ s : K)

/-- The characters X*_F(S) over F: those fixed by the Galois group. -/
def homRational (hR : HomRegularFunctions Γ R) (S : Subgroup G) :
    AddSubgroup (HomChar hR S) where
  carrier := {χ | ∀ σ : Γ, HomGaloisConj σ χ.hom χ.hom}
  zero_mem' := fun σ _ _ _ => (smul_one σ).symm
  add_mem' := fun {χ χ'} h h' σ s s' hs => by
    change (χ.hom s' : K) * (χ'.hom s' : K) =
      σ • ((χ.hom s : K) * (χ'.hom s : K))
    rw [h σ s s' hs, h' σ s s' hs, smul_mul']
  neg_mem' := fun {χ} h σ s s' hs => by
    change (((χ.hom s')⁻¹ : Kˣ) : K) = σ • (((χ.hom s)⁻¹ : Kˣ) : K)
    rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, h σ s s' hs]
    exact (map_inv₀ (MulSemiringAction.toRingHom Γ K σ) _).symm

/-- The group X*_F(S), as a type of its own. -/
def HomRatChar (hR : HomRegularFunctions Γ R) (S : Subgroup G) : Type _ := homRational hR S

instance (hR : HomRegularFunctions Γ R) (S : Subgroup G) : AddCommGroup (HomRatChar hR S) :=
  { inferInstanceAs (AddGroup (homRational hR S)) with
    add_comm := fun χ χ' => Subtype.ext (add_comm χ.val χ'.val) }

/-- The isomorphism x ↦ a x a⁻¹ from G_v to G_u for v = u·a. -/
def homConj (hU : HomRightSpace Γ mv o) {u v : U} {a : G} (ha : mv u a = v) :
    homStab hU v →* homStab hU u where
  toFun x := ⟨a * x * a⁻¹, by
    change mv u (a * x * a⁻¹) = u
    rw [hU.mul, hU.mul, ha, show mv v x = v from x.property, ← ha, ← hU.mul, mul_inv_cancel,
      hU.one]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp [mul_assoc])

/-- The element a⁻¹ moves v = u·a back to u. -/
theorem hom_move_back (hU : HomRightSpace Γ mv o) {u v : U} {a : G} (ha : mv u a = v) :
    mv v a⁻¹ = u := by
  rw [← ha, ← hU.mul, mul_inv_cancel, hU.one]

/-- The transport χ ↦ χ(a · a⁻¹) from X*(G_u) to X*(G_v) for v = u·a. Algebraicity is preserved,
since translates of regular functions are regular. -/
def homTransport (hU : HomRightSpace Γ mv o) (hR : HomRegularFunctions Γ R) {u v : U} {a : G}
    (ha : mv u a = v) : HomChar hR (homStab hU u) →+ HomChar hR (homStab hU v) where
  toFun χ := ⟨Additive.ofMul (χ.hom.comp (homConj hU ha)), by
    obtain ⟨f, hf, h⟩ := χ.property
    exact ⟨_, hR.left _ (hR.right f hf a⁻¹) a, fun s => h (homConj hU ha s)⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The value of a transported character. -/
theorem hom_transport_apply (hU : HomRightSpace Γ mv o) (hR : HomRegularFunctions Γ R) {u v : U}
    {a : G} (ha : mv u a = v) (χ : HomChar hR (homStab hU u)) (x : homStab hU v) :
    (homTransport hU hR ha χ).hom x = χ.hom (homConj hU ha x) := rfl

/-- Characters are invariant under inner automorphisms. -/
theorem hom_character_inner {S : Subgroup G} (χ : S →* Kˣ) {x y k : S}
    (h : (y : G) = k * x * (k : G)⁻¹) : χ y = χ x := by
  have h1 : y = k * x * k⁻¹ := Subtype.ext h
  rw [h1, map_mul, map_mul, map_inv, mul_comm (χ k), mul_inv_cancel_right]

/-- The identification of character lattices does not depend on the choice of a. -/
theorem hom_transport_canonical (hU : HomRightSpace Γ mv o) (hR : HomRegularFunctions Γ R)
    {u v : U} {a a' : G} (ha : mv u a = v) (ha' : mv u a' = v) :
    homTransport hU hR ha = homTransport hU hR ha' := by
  refine AddMonoidHom.ext fun χ => hom_char_ext fun x => ?_
  have hk : mv u (a * a'⁻¹) = u := by rw [hU.mul, ha, hom_move_back hU ha']
  refine hom_character_inner χ.hom (k := ⟨a * a'⁻¹, hk⟩) ?_
  change a * x * a⁻¹ = a * a'⁻¹ * (a' * x * a'⁻¹) * (a * a'⁻¹)⁻¹
  group

/-- **Inner twisting.** For rational points u and v the transport is Galois equivariant, although a
need not be rational. The cocycle σ(a)a⁻¹ has values in G_u. -/
theorem hom_transport_galois (hU : HomRightSpace Γ mv o) (hR : HomRegularFunctions Γ R) {u v : U}
    {a : G} (ha : mv u a = v) {σ : Γ} (hu : σ • u = u) (hv : σ • v = v)
    {χ χ' : HomChar hR (homStab hU u)} (h : HomGaloisConj σ χ.hom χ'.hom) :
    HomGaloisConj σ (homTransport hU hR ha χ).hom (homTransport hU hR ha χ').hom := by
  intro x x' hx
  rw [hom_transport_apply, hom_transport_apply]
  have h0 : mv u (σ • a) = v := by
    have h1 := hU.galois σ u a
    rw [ha, hu, hv] at h1
    exact h1.symm
  have hk : mv u (σ • a * a⁻¹) = u := by rw [hU.mul, h0, hom_move_back hU ha]
  let y : homStab hU u := homConj hU h0 x'
  have h2 : (y : G) = σ • (homConj hU ha x : G) := by
    change σ • a * x' * (σ • a)⁻¹ = σ • (a * x * a⁻¹)
    rw [smul_mul', smul_mul', smul_inv', hx]
  have h3 : χ'.hom y = χ'.hom (homConj hU ha x') := by
    refine hom_character_inner χ'.hom (k := ⟨σ • a * a⁻¹, hk⟩) ?_
    change σ • a * x' * (σ • a)⁻¹ = σ • a * a⁻¹ * (a * x' * a⁻¹) * (σ • a * a⁻¹)⁻¹
    group
  rw [← h3]
  exact h _ _ h2

/-- Transport there and back is the identity. -/
theorem hom_transport_back (hU : HomRightSpace Γ mv o) (hR : HomRegularFunctions Γ R) {u v : U}
    {a b : G} (ha : mv u a = v) (hb : mv v b = u) (χ : HomChar hR (homStab hU u)) :
    homTransport hU hR hb (homTransport hU hR ha χ) = χ := by
  rw [hom_transport_canonical hU hR hb (hom_move_back hU ha)]
  refine hom_char_ext fun x => ?_
  refine congrArg χ.hom (Subtype.ext ?_)
  change a * (a⁻¹ * x * a⁻¹⁻¹) * a⁻¹ = x
  group

/-- **The canonical isomorphism X*_F(H) = X*_F(G_z)** for rational points, here between the
stabilizers of u and v = u·a. -/
def homTransportRational (hU : HomRightSpace Γ mv o) (hR : HomRegularFunctions Γ R) {u v : U}
    {a : G} (ha : mv u a = v) (hu : ∀ σ : Γ, σ • u = u) (hv : ∀ σ : Γ, σ • v = v) :
    HomRatChar hR (homStab hU u) ≃+ HomRatChar hR (homStab hU v) where
  toFun χ := ⟨homTransport hU hR ha χ.val, fun σ =>
    hom_transport_galois hU hR ha (hu σ) (hv σ) (χ.property σ)⟩
  invFun χ := ⟨homTransport hU hR (hom_move_back hU ha) χ.val, fun σ =>
    hom_transport_galois hU hR (hom_move_back hU ha) (hv σ) (hu σ) (χ.property σ)⟩
  left_inv _ := Subtype.ext (hom_transport_back hU hR ha _ _)
  right_inv _ := Subtype.ext (hom_transport_back hU hR _ ha _)
  map_add' _ _ := rfl

/-! ### The character on the fiber of a linearized bundle -/

/-- A line bundle on U with a linearization, as the set T of its nonzero vectors: `pr` is the
projection, `sc` the scalar multiplication and `mt` the right action of G. -/
structure HomLineBundle (mv : U → G → U) {T : Type*} (pr : T → U) (sc : Kˣ → T → T)
    (mt : T → G → T) : Prop where
  over : ∀ e g, pr (mt e g) = mv (pr e) g
  frame : ∀ u, ∃ e, pr e = u
  one : ∀ e, mt e 1 = e
  mul : ∀ e g g', mt e (g * g') = mt (mt e g) g'
  scale_mul : ∀ c c' e, sc (c * c') e = sc c (sc c' e)
  torsor : ∀ e e', pr e = pr e' → ∃ c, e' = sc c e
  free : ∀ c c' e, sc c e = sc c' e → c = c'
  linear : ∀ c e g, mt (sc c e) g = sc c (mt e g)

variable {T : Type*} {pr : T → U} {sc : Kˣ → T → T} {mt : T → G → T}

/-- The subgroup S of G_u acts on the fiber at u by χ, that is e·h = χ(h)e. -/
def HomFiberCharacter (pr : T → U) (sc : Kˣ → T → T) (mt : T → G → T) (u : U) {S : Subgroup G}
    (χ : S →* Kˣ) : Prop :=
  ∀ e, pr e = u → ∀ h : S, mt e h = sc (χ h) e

omit [MulSemiringAction Γ K] in
/-- G_u acts on the fiber at u by a character. -/
theorem hom_fiber_character_exists (hU : HomRightSpace Γ mv o) (B : HomLineBundle mv pr sc mt)
    (u : U) : ∃ χ : homStab hU u →* Kˣ, HomFiberCharacter pr sc mt u χ := by
  obtain ⟨e, he⟩ := B.frame u
  have h1 (h : homStab hU u) : ∃ c, mt e h = sc c e := B.torsor _ _ (by
    rw [B.over, he]
    exact (show mv u h = u from h.property).symm)
  choose c hc using h1
  refine ⟨MonoidHom.mk' c fun h h' => B.free _ _ e ?_, fun e' he' h => ?_⟩
  · rw [← hc, Subgroup.coe_mul, B.mul, hc, B.linear, hc, B.scale_mul]
  · obtain ⟨d, rfl⟩ := B.torsor e e' (he.trans he'.symm)
    change _ = sc (c h) _
    rw [B.linear, hc, ← B.scale_mul, ← B.scale_mul, mul_comm]

/-- The character on the fiber is unique. -/
theorem hom_fiber_character_unique (B : HomLineBundle mv pr sc mt) {u : U} {S : Subgroup G}
    {χ χ' : S →* Kˣ} (h : HomFiberCharacter pr sc mt u χ) (h' : HomFiberCharacter pr sc mt u χ') :
    χ = χ' := by
  obtain ⟨e, he⟩ := B.frame u
  exact MonoidHom.ext fun x => B.free _ _ e ((h e he x).symm.trans (h' e he x))

/-- If H acts on the fiber at o by χ, then G_z acts on the fiber at z by the transported character,
for every frame. -/
theorem hom_fiber_transport (hU : HomRightSpace Γ mv o) (hR : HomRegularFunctions Γ R)
    (B : HomLineBundle mv pr sc mt) {u v : U} {a : G} (ha : mv u a = v)
    {χ : HomChar hR (homStab hU u)} (h : HomFiberCharacter pr sc mt u χ.hom) :
    HomFiberCharacter pr sc mt v (homTransport hU hR ha χ).hom := by
  intro e he x
  have h1 := h (mt e a⁻¹) (by rw [B.over, he, hom_move_back hU ha]) (homConj hU ha x)
  have h2 := congrArg (fun e => mt e a) h1
  simp only [B.linear, ← B.mul] at h2
  rw [inv_mul_cancel, B.one] at h2
  rw [hom_transport_apply, ← h2]
  congr 1
  change (x : G) = a⁻¹ * (a * x * a⁻¹) * a
  group

end Geometry

/-! ### The measure dual to a lattice -/

section Dual

variable {Λ S : Type*} [AddCommGroup Λ] [Fintype S]

/-- The evaluations generate the measurable sets of the dual space Hom(Λ, ℝ). -/
instance homDualMeasurable : MeasurableSpace (Λ →+ ℝ) :=
  MeasurableSpace.comap (fun f => (f : Λ → ℝ)) inferInstance

omit [Fintype S] in
/-- Evaluation is measurable. -/
theorem hom_dual_eval_measurable (c : S → Λ) : Measurable fun (f : Λ →+ ℝ) k => f (c k) :=
  measurable_pi_lambda _ fun k =>
    (measurable_pi_apply (c k)).comp (comap_measurable fun f : Λ →+ ℝ => (f : Λ → ℝ))

/-- The coordinates on Hom(Λ, ℝ) given by a basis of Λ. -/
noncomputable def homDualCoord (b : Basis S ℤ Λ) : (Λ →+ ℝ) ≃ᵐ (S → ℝ) where
  toFun f k := f (b k)
  invFun v := (b.constr ℤ v).toAddMonoidHom
  left_inv f := by
    have h1 : b.constr ℤ (fun k => f (b k)) = f.toIntLinearMap :=
      b.ext fun k => b.constr_basis ℤ _ k
    exact AddMonoidHom.ext fun x => LinearMap.congr_fun h1 x
  right_inv v := funext fun k => b.constr_basis ℤ v k
  measurable_toFun := hom_dual_eval_measurable b
  measurable_invFun := by
    have h0 : Measurable fun (v : S → ℝ) (x : Λ) => b.constr ℤ v x := ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact h0 ht
    refine measurable_pi_lambda _ fun x => ?_
    have h1 : (fun v : S → ℝ => b.constr ℤ v x) = fun v => ∑ k, (b.equivFun x k : ℝ) * v k := by
      funext v
      rw [Basis.constr_apply_fintype]
      simp only [zsmul_eq_mul]
    change Measurable fun v : S → ℝ => b.constr ℤ v x
    rw [h1]
    exact Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).const_mul _

/-- Lebesgue measure on Hom(Λ, ℝ) dual to the lattice Λ: in the coordinates of some basis of Λ it is
Lebesgue measure. This is the convention for da in §13, with Λ = X*_F(G_z). -/
def HomDualMeasure (S : Type*) [Fintype S] {Λ : Type*} [AddCommGroup Λ] (μ : Measure (Λ →+ ℝ)) :
    Prop :=
  ∃ b : Basis S ℤ Λ, μ.map (fun f k => f (b k)) = volume

/-- The dual measure exists. -/
theorem hom_dual_measure_exists (b : Basis S ℤ Λ) :
    ∃ μ : Measure (Λ →+ ℝ), HomDualMeasure S μ := by
  refine ⟨volume.map (homDualCoord b).symm, b, ?_⟩
  change (volume.map (homDualCoord b).symm).map (homDualCoord b) = volume
  rw [Measure.map_map (homDualCoord b).measurable (homDualCoord b).symm.measurable]
  simp

/-- The index of the sublattice generated by an independent family is |det|. -/
theorem hom_index_det [DecidableEq S] (b : Basis S ℤ Λ) {c : S → Λ} (hc : LinearIndependent ℤ c) :
    (b.det c).natAbs = (AddSubgroup.closure (range c)).index := by
  haveI := Module.Free.of_basis b
  haveI := Module.Finite.of_basis b
  have h2 := Submodule.natAbs_det_basis_change b (Submodule.span ℤ (range c)) (Basis.span hc)
  have h3 : ((↑) : Submodule.span ℤ (range c) → Λ) ∘ Basis.span hc = c :=
    funext fun k => Basis.span_apply hc k
  rw [h3] at h2
  rw [h2, ← Submodule.span_int_eq_addSubgroup_closure, AddSubgroup.index_eq_card]
  rfl

/-- The covolume factor. For a family that generates a sublattice of finite index n, the dual
measure is n⁻¹ times Lebesgue measure. The factor is the determinant of the change of coordinates.
-/
theorem hom_dual_family {μ : Measure (Λ →+ ℝ)} (hμ : HomDualMeasure S μ) {c : S → Λ}
    (hc : LinearIndependent ℤ c) (h0 : (AddSubgroup.closure (range c)).index ≠ 0) :
    μ.map (fun f k => f (c k)) =
      (ENNReal.ofReal (AddSubgroup.closure (range c)).index)⁻¹ • volume := by
  classical
  obtain ⟨b, hv⟩ := hμ
  have h1 := hom_index_det b hc
  let M : Matrix S S ℝ := (b.toMatrix c).transpose.map (Int.cast : ℤ → ℝ)
  have hM : M.det = (b.det c : ℝ) := by
    rw [Basis.det_apply, ← Matrix.det_transpose (b.toMatrix c)]
    exact ((Int.castRingHom ℝ).map_det (b.toMatrix c).transpose).symm
  have ha : |M.det| = ((AddSubgroup.closure (range c)).index : ℝ) := by
    rw [hM, ← h1, Nat.cast_natAbs, Int.cast_abs]
  have hne : M.det ≠ 0 := by
    intro h
    rw [h, abs_zero] at ha
    exact h0 (by exact_mod_cast ha.symm)
  have hf : (fun (f : Λ →+ ℝ) k => f (c k)) = Matrix.toLin' M ∘ fun f k => f (b k) := by
    funext f k
    have h4 : c k = ∑ l, b.toMatrix c l k • b l := (b.sum_toMatrix_smul_self c k).symm
    conv_lhs => rw [h4, map_sum]
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, M]
  rw [hf, ← Measure.map_map (Matrix.toLin' M).continuous_of_finiteDimensional.measurable
    (hom_dual_eval_measurable b), hv, Real.map_matrix_volume_pi_eq_smul_volume_pi hne, abs_inv, ha,
    ENNReal.ofReal_inv_of_pos (by exact_mod_cast Nat.pos_of_ne_zero h0)]

/-- The dual measure is Lebesgue measure in the coordinates of every basis. The change of basis has
determinant ±1. -/
theorem hom_dual_basis {μ : Measure (Λ →+ ℝ)} (hμ : HomDualMeasure S μ) (b : Basis S ℤ Λ) :
    μ.map (fun f k => f (b k)) = volume := by
  have h1 : AddSubgroup.closure (range b) = ⊤ := by
    rw [← Submodule.span_int_eq_addSubgroup_closure, b.span_eq]
    rfl
  have h2 : (AddSubgroup.closure (range b)).index ≠ 0 := by
    rw [h1, AddSubgroup.index_top]
    exact one_ne_zero
  rw [hom_dual_family hμ b.linearIndependent h2, h1, AddSubgroup.index_top, Nat.cast_one,
    ENNReal.ofReal_one, inv_one, one_smul]

/-- The dual measure is unique. -/
theorem hom_dual_measure_unique {μ μ' : Measure (Λ →+ ℝ)} (h : HomDualMeasure S μ)
    (h' : HomDualMeasure S μ') : μ = μ' := by
  obtain ⟨b, hb⟩ := h
  exact (homDualCoord b).map_measurableEquiv_injective (hb.trans (hom_dual_basis h' b).symm)

/-- A disintegration over Hom(Λ, ℝ) with the dual measure, in the coordinates of a basis. It brings
the field `haar` of `HomUnfoldingData` from the measure da of the single stabilizer G_z to Lebesgue
measure on ℝ^s, which does not depend on z. -/
theorem hom_dual_disintegration {μ : Measure (Λ →+ ℝ)} (hμ : HomDualMeasure S μ)
    (b : Basis S ℤ Λ) {Y Q G : Type*} [MeasurableSpace Y] [MeasurableSpace Q] [MeasurableSpace G]
    {ν : Measure Y} [SigmaFinite ν] {π : Measure Q} [SigmaFinite π]
    {F : (Y × (Λ →+ ℝ)) × Q → G} (hF : Measurable F) :
    ((ν.prod μ).prod π).map F =
      ((ν.prod (volume : Measure (S → ℝ))).prod π).map
        fun w => F ((w.1.1, (homDualCoord b).symm w.1.2), w.2) := by
  have h1 : μ = volume.map (homDualCoord b).symm := by
    rw [← hom_dual_basis hμ b]
    change μ = (μ.map (homDualCoord b)).map (homDualCoord b).symm
    rw [Measure.map_map (homDualCoord b).symm.measurable (homDualCoord b).measurable]
    simp
  have h2 : MeasurePreserving (homDualCoord b).symm volume μ :=
    ⟨(homDualCoord b).symm.measurable, h1.symm⟩
  haveI : SigmaFinite μ := by
    rw [h1]
    exact (homDualCoord b).symm.sigmaFinite_map
  have h3 := ((MeasurePreserving.id ν).prod h2).prod (MeasurePreserving.id π)
  rw [← h3.map_eq, Measure.map_map hF h3.measurable]
  rfl

end Dual

/-! ### The logarithm and the height coordinates -/

section Logarithm

/-- The logarithm Log_z(h)(χ) = log|χ(h)|, as a homomorphism into the dual of the lattice. `ev`
evaluates characters over F at adelic points, with values in the ideles J, and `ab` is the logarithm
of the idele norm. -/
def homLog {Λ H J : Type*} [AddCommGroup Λ] [Group H] [CommGroup J]
    (ev : Λ →+ Additive (H →* J)) (ab : J →* Multiplicative ℝ) : H →* Multiplicative (Λ →+ ℝ) where
  toFun h := Multiplicative.ofAdd
    { toFun := fun χ => (ab ((ev χ).toMul h)).toAdd
      map_zero' := by simp
      map_add' := fun χ χ' => by simp }
  map_one' := by
    refine Multiplicative.toAdd.injective (AddMonoidHom.ext fun χ => ?_)
    change (ab ((ev χ).toMul 1)).toAdd = 0
    simp
  map_mul' h h' := by
    refine Multiplicative.toAdd.injective (AddMonoidHom.ext fun χ => ?_)
    change (ab ((ev χ).toMul (h * h'))).toAdd =
      (ab ((ev χ).toMul h)).toAdd + (ab ((ev χ).toMul h')).toAdd
    simp

/-- The height coordinates of §13 on the lifts L_k. `TA k` is the set of adelic frames of L_k, with
scalars J and the right action of G(𝔸), and `N k` is −Σ_v log‖·‖_v. The frame `fr z k` comes from a
nonzero rational vector at z, and G_z(𝔸) acts on it by the character `c z k`. -/
structure HomAdelicFrames {GA J O S : Type*} [Group GA] [CommGroup J] {Hz Λ : O → Type*}
    [∀ z, Group (Hz z)] [∀ z, AddCommGroup (Λ z)] (ι : ∀ z, Hz z →* GA)
    (ev : ∀ z, Λ z →+ Additive (Hz z →* J)) (ab : J →* Multiplicative ℝ) (c : ∀ z, S → Λ z)
    (chr : O → GA → S → ℝ) (TA : S → Type*) where
  mt : ∀ k, TA k → GA → TA k
  sc : ∀ k, J → TA k → TA k
  N : ∀ k, TA k → ℝ
  fr : ∀ (_ : O) k, TA k
  mul : ∀ k e g g', mt k e (g * g') = mt k (mt k e g) g'
  linear : ∀ k x e g, mt k (sc k x e) g = sc k x (mt k e g)
  /-- The negative logarithm of ‖x e‖ = |x|‖e‖. -/
  norm : ∀ k x e, N k (sc k x e) = N k e - (ab x).toAdd
  height : ∀ z g k, chr z g k = N k (mt k (fr z k) g)
  frame : ∀ z k h, mt k (fr z k) (ι z h) = sc k ((ev z (c z k)).toMul h) (fr z k)

variable {GA J O S : Type*} [Group GA] [CommGroup J] {Hz Λ : O → Type*}
    [∀ z, Group (Hz z)] [∀ z, AddCommGroup (Λ z)] {ι : ∀ z, Hz z →* GA}
    {ev : ∀ z, Λ z →+ Additive (Hz z →* J)} {ab : J →* Multiplicative ℝ} {c : ∀ z, S → Λ z}
    {chr : O → GA → S → ℝ} {TA : S → Type*}

/-- **(13.2)** on the coordinates of the lifts: a_z(hg) = a_z(g) − Log_z(h). The sign comes from the
negative logarithm in the height. -/
theorem hom_frames_shift (A : HomAdelicFrames ι ev ab c chr TA) (z : O) (h : Hz z) (g : GA)
    (k : S) : chr z (ι z h * g) k = chr z g k - (homLog (ev z) ab h).toAdd (c z k) := by
  rw [A.height, A.height, A.mul, A.frame, A.linear, A.norm]
  rfl

end Logarithm

/-! ### The index for an infinite Galois group -/

section Index

variable {Γ J XG XH PX PU PG : Type*} [Group Γ] [MulAction Γ J]
    [AddCommGroup XG] [AddCommGroup XH] [AddCommGroup PX] [AddCommGroup PU] [AddCommGroup PG]
    [DistribMulAction Γ PX] [DistribMulAction Γ PU] {div : XG →+ (J → ℤ)} {δ : (J → ℤ) →+ PX}
    {ρ : PX →+ PU} {res : XG →+ XH} {β : XH →+ PU} {pull : PU →+ PG}
    {PP A E BX Y S : Type*} [Fintype S] [MeasurableSpace A] [TopologicalSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace (E →L[ℝ] ℝ)]
    [BorelSpace (E →L[ℝ] ℝ)] [Fintype BX] [AddCommGroup BX] [MeasurableSpace Y] {r : ℕ}
    {D : CountingData PP A (E →L[ℝ] ℝ)} {C : Set E} {dt : Measure (E →L[ℝ] ℝ)}
    {ω : Measure A} {evX : BX → A → ℂ}

/-- `hom_adelic_index_one` without finiteness of Γ. A finite group cannot act on the algebraic
closure of a number field with this field as its invariants, so the bridge below needs this form.
Here the lifts are given, and no correction by a boundary divisor is needed. -/
theorem hom_adelic_index_infinite (h : HomPicardSequence Γ div δ ρ res β pull) [Subsingleton XG]
    [Subsingleton PG] (ht : ∀ (χ : XH) (n : ℕ), n ≠ 0 → n • χ = 0 → χ = 0)
    (H : AdelicData D C dt ω evX Y (S → ℝ) r) {i : homInvariants Γ PX →+ E}
    {e : Fin r ≃ MulAction.orbitRel.Quotient Γ J} {ℓ : S → homInvariants Γ PX}
    (hH : HomPicardCoordinates h H i e ℓ) (hdt : HomLatticeMeasure (Fin r ⊕ S) i dt)
    (hu : HomBasisModTorsion fun k => homRestrict h (ℓ k)) :
    H.index = 1 ∧ dt.map H.chart = H.dw.prod H.da := by
  have h1 : (AddSubgroup.closure (range (homPicardFamily h e ℓ))).index = 1 := by
    rw [hom_family_closure]
    have h2 : AddSubgroup.closure (range fun k => homRestrict h (ℓ k)) = ⊤ := by
      have hi := hom_torsion_index hu
      rw [hom_invariants_torsion h ht] at hi
      exact AddSubgroup.index_eq_one.mp (hi.trans Nat.card_unique)
    rw [h2, AddSubgroup.comap_top, AddSubgroup.index_top]
  have h3 := hom_lattice_split hdt (hom_family_independent h e hu) (by rw [h1]; exact one_ne_zero)
  have h4 : (fun t : E →L[ℝ] ℝ => ((fun j => t (i (homPicardFamily h e ℓ (Sum.inl j))),
      fun k => t (i (homPicardFamily h e ℓ (Sum.inr k)))) : (Fin r → ℝ) × (S → ℝ))) = H.chart := by
    funext t
    refine Prod.ext (funext fun j => ?_) (funext fun k => ?_)
    · rw [H.coordinate, hH.boundary]
      rfl
    · exact (hH.lifts t k).symm
  rw [h4, H.lattice, hH.dw, hH.da, h1] at h3
  have h5 : H.index = 1 := by
    have h6 := hom_index_unique H.index_pos (by norm_num : (0 : ℝ) < ((1 : ℕ) : ℝ)) h3
    simpa using h6
  exact ⟨h5, by rw [H.lattice, h5, ENNReal.ofReal_one, inv_one, one_smul]⟩

end Index

/-! ### The bridge -/

section Bridge

variable {Γ G K U : Type*} [Group Γ] [Group G] [MulDistribMulAction Γ G] [Field K]
    [MulSemiringAction Γ K] [MulAction Γ U] {mv : U → G → U} {o : U} {R : Set (G → K)}
    {J₀ XG PX PU PG S : Type*} [MulAction Γ J₀] [AddCommGroup XG] [AddCommGroup PX]
    [AddCommGroup PU] [AddCommGroup PG] [DistribMulAction Γ PX] [DistribMulAction Γ PU] [Fintype S]

/-- A family that is a basis modulo torsion is a basis, if there is no torsion. -/
theorem hom_basis_of_torsion {M : Type*} [AddCommGroup M] {u : S → M} (hu : HomBasisModTorsion u)
    (h0 : AddCommGroup.torsion M = ⊥) : ∃ b : Basis S ℤ M, ∀ k, b k = u k := by
  unfold HomBasisModTorsion at hu
  simp only [h0, AddSubgroup.mem_bot, sub_eq_zero] at hu
  have h1 : LinearIndependent ℤ u := Fintype.linearIndependent_iff.mpr fun n hn k =>
    congrFun ((hu 0).unique hn.symm (by simp : (0 : M) = ∑ i, (0 : S → ℤ) i • u i)) k
  refine ⟨Basis.mk h1 fun x _ => ?_, fun k => Basis.mk_apply h1 _ k⟩
  obtain ⟨n, hn, -⟩ := hu x
  exact (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨n, hn.symm⟩

/-- The Galois conjugate of an algebraic character of H. -/
theorem hom_conjugate_exists (hU : HomRightSpace Γ mv o) (hR : HomRegularFunctions Γ R) (σ : Γ)
    (χ : HomChar hR (homStab hU o)) : ∃ χ' : HomChar hR (homStab hU o),
      HomGaloisConj σ χ.hom χ'.hom := by
  have hs (τ : Γ) (x : homStab hU o) : τ • (x : G) ∈ homStab hU o := by
    change mv o (τ • (x : G)) = o
    have h1 := hU.galois τ o x
    rw [hU.base, show mv o x = o from x.property, hU.base] at h1
    exact h1.symm
  let f : homStab hU o →* Kˣ :=
    { toFun := fun x => Units.map (MulSemiringAction.toRingHom Γ K σ : K →* K)
        (χ.hom ⟨σ⁻¹ • (x : G), hs σ⁻¹ x⟩)
      map_one' := by
        have h1 : (⟨σ⁻¹ • ((1 : homStab hU o) : G), hs σ⁻¹ 1⟩ : homStab hU o) = 1 :=
          Subtype.ext (smul_one _)
        rw [h1, map_one, map_one]
      map_mul' := fun x y => by
        have h1 : (⟨σ⁻¹ • ((x * y : homStab hU o) : G), hs σ⁻¹ (x * y)⟩ : homStab hU o) =
            ⟨σ⁻¹ • (x : G), hs σ⁻¹ x⟩ * ⟨σ⁻¹ • (y : G), hs σ⁻¹ y⟩ :=
          Subtype.ext (smul_mul' _ _ _)
        rw [h1, map_mul, map_mul] }
  obtain ⟨q, hq, h⟩ := χ.property
  refine ⟨⟨Additive.ofMul f, _, hR.galois q hq σ, fun s => ?_⟩, fun s s' h1 => ?_⟩
  · exact congrArg (σ • ·) (h ⟨σ⁻¹ • (s : G), hs σ⁻¹ s⟩)
  · change σ • (χ.hom ⟨σ⁻¹ • (s' : G), hs σ⁻¹ s'⟩ : K) = _
    have h2 : (⟨σ⁻¹ • (s' : G), hs σ⁻¹ s'⟩ : homStab hU o) = s :=
      Subtype.ext ((congrArg (σ⁻¹ • ·) h1).trans (inv_smul_smul σ _))
    rw [h2]

variable {hU : HomRightSpace Γ mv o} {hR : HomRegularFunctions Γ R} {div : XG →+ (J₀ → ℤ)}
    {δ : (J₀ → ℤ) →+ PX} {ρ : PX →+ PU} {res : XG →+ HomChar hR (homStab hU o)}
    {β : HomChar hR (homStab hU o) →+ PU} {pull : PU →+ PG}

/-- X*_F(H) has a basis whose classes are the restrictions of the lifts. Here X*(H) = P_U and its
compatibility `hβ` with the Galois action are used. -/
theorem hom_lift_characters
    (h : HomPicardSequence Γ (XH := HomChar hR (homStab hU o)) div δ ρ res β pull) [Subsingleton XG]
    [Subsingleton PG]
    (ht : ∀ (χ : HomChar hR (homStab hU o)) (n : ℕ), n ≠ 0 → n • χ = 0 → χ = 0)
    (hβ : ∀ (σ : Γ) χ χ', HomGaloisConj σ χ.hom χ'.hom → β χ' = σ • β χ)
    {ℓ : S → homInvariants Γ PX} (hu : HomBasisModTorsion fun k => homRestrict h (ℓ k)) :
    ∃ b : Basis S ℤ (HomRatChar hR (homStab hU o)), ∀ k, β (b k).val = ρ (ℓ k) := by
  have hb := hom_character_bijective h
  let f : HomRatChar hR (homStab hU o) →+ homInvariants Γ PU :=
    (β.comp (homRational hR (homStab hU o)).subtype).codRestrict _ fun χ σ =>
      (hβ σ χ χ (χ.property σ)).symm
  have hf : Function.Bijective f := by
    refine ⟨fun χ χ' h1 => Subtype.ext (hb.1 (congrArg Subtype.val h1)), fun x => ?_⟩
    obtain ⟨χ, hχ⟩ := hb.2 x
    refine ⟨⟨χ, fun σ => ?_⟩, Subtype.ext hχ⟩
    obtain ⟨χ', h1⟩ := hom_conjugate_exists hU hR σ χ
    have h2 : χ' = χ := hb.1 (by rw [hβ σ χ χ' h1, hχ, x.property σ])
    rwa [h2] at h1
  obtain ⟨b, hb'⟩ := hom_basis_of_torsion hu (hom_invariants_torsion h ht)
  let e := AddEquiv.ofBijective f hf
  refine ⟨b.map e.symm.toIntLinearEquiv, fun k => ?_⟩
  have h1 : f (e.symm (b k)) = b k := e.apply_symm_apply (b k)
  exact (congrArg Subtype.val h1).trans (congrArg Subtype.val (hb' k))

/-- **The characters of the lifts at z form a basis of X*_F(G_z)**, for every rational point z.
`T k` is the k-th lift with its linearization, `hβc` says that the bundle with the class of χ has
the character χ at o, and `c k` is the character of G_z on the fiber at z. -/
theorem hom_stabilizer_basis
    (h : HomPicardSequence Γ (XH := HomChar hR (homStab hU o)) div δ ρ res β pull) [Subsingleton XG]
    [Subsingleton PG]
    (ht : ∀ (χ : HomChar hR (homStab hU o)) (n : ℕ), n ≠ 0 → n • χ = 0 → χ = 0)
    (hβ : ∀ (σ : Γ) χ χ', HomGaloisConj σ χ.hom χ'.hom → β χ' = σ • β χ)
    {ℓ : S → homInvariants Γ PX} (hu : HomBasisModTorsion fun k => homRestrict h (ℓ k))
    {T : S → Type*} {pr : ∀ k, T k → U} {sc : ∀ k, Kˣ → T k → T k} {mt : ∀ k, T k → G → T k}
    (B : ∀ k, HomLineBundle mv (pr k) (sc k) (mt k))
    (hβc : ∀ k χ, β χ = ρ (ℓ k) → HomFiberCharacter (pr k) (sc k) (mt k) o χ.hom)
    {z : U} (hz : ∀ σ : Γ, σ • z = z) {c : S → HomRatChar hR (homStab hU z)}
    (hc : ∀ k, HomFiberCharacter (pr k) (sc k) (mt k) z (c k).val.hom) :
    ∃ b : Basis S ℤ (HomRatChar hR (homStab hU z)), ∀ k, b k = c k := by
  obtain ⟨b, hb⟩ := hom_lift_characters h ht hβ hu
  obtain ⟨a, ha⟩ := hU.transitive z
  let e := homTransportRational hU hR ha hU.base hz
  refine ⟨b.map e.toIntLinearEquiv, fun k =>
    Subtype.ext (Subtype.ext (Additive.toMul.injective ?_))⟩
  exact hom_fiber_character_unique (B k)
    (hom_fiber_transport hU hR (B k) ha (hβc k (b k).val (hb k))) (hc k)

variable {GA JA O Y X : Type*} [Group GA] [MeasurableSpace GA] [CommGroup JA] {Hz Q : O → Type*}
    [∀ z, Group (Hz z)] [∀ z, MeasurableSpace (Q z)] {act : O → GA → Y} {chr : O → GA → S → ℝ}
    {p : GA → X} {D : HomPeriodModel act chr p Hz Q} {pz : O → U}
    {ev : ∀ z, HomRatChar hR (homStab hU (pz z)) →+ Additive (Hz z →* JA)}
    {ab : JA →* Multiplicative ℝ} {c : ∀ z, S → HomRatChar hR (homStab hU (pz z))}
    {TA : S → Type*}

/-- **The bridge from the lifts to da.** For every rational orbit the characters of the lifts at z
are a basis of X*_F(G_z). The map L_z of `HomPeriodModel` is the logarithm Log_z in this basis, its
kernel is G_z(𝔸)¹, and the measure dual to X*_F(G_z) is Lebesgue measure on ℝ^s, the same for all z.
None of these four statements is a hypothesis. -/
theorem hom_stabilizer_character_measure
    (h : HomPicardSequence Γ (XH := HomChar hR (homStab hU o)) div δ ρ res β pull)
    [Subsingleton XG] [Subsingleton PG]
    (ht : ∀ (χ : HomChar hR (homStab hU o)) (n : ℕ), n ≠ 0 → n • χ = 0 → χ = 0)
    (hβ : ∀ (σ : Γ) χ χ', HomGaloisConj σ χ.hom χ'.hom → β χ' = σ • β χ)
    {ℓ : S → homInvariants Γ PX} (hu : HomBasisModTorsion fun k => homRestrict h (ℓ k))
    {T : S → Type*} {pr : ∀ k, T k → U} {sc : ∀ k, Kˣ → T k → T k} {mt : ∀ k, T k → G → T k}
    (B : ∀ k, HomLineBundle mv (pr k) (sc k) (mt k))
    (hβc : ∀ k χ, β χ = ρ (ℓ k) → HomFiberCharacter (pr k) (sc k) (mt k) o χ.hom)
    (hz : ∀ z (σ : Γ), σ • pz z = pz z)
    (hc : ∀ z k, HomFiberCharacter (pr k) (sc k) (mt k) (pz z) (c z k).val.hom)
    (A : HomAdelicFrames D.ι ev ab c chr TA) (z : O) :
    ∃ b : Basis S ℤ (HomRatChar hR (homStab hU (pz z))), (∀ k, b k = c z k) ∧
      (∀ k₀, (D.L z k₀).toAdd = homDualCoord b (homLog (ev z) ab k₀).toAdd) ∧
      (D.L z).ker = (homLog (ev z) ab).ker ∧
      ∀ μ : Measure (HomRatChar hR (homStab hU (pz z)) →+ ℝ), HomDualMeasure S μ →
        μ.map (homDualCoord b) = volume := by
  obtain ⟨b, hb⟩ := hom_stabilizer_basis h ht hβ hu B hβc (hz z) (hc z)
  have h1 (k₀ : Hz z) : (D.L z k₀).toAdd = homDualCoord b (homLog (ev z) ab k₀).toAdd := by
    funext k
    have h2 := hom_frames_shift A z k₀ 1 k
    rw [D.shift, Pi.sub_apply, sub_right_inj] at h2
    rw [h2, ← hb]
    rfl
  refine ⟨b, hb, h1, ?_, fun μ hμ => hom_dual_basis hμ b⟩
  ext k₀
  have h3 : homDualCoord b 0 = 0 := rfl
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← toAdd_eq_zero, ← toAdd_eq_zero, h1, ← h3]
  exact (homDualCoord b).injective.eq_iff

/-- **The input of §15 from the data of the single stabilizers.** Suppose that the disintegration
(13.5) holds for every z with the measure `μ z` dual to the lattice `Λ z` and with a section `d z`
of the logarithm with values in Hom(Λ z, ℝ). Then `HomUnfoldingData` holds with Lebesgue measure on
ℝ^s for all z. The bases `b z` and `hL` are supplied by `hom_stabilizer_character_measure`. -/
noncomputable def homUnfoldingOfDual {Λ : O → Type*} [∀ z, AddCommGroup (Λ z)] [MeasurableSpace Y]
    {ev : ∀ z, Λ z →+ Additive (Hz z →* JA)} (b : ∀ z, Basis S ℤ (Λ z))
    (hL : ∀ z k₀, (D.L z k₀).toAdd = homDualCoord (b z) (homLog (ev z) ab k₀).toAdd)
    {μ : ∀ z, Measure (Λ z →+ ℝ)} (hμ : ∀ z, HomDualMeasure S (μ z)) {dg : Measure GA}
    {ν : Measure Y} [SigmaFinite ν] {τ : O → ℝ} {w : O → GA → ℝ} {Γz : O → Subgroup GA}
    [MeasurableMul₂ GA] (hΩ : ∀ z, MeasurableSet (range (act z)))
    (σ : ∀ z, range (act z) → GA) (d : ∀ z, (Λ z →+ ℝ) → Hz z) (dom : O → Set GA)
    (lift : ∀ z y, act z (σ z y) = y)
    (log : ∀ z f, homLog (ev z) ab (d z f) = Multiplicative.ofAdd f)
    (measurable_σ : ∀ z, Measurable (σ z)) (measurable_d : ∀ z, Measurable fun f => D.ι z (d z f))
    (domain : ∀ z, IsFundamentalDomain (Γz z) (dom z) dg)
    (haar : ∀ z, dg.restrict (dom z) =
      (ENNReal.ofReal (τ z) • (((ν.comap ((↑) : range (act z) → Y)).prod (μ z)).prod (D.π z)).map
        fun q => D.ι z (D.s z q.2).val * (D.ι z (d z q.1.2) * σ z q.1.1)).withDensity
        fun g => ENNReal.ofReal (Real.exp (w z g))) :
    HomUnfoldingData D dg ν (volume : Measure (S → ℝ)) τ w Γz where
  σ := σ
  d z v := d z ((homDualCoord (b z)).symm v)
  dom := dom
  lift := lift
  log z v := Multiplicative.toAdd.injective (by
    rw [hL, log, toAdd_ofAdd, MeasurableEquiv.apply_symm_apply, toAdd_ofAdd])
  measurable_σ := measurable_σ
  measurable_d z := (measurable_d z).comp (homDualCoord (b z)).symm.measurable
  domain := domain
  haar z := by
    haveI := hom_comap_sigmaFinite (ν := ν) (hΩ z)
    haveI := D.probability z
    have hF : Measurable fun q : (range (act z) × (Λ z →+ ℝ)) × Q z =>
        D.ι z (D.s z q.2).val * (D.ι z (d z q.1.2) * σ z q.1.1) :=
      ((D.measurable_section z).comp measurable_snd).mul
        (((measurable_d z).comp (measurable_snd.comp measurable_fst)).mul
          ((measurable_σ z).comp (measurable_fst.comp measurable_fst)))
    rw [haar, hom_dual_disintegration (hμ z) (b z) hF]

variable {PP A₀ E BX Y₀ : Type*} [MeasurableSpace A₀] [TopologicalSpace A₀]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace (E →L[ℝ] ℝ)]
    [BorelSpace (E →L[ℝ] ℝ)] [Fintype BX] [AddCommGroup BX] [MeasurableSpace Y₀] {r : ℕ}
    {D₀ : CountingData PP A₀ (E →L[ℝ] ℝ)} {C : Set E} {dt : Measure (E →L[ℝ] ℝ)}
    {ω : Measure A₀} {evX : BX → A₀ → ℂ}

/-- **Agreement with (1.5).** For every rational orbit dt is the product of dw with the measure da_z
dual to X*_F(G_z), in the coordinates of the lifts, and the index is one. That `H.da` is Lebesgue
measure is part of `HomPicardCoordinates`; the new part is that da_z is Lebesgue measure too. -/
theorem hom_stabilizer_adelic_measure
    (h : HomPicardSequence Γ (XH := HomChar hR (homStab hU o)) div δ ρ res β pull)
    [Subsingleton XG] [Subsingleton PG]
    (ht : ∀ (χ : HomChar hR (homStab hU o)) (n : ℕ), n ≠ 0 → n • χ = 0 → χ = 0)
    (hβ : ∀ (σ : Γ) χ χ', HomGaloisConj σ χ.hom χ'.hom → β χ' = σ • β χ)
    {ℓ : S → homInvariants Γ PX} (hu : HomBasisModTorsion fun k => homRestrict h (ℓ k))
    {T : S → Type*} {pr : ∀ k, T k → U} {sc : ∀ k, Kˣ → T k → T k} {mt : ∀ k, T k → G → T k}
    (B : ∀ k, HomLineBundle mv (pr k) (sc k) (mt k))
    (hβc : ∀ k χ, β χ = ρ (ℓ k) → HomFiberCharacter (pr k) (sc k) (mt k) o χ.hom)
    (H : AdelicData D₀ C dt ω evX Y₀ (S → ℝ) r) {i : homInvariants Γ PX →+ E}
    {e : Fin r ≃ MulAction.orbitRel.Quotient Γ J₀} (hH : HomPicardCoordinates h H i e ℓ)
    (hdt : HomLatticeMeasure (Fin r ⊕ S) i dt) {z : U} (hz : ∀ σ : Γ, σ • z = z)
    {c : S → HomRatChar hR (homStab hU z)}
    (hc : ∀ k, HomFiberCharacter (pr k) (sc k) (mt k) z (c k).val.hom)
    {μ : Measure (HomRatChar hR (homStab hU z) →+ ℝ)} (hμ : HomDualMeasure S μ) :
    H.index = 1 ∧ H.da = μ.map (fun f k => f (c k)) ∧
      dt.map H.chart = H.dw.prod (μ.map fun f k => f (c k)) := by
  obtain ⟨b, hb⟩ := hom_stabilizer_basis h ht hβ hu B hβc hz hc
  have h1 : H.da = μ.map (fun f k => f (c k)) := by
    have h2 : (fun (f : HomRatChar hR (homStab hU z) →+ ℝ) k => f (c k)) = fun f k => f (b k) :=
      funext fun f => funext fun k => by rw [hb]
    rw [hH.da, h2, hom_dual_basis hμ b]
  obtain ⟨h3, h4⟩ := hom_adelic_index_infinite h ht H hH hdt hu
  exact ⟨h3, h1, h1 ▸ h4⟩

end Bridge

/-! ### Examples

First a lattice: for ℤ² and the family (1, 1), (1, −1) the index is two, and the measure dual to ℤ²
is half of Lebesgue measure in these coordinates. The determinant is −2, and its sign disappears.

Then a model with two rational points. G is the semidirect product of ℚˣ with ±1, which acts on ℚˣ
by inversion, and U = ±1 with H = ℚˣ. Both points have the stabilizer ℚˣ, but the lift with the
character x at the point 1 has the character x⁻¹ at the point −1. So the logarithm in the lift
coordinates changes its sign from one point to the other, while the measure da is the same. Both
points lie in one G(ℚ)-orbit, the adelic side is a separate one-dimensional model, and no nontrivial
cocycle σ(a)a⁻¹ occurs. -/

section Lattice

/-- The characters (1, 1) and (1, −1) of a split torus with character lattice ℤ². -/
def homMeasureFamily : Fin 2 → ℤ × ℤ := ![(1, 1), (1, -1)]

/-- The determinant is −2. -/
theorem hom_measure_family_det : (Basis.finTwoProd ℤ).det homMeasureFamily = -2 := by
  simp [Basis.det_apply, Matrix.det_fin_two, Basis.toMatrix_apply, homMeasureFamily]

/-- The family is independent. -/
theorem hom_measure_family_independent : LinearIndependent ℤ homMeasureFamily := by
  rw [Fintype.linearIndependent_iff]
  intro n hn
  simp only [Fin.sum_univ_two, homMeasureFamily, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at hn
  intro k
  fin_cases k <;> simp <;> omega

/-- The family generates a sublattice of index two, and the dual measure of ℤ² is half of Lebesgue
measure in its coordinates, as in (1.5) with i_U = 2. -/
theorem hom_measure_lattice_example {μ : Measure (ℤ × ℤ →+ ℝ)} (hμ : HomDualMeasure (Fin 2) μ) :
    (AddSubgroup.closure (range homMeasureFamily)).index = 2 ∧
      μ.map (fun f k => f (homMeasureFamily k)) = (2 : ℝ≥0∞)⁻¹ • volume := by
  have h1 := hom_index_det (Basis.finTwoProd ℤ) hom_measure_family_independent
  rw [hom_measure_family_det] at h1
  have h2 : (AddSubgroup.closure (range homMeasureFamily)).index = 2 := h1.symm
  have h3 := hom_dual_family hμ hom_measure_family_independent (by rw [h2]; exact two_ne_zero)
  rw [h2] at h3
  exact ⟨h2, by simpa using h3⟩

end Lattice

section Model

/-- The semidirect product of ℚˣ with the group ±1 acting by inversion. -/
@[ext] structure HomSwapGroup where
  x : ℚˣ
  s : ℤˣ

instance : Group HomSwapGroup where
  mul g h := ⟨g.x * h.x ^ (g.s : ℤ), g.s * h.s⟩
  one := ⟨1, 1⟩
  inv g := ⟨g.x⁻¹ ^ (g.s : ℤ), g.s⟩
  mul_assoc g h k := HomSwapGroup.ext (by
    change g.x * h.x ^ (g.s : ℤ) * k.x ^ ((g.s * h.s : ℤˣ) : ℤ) =
      g.x * (h.x * k.x ^ (h.s : ℤ)) ^ (g.s : ℤ)
    rw [Units.val_mul, mul_zpow, ← zpow_mul, mul_comm (h.s : ℤ), mul_assoc]) (mul_assoc _ _ _)
  one_mul g := HomSwapGroup.ext (by
    change 1 * g.x ^ ((1 : ℤˣ) : ℤ) = g.x
    simp) (one_mul _)
  mul_one g := HomSwapGroup.ext (by
    change g.x * 1 ^ (g.s : ℤ) = g.x
    simp) (mul_one _)
  inv_mul_cancel g := HomSwapGroup.ext (by
    change g.x⁻¹ ^ (g.s : ℤ) * g.x ^ (g.s : ℤ) = 1
    rw [← mul_zpow, inv_mul_cancel, one_zpow]) (Int.units_mul_self g.s)

/-- The first coordinate of a product. -/
theorem hom_swap_mul_x (g h : HomSwapGroup) : (g * h).x = g.x * h.x ^ (g.s : ℤ) := rfl

/-- The second coordinate of a product. -/
theorem hom_swap_mul_s (g h : HomSwapGroup) : (g * h).s = g.s * h.s := rfl

/-! The Galois group of order two acts trivially, as for a split form. -/

local instance : MulSemiringAction HomIndexTwo ℚ where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

local instance : MulDistribMulAction HomIndexTwo HomSwapGroup where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

local instance : MulAction HomIndexTwo ℤˣ where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

local instance : MulAction HomIndexTwo Empty where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- U = ±1, on which G acts through its second coordinate. -/
theorem hom_swap_space :
    HomRightSpace HomIndexTwo (fun (u : ℤˣ) (g : HomSwapGroup) => u * g.s) 1 where
  one u := mul_one u
  mul _ _ _ := (mul_assoc _ _ _).symm
  transitive u := ⟨⟨1, u⟩, one_mul u⟩
  galois _ _ _ := rfl
  base _ := rfl

/-- The functions that are a multiple of a power of x on each of the two components. -/
def homSwapRegular : Set (HomSwapGroup → ℚ) :=
  {f | ∃ (a : ℤˣ → ℚ) (n : ℤˣ → ℤ), ∀ g, f g = a g.s * (g.x : ℚ) ^ n g.s}

/-- They have the closure properties of regular functions. -/
theorem hom_swap_regular : HomRegularFunctions HomIndexTwo homSwapRegular where
  one := ⟨fun _ => 1, fun _ => 0, fun _ => by simp⟩
  mul := by
    rintro f ⟨a, n, h⟩ f' ⟨a', n', h'⟩
    refine ⟨fun s => a s * a' s, fun s => n s + n' s, fun g => ?_⟩
    change f g * f' g = _
    rw [h, h', zpow_add₀ g.x.ne_zero]
    ring
  inv := by
    rintro f ⟨a, n, h⟩
    refine ⟨a, fun s => -(s * n s), fun g => ?_⟩
    change f g⁻¹ = _
    rw [h]
    change a g.s * ((g.x⁻¹ ^ (g.s : ℤ) : ℚˣ) : ℚ) ^ n g.s = _
    rw [Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, ← zpow_mul, inv_zpow, ← zpow_neg]
  left := by
    rintro f ⟨a, n, h⟩ b
    refine ⟨fun s => a (b.s * s) * (b.x : ℚ) ^ n (b.s * s), fun s => b.s * n (b.s * s),
      fun g => ?_⟩
    change f (b * g) = _
    rw [h, hom_swap_mul_s, hom_swap_mul_x, Units.val_mul, Units.val_zpow_eq_zpow_val, mul_zpow,
      ← zpow_mul, mul_assoc]
  right := by
    rintro f ⟨a, n, h⟩ b
    refine ⟨fun s => a (s * b.s) * ((b.x : ℚ) ^ (s : ℤ)) ^ n (s * b.s), fun s => n (s * b.s),
      fun g => ?_⟩
    change f (g * b) = _
    rw [h, hom_swap_mul_s, hom_swap_mul_x, Units.val_mul, Units.val_zpow_eq_zpow_val, mul_zpow]
    ring
  galois f hf _ := hf

/-- The stabilizer of a point is ℚˣ. -/
theorem hom_swap_stab {u : ℤˣ} (g : homStab hom_swap_space u) : g.val.s = 1 :=
  mul_eq_left.mp (show u * g.val.s = u from g.property)

/-- The character x ↦ x^n of the stabilizer of u. -/
def homSwapChar (u : ℤˣ) : ℤ →+ HomChar hom_swap_regular (homStab hom_swap_space u) where
  toFun n := ⟨Additive.ofMul
    { toFun := fun g => g.val.x ^ n
      map_one' := one_zpow n
      map_mul' := fun g g' => by
        rw [Subgroup.coe_mul, hom_swap_mul_x, hom_swap_stab g, Units.val_one, zpow_one,
          mul_zpow] }, _, ⟨fun _ => 1, fun _ => n, fun _ => rfl⟩, fun g => by
      change 1 * (g.val.x : ℚ) ^ n = ((g.val.x ^ n : ℚˣ) : ℚ)
      rw [one_mul, Units.val_zpow_eq_zpow_val]⟩
  map_zero' := hom_char_ext fun g => zpow_zero g.val.x
  map_add' n m := hom_char_ext fun g => zpow_add g.val.x n m

/-- The value of this character. -/
theorem hom_swap_char_apply (u : ℤˣ) (n : ℤ) (g : homStab hom_swap_space u) :
    (homSwapChar u n).hom g = g.val.x ^ n := rfl

/-- These are all algebraic characters. -/
theorem hom_swap_char_bijective (u : ℤˣ) : Function.Bijective (homSwapChar u) := by
  constructor
  · intro n m h
    have h1 := congrArg (fun χ => ((χ.hom ⟨⟨Units.mk0 2 two_ne_zero, 1⟩, mul_one u⟩ : ℚˣ) : ℚ)) h
    simp only [hom_swap_char_apply, Units.val_zpow_eq_zpow_val, Units.val_mk0] at h1
    exact zpow_right_injective₀ two_pos (by norm_num) h1
  · intro χ
    obtain ⟨f, ⟨a, n, hf⟩, h⟩ := χ.property
    have h1 (g : homStab hom_swap_space u) : ((χ.hom g : ℚˣ) : ℚ) = a 1 * (g.val.x : ℚ) ^ n 1 := by
      have h2 := h g
      rw [hf, hom_swap_stab g] at h2
      exact h2.symm
    have h3 : a 1 = 1 := by
      have h4 := h1 1
      rw [map_one] at h4
      change (1 : ℚ) = a 1 * (((1 : ℚˣ) : ℚ)) ^ n 1 at h4
      simpa using h4.symm
    refine ⟨n 1, hom_char_ext fun g => Units.ext ?_⟩
    rw [h1, h3, one_mul, hom_swap_char_apply, Units.val_zpow_eq_zpow_val]

/-- The exponent of a character. -/
noncomputable def homSwapDegree (u : ℤˣ) :
    HomChar hom_swap_regular (homStab hom_swap_space u) ≃+ ℤ :=
  (AddEquiv.ofBijective _ (hom_swap_char_bijective u)).symm

/-- The exponent of x^n is n. -/
theorem hom_swap_degree_char (u : ℤˣ) (n : ℤ) : homSwapDegree u (homSwapChar u n) = n :=
  (AddEquiv.ofBijective _ (hom_swap_char_bijective u)).symm_apply_apply n

/-- X*(H) = P_U = ℤ. -/
noncomputable def homSwapClass :
    HomChar hom_swap_regular (homStab hom_swap_space 1) →+ HomIndexTrivial ℤ :=
  (homSwapDegree 1).toAddMonoidHom

/-- The exact sequences. There is no boundary, and Pic(X) = P_U = ℤ. -/
theorem hom_swap_sequence :
    HomPicardSequence HomIndexTwo (J := Empty) (XG := Unit)
      (XH := HomChar hom_swap_regular (homStab hom_swap_space 1)) (PX := HomIndexTrivial ℤ)
      (PU := HomIndexTrivial ℤ) (PG := Unit) 0 0 (AddMonoidHom.id _) 0 homSwapClass 0 where
  units f := ⟨fun _ => ⟨(), Subsingleton.elim _ _⟩, fun _ => rfl⟩
  boundary x := ⟨fun h => ⟨0, h.symm⟩, by rintro ⟨-, rfl⟩; rfl⟩
  restrict := Function.surjective_id
  characters χ := ⟨fun h => ⟨(), ((homSwapDegree 1).map_eq_zero_iff.mp h).symm⟩, by
    rintro ⟨-, rfl⟩; exact map_zero homSwapClass⟩
  pullback x := ⟨fun _ => (homSwapDegree 1).surjective x, fun _ => rfl⟩
  equivariant _ _ := rfl
  equivariant_restrict _ _ := rfl

/-- The generator of Pic(X). -/
def homSwapLift (_ : Unit) : homInvariants HomIndexTwo (HomIndexTrivial ℤ) :=
  ⟨(1 : ℤ), fun _ => rfl⟩

/-- The characters have no torsion. -/
theorem hom_swap_torsion (χ : HomChar hom_swap_regular (homStab hom_swap_space 1)) (n : ℕ)
    (hn : n ≠ 0) (h : n • χ = 0) : χ = 0 := by
  have h1 := congrArg (homSwapDegree 1) h
  rw [map_nsmul, map_zero] at h1
  exact (homSwapDegree 1).map_eq_zero_iff.mp (hom_index_int_torsion _ n hn h1)

/-- The lift gives a basis of P_U^Γ. -/
theorem hom_swap_basis :
    HomBasisModTorsion fun k => homRestrict hom_swap_sequence (homSwapLift k) := by
  intro x
  rw [hom_invariants_torsion hom_swap_sequence hom_swap_torsion]
  have h1 (n : Unit → ℤ) : (∑ k, n k • homRestrict hom_swap_sequence (homSwapLift k) :
      homInvariants HomIndexTwo (HomIndexTrivial ℤ)).val = (n () : ℤ) := by
    rw [Fintype.sum_unique]
    change n () • (1 : ℤ) = n ()
    simp
  refine ⟨fun _ => ((x : HomIndexTrivial ℤ) : ℤ), ?_, fun n hn => funext fun _ => ?_⟩
  · refine AddSubgroup.mem_bot.mpr (sub_eq_zero.mpr (Subtype.ext ?_))
    exact (h1 fun _ => (x.val : ℤ)).symm
  · have h2 := congrArg Subtype.val (sub_eq_zero.mp (AddSubgroup.mem_bot.mp hn))
    exact (h1 n).symm.trans h2.symm

/-- The action of G on the nonzero vectors (t, u) of the bundle. The stabilizer acts by x^u. -/
def homSwapMove (e : ℚˣ × ℤˣ) (g : HomSwapGroup) : ℚˣ × ℤˣ :=
  (e.1 * g.x ^ (e.2 : ℤ), e.2 * g.s)

/-- The linearized bundle of the lift. -/
theorem hom_swap_bundle : HomLineBundle (fun (u : ℤˣ) (g : HomSwapGroup) => u * g.s) Prod.snd
    (fun (a : ℚˣ) (e : ℚˣ × ℤˣ) => (a * e.1, e.2)) homSwapMove where
  over _ _ := rfl
  frame u := ⟨(1, u), rfl⟩
  one e := Prod.ext (by change e.1 * 1 ^ (e.2 : ℤ) = e.1; simp) (mul_one e.2)
  mul e g g' := Prod.ext (by
    change e.1 * (g.x * g'.x ^ (g.s : ℤ)) ^ (e.2 : ℤ) =
      e.1 * g.x ^ (e.2 : ℤ) * g'.x ^ ((e.2 * g.s : ℤˣ) : ℤ)
    rw [Units.val_mul, mul_zpow, ← zpow_mul, mul_comm (g.s : ℤ), mul_assoc])
    (mul_assoc e.2 g.s g'.s).symm
  scale_mul _ _ _ := Prod.ext (mul_assoc _ _ _) rfl
  torsor e e' h := ⟨e'.1 * e.1⁻¹, Prod.ext (by simp) h.symm⟩
  free _ _ _ h := mul_right_cancel (congrArg Prod.fst h)
  linear _ _ _ := Prod.ext (mul_assoc _ _ _) rfl

/-- The stabilizer of u acts on the fiber at u by x^u. -/
theorem hom_swap_fiber (u : ℤˣ) : HomFiberCharacter Prod.snd
    (fun (a : ℚˣ) (e : ℚˣ × ℤˣ) => (a * e.1, e.2)) homSwapMove u (homSwapChar u u).hom := by
  rintro ⟨t, _⟩ rfl g
  exact Prod.ext (mul_comm t _) (mul_eq_left.mpr (hom_swap_stab g))

/-- The character x^u of the lift at u, over F. -/
def homSwapRational (u : ℤˣ) (_ : Unit) : HomRatChar hom_swap_regular (homStab hom_swap_space u) :=
  ⟨homSwapChar u u, fun _ s s' h => by
    have h1 : s' = s := Subtype.ext h
    rw [h1]
    rfl⟩

/-- Adelic evaluation, with the logarithm of an idele as its only coordinate: x^n is n·log. -/
noncomputable def homSwapEval (u : ℤˣ) :
    HomRatChar hom_swap_regular (homStab hom_swap_space u) →+
      Additive (Multiplicative ℝ →* Multiplicative ℝ) where
  toFun χ := Additive.ofMul
    (AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft (homSwapDegree u χ.val : ℝ)))
  map_zero' := by
    refine Additive.toMul.injective (MonoidHom.ext fun h => ?_)
    change (homSwapDegree u 0 : ℝ) * h.toAdd = 0
    rw [map_zero, Int.cast_zero, zero_mul]
  map_add' χ χ' := by
    refine Additive.toMul.injective (MonoidHom.ext fun h => ?_)
    change (homSwapDegree u (χ.val + χ'.val) : ℝ) * h.toAdd =
      homSwapDegree u χ.val * h.toAdd + homSwapDegree u χ'.val * h.toAdd
    rw [map_add, Int.cast_add, add_mul]

local instance : MeasurableSpace (Multiplicative ℝ) := inferInstanceAs (MeasurableSpace ℝ)

/-- Period data with one real adelic coordinate, indexed by the two points. The character coordinate
is −u·log at the point u. -/
noncomputable def homSwapPeriod : HomPeriodModel (fun (u : ℤˣ) (_ : Multiplicative ℝ) => u)
    (fun (u : ℤˣ) (g : Multiplicative ℝ) (_ : Unit) => -((u : ℤ) : ℝ) * g.toAdd) (fun _ => ())
    (fun _ => Multiplicative ℝ) (fun _ => Unit) where
  ι _ := MonoidHom.id _
  L u := MonoidHom.mk' (fun h => Multiplicative.ofAdd fun _ => ((u : ℤ) : ℝ) * h.toAdd)
    fun h h' => Multiplicative.toAdd.injective (funext fun _ => mul_add _ _ _)
  q _ _ := ()
  s _ _ := 1
  T _ _ := MeasurableEquiv.refl _
  π _ := Measure.dirac ()
  fiber _ g g' := ⟨fun _ => ⟨g' * g⁻¹, inv_mul_cancel_right g' g⟩, fun _ => rfl⟩
  shift u k g := funext fun _ => by
    change -((u : ℤ) : ℝ) * (k.toAdd + g.toAdd) = -((u : ℤ) : ℝ) * g.toAdd - ((u : ℤ) : ℝ) * k.toAdd
    ring
  right_inverse _ _ := rfl
  translate _ _ _ := rfl
  probability _ := inferInstance
  invariant _ _ := MeasurePreserving.id _
  measurable_section _ := measurable_const
  descend _ _ _ _ _ := rfl

/-- The adelic frames (t, u), with −log‖(t, u)‖ = −t. -/
noncomputable def homSwapFrames : HomAdelicFrames homSwapPeriod.ι homSwapEval
    (MonoidHom.id (Multiplicative ℝ)) homSwapRational
    (fun (u : ℤˣ) (g : Multiplicative ℝ) (_ : Unit) => -((u : ℤ) : ℝ) * g.toAdd)
    (fun _ => ℝ × ℤˣ) where
  mt _ e (g : Multiplicative ℝ) := (e.1 + ((e.2 : ℤ) : ℝ) * g.toAdd, e.2)
  sc _ (a : Multiplicative ℝ) e := (a.toAdd + e.1, e.2)
  N _ e := -e.1
  fr u _ := (0, u)
  mul _ e (g : Multiplicative ℝ) (g' : Multiplicative ℝ) := Prod.ext (by
    change e.1 + _ * (g.toAdd + g'.toAdd) = e.1 + _ * g.toAdd + _ * g'.toAdd
    ring) rfl
  linear _ _ _ _ := Prod.ext (add_assoc _ _ _) rfl
  norm _ (a : Multiplicative ℝ) e := by
    change -(a.toAdd + e.1) = -e.1 - a.toAdd
    ring
  height u (g : Multiplicative ℝ) _ := by
    change -((u : ℤ) : ℝ) * g.toAdd = -(0 + ((u : ℤ) : ℝ) * g.toAdd)
    ring
  frame u _ (h : Multiplicative ℝ) := Prod.ext (by
    change 0 + ((u : ℤ) : ℝ) * h.toAdd =
      (homSwapDegree u (homSwapChar u u) : ℝ) * h.toAdd + 0
    rw [hom_swap_degree_char, zero_add, add_zero]) rfl

/-- **The bridge in the model.** All hypotheses of `hom_stabilizer_character_measure` hold. At the
point u = ±1 the basis character is x^u, so the basis at −1 is the inverse of the one at 1, and the
measure dual to the character lattice is Lebesgue measure in both. -/
theorem hom_measure_model_example (u : ℤˣ) :
    ∃ b : Basis Unit ℤ (HomRatChar hom_swap_regular (homStab hom_swap_space u)),
      (∀ g, (b ()).val.hom g = g.val.x ^ (u : ℤ)) ∧
      (∀ h, (homLog (homSwapEval u) (MonoidHom.id _) h).toAdd (b ()) = ((u : ℤ) : ℝ) * h.toAdd) ∧
      ∀ μ, HomDualMeasure Unit μ → μ.map (homDualCoord b) = volume := by
  obtain ⟨b, hb, hL, -, hμ⟩ := hom_stabilizer_character_measure (D := homSwapPeriod)
    (pz := fun u => u) (c := homSwapRational) hom_swap_sequence hom_swap_torsion
    (fun _ χ χ' h => by
      have h1 : χ' = χ := hom_char_ext fun g => Units.ext (h g g rfl)
      rw [h1]
      rfl)
    hom_swap_basis (fun _ => hom_swap_bundle)
    (fun _ χ h => by
      have h1 : χ = homSwapChar 1 1 :=
        (homSwapDegree 1).injective (h.trans (hom_swap_degree_char 1 1).symm)
      rw [h1]
      exact hom_swap_fiber 1)
    (fun _ _ => rfl) (fun u _ => hom_swap_fiber u) homSwapFrames u
  refine ⟨b, fun g => by rw [hb]; rfl, fun h => ?_, hμ⟩
  exact (congrFun (hL h) ()).symm

end Model

end Manin
