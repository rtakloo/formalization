import Manin.HomBrauerBridge
import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.Topology.LocallyConstant.Algebra

/-! Lemma 13.3: rational orbits, their weights, and the Brauer sum.

Points over an algebraic closure form a set `X` with a transitive action of a group `G`. A Galois
group `S` acts on both. Rational points and rational group elements are the fixed ones. The first
cohomology of a stabilizer is defined by locally constant cocycles. Rational orbits are classified
by this cohomology, and (13.6) is derived from four inputs on cohomology and integral points:
the Hasse principle for `G`, exactness of localization and the pairing for the stabilizer of the
base point, the mass formula, and transitivity on integral points at almost all places.
These inputs are hypotheses. The file does not prove them for algebraic groups, and does not
identify the pairing with the Brauer evaluation. Actions are on the left; the right action of
the paper is z · g = g⁻¹ • z. -/

namespace Manin

open Filter MeasureTheory Set

/-! ### First cohomology with values in a subgroup -/

section Cohomology

variable {S G X : Type*} [Group S] [TopologicalSpace S] [Group G] [MulDistribMulAction S G]

/-- Locally constant cocycles of `S` in `G` with values in `K`. -/
def homCocycles (S : Type*) {G : Type*} [Group S] [TopologicalSpace S] [Group G]
    [MulDistribMulAction S G] (K : Subgroup G) : Set (S → G) :=
  {c | IsLocallyConstant c ∧ (∀ s t, c (s * t) = c s * s • c t) ∧ ∀ s, c s ∈ K}

/-- Two cocycles are equivalent when they differ by an element of `K`. -/
def homCohomologous (S : Type*) {G : Type*} [Group S] [TopologicalSpace S] [Group G]
    [MulDistribMulAction S G] (K : Subgroup G) : Setoid (homCocycles S K) where
  r c d := ∃ h ∈ K, ∀ s, d.1 s = h⁻¹ * c.1 s * s • h
  iseqv :=
    { refl := fun c => ⟨1, K.one_mem, fun s => by simp⟩
      symm := by
        rintro c d ⟨h, hK, hd⟩
        refine ⟨h⁻¹, K.inv_mem hK, fun s => ?_⟩
        rw [hd, smul_inv']
        group
      trans := by
        rintro c d e ⟨h, hK, hd⟩ ⟨k, kK, he⟩
        refine ⟨h * k, K.mul_mem hK kK, fun s => ?_⟩
        rw [he, hd, smul_mul']
        group }

/-- The pointed set H¹(S, K). -/
def HomH1 (S : Type*) {G : Type*} [Group S] [TopologicalSpace S] [Group G]
    [MulDistribMulAction S G] (K : Subgroup G) : Type _ :=
  Quotient (homCohomologous S K)

/-- The trivial class. -/
def homTrivial (S : Type*) {G : Type*} [Group S] [TopologicalSpace S] [Group G]
    [MulDistribMulAction S G] (K : Subgroup G) : HomH1 S K :=
  Quotient.mk (homCohomologous S K)
    ⟨fun _ => 1, IsLocallyConstant.const 1, fun s t => by simp, fun _ => K.one_mem⟩

/-- A homogeneous space over an algebraic closure with compatible Galois actions. -/
structure HomGalois (S G X : Type*) [Group S] [TopologicalSpace S] [Group G]
    [MulDistribMulAction S G] [MulAction S X] [MulAction G X] : Prop where
  compat : ∀ (s : S) (g : G) (x : X), s • (g • x) = (s • g) • (s • x)
  smooth : ∀ g : G, IsLocallyConstant fun s : S => s • g
  transitive : ∀ x y : X, ∃ g : G, g • x = y

variable [MulAction S X] [MulAction G X]

/-- Two rational points in one orbit of the rational group. -/
def homRationalOrbit (S G X : Type*) [Group S] [Group G] [MulDistribMulAction S G] [MulAction S X]
    [MulAction G X] : Setoid (MulAction.fixedPoints S X) where
  r y z := ∃ g : G, (∀ s : S, s • g = g) ∧ g • (y : X) = z
  iseqv :=
    { refl := fun y => ⟨1, fun s => smul_one s, one_smul _ _⟩
      symm := by
        rintro y z ⟨g, hg, hz⟩
        exact ⟨g⁻¹, fun s => by rw [smul_inv', hg], by rw [← hz, inv_smul_smul]⟩
      trans := by
        rintro y z w ⟨g, hg, hz⟩ ⟨k, hk, hw⟩
        exact ⟨k * g, fun s => by rw [smul_mul', hg, hk], by rw [mul_smul, hz, hw]⟩ }

/-- The transporter cocycle of a rational point `g • x`. -/
def homTransporter (h : HomGalois S G X) (x : MulAction.fixedPoints S X) (g : G)
    (hg : g • (x : X) ∈ MulAction.fixedPoints S X) :
    homCocycles S (MulAction.stabilizer G (x : X)) :=
  ⟨fun s => g⁻¹ * s • g, by
    refine ⟨(IsLocallyConstant.const g⁻¹).mul (h.smooth g), fun s t => ?_, fun s => ?_⟩
    · change g⁻¹ * (s * t) • g = g⁻¹ * s • g * s • (g⁻¹ * t • g)
      rw [smul_mul', smul_inv', mul_smul]
      group
    · have h1 : (s • g) • (x : X) = g • (x : X) := by
        have := h.compat s g x
        rwa [hg s, x.2 s, eq_comm] at this
      rw [MulAction.mem_stabilizer_iff, mul_smul, h1, inv_smul_smul]⟩

/-- The class of a rational point `y` in H¹ of the stabilizer of the rational point `x`. -/
noncomputable def homClass (h : HomGalois S G X) (x y : MulAction.fixedPoints S X) :
    HomH1 S (MulAction.stabilizer G (x : X)) :=
  Quotient.mk (homCohomologous S _) (homTransporter h x (h.transitive x y).choose
    (by rw [(h.transitive x y).choose_spec]; exact y.2))

/-- The class does not depend on the geometric transporter. -/
theorem hom_class_eq (h : HomGalois S G X) (x y : MulAction.fixedPoints S X) {g : G}
    (hg : g • (x : X) = y) :
    homClass h x y = Quotient.mk (homCohomologous S _)
      (homTransporter h x g (by rw [hg]; exact y.2)) := by
  have hc := (h.transitive x y).choose_spec
  set k := (h.transitive x y).choose
  refine Quotient.sound ⟨k⁻¹ * g, ?_, fun s => ?_⟩
  · rw [MulAction.mem_stabilizer_iff, mul_smul, hg, ← hc, inv_smul_smul]
  · change g⁻¹ * s • g = (k⁻¹ * g)⁻¹ * (k⁻¹ * s • k) * s • (k⁻¹ * g)
    rw [smul_mul', smul_inv']
    group

/-- Rational points have the same class exactly when they lie in one rational orbit. -/
theorem hom_class_iff (h : HomGalois S G X) (x y z : MulAction.fixedPoints S X) :
    homClass h x y = homClass h x z ↔ (homRationalOrbit S G X).r y z := by
  obtain ⟨g, hg⟩ := h.transitive x y
  obtain ⟨k, hk⟩ := h.transitive x z
  constructor
  · intro he
    rw [hom_class_eq h x y hg, hom_class_eq h x z hk] at he
    obtain ⟨a, ha, hs⟩ := Quotient.exact he
    refine ⟨k * a⁻¹ * g⁻¹, fun s => ?_, ?_⟩
    · have h1 : k⁻¹ * s • k = a⁻¹ * (g⁻¹ * s • g) * s • a := hs s
      have h2 : s • k = k * (a⁻¹ * (g⁻¹ * s • g) * s • a) := by rw [← h1]; group
      rw [smul_mul', smul_mul', smul_inv', smul_inv', h2]
      group
    · rw [← hg, mul_smul, inv_smul_smul, mul_smul,
        MulAction.mem_stabilizer_iff.mp (Subgroup.inv_mem _ ha), hk]
  · rintro ⟨a, ha, hz⟩
    rw [hom_class_eq h x y hg, hom_class_eq h x z (g := a * g) (by rw [mul_smul, hg, hz])]
    congr 1
    apply Subtype.ext
    funext s
    change g⁻¹ * s • g = (a * g)⁻¹ * s • (a * g)
    rw [smul_mul', ha]
    group

/-- The base point has trivial class. -/
theorem hom_class_self (h : HomGalois S G X) (x : MulAction.fixedPoints S X) :
    homClass h x x = homTrivial S _ := by
  rw [hom_class_eq h x x (one_smul G (x : X))]
  refine Quotient.sound ⟨1, Subgroup.one_mem _, fun s => ?_⟩
  change (1 : G) = 1⁻¹ * (1⁻¹ * s • (1 : G)) * s • (1 : G)
  simp

/-- A cocycle in the stabilizer which is a coboundary in `G` is the class of a rational point. -/
theorem hom_class_surjective (h : HomGalois S G X) (x : MulAction.fixedPoints S X)
    (c : homCocycles S (MulAction.stabilizer G (x : X))) {g : G} (hg : ∀ s, c.1 s = g⁻¹ * s • g) :
    ∃ y, homClass h x y = Quotient.mk (homCohomologous S _) c := by
  have hy : g • (x : X) ∈ MulAction.fixedPoints S X := by
    intro s
    have h1 : s • g = g * c.1 s := by rw [hg]; group
    rw [h.compat, x.2 s, h1, mul_smul, MulAction.mem_stabilizer_iff.mp (c.2.2.2 s)]
  refine ⟨⟨g • (x : X), hy⟩, ?_⟩
  rw [hom_class_eq h x ⟨g • (x : X), hy⟩ rfl]
  congr 1
  exact Subtype.ext (funext fun s => (hg s).symm)

end Cohomology

/-! ### Localization -/

section Localization

variable {V S G X : Type*} {S' G' X' : V → Type*}
  [Group S] [TopologicalSpace S] [Group G] [MulDistribMulAction S G] [MulAction S X] [MulAction G X]
  [∀ v, Group (S' v)] [∀ v, TopologicalSpace (S' v)] [∀ v, Group (G' v)]
  [∀ v, MulDistribMulAction (S' v) (G' v)] [∀ v, MulAction (S' v) (X' v)]
  [∀ v, MulAction (G' v) (X' v)]

/-- A homogeneous space over a global field and its localizations. The maps are restriction to a
decomposition group and inclusion of an algebraic closure in a local one. -/
structure HomPlaces (r : ∀ v, S' v →* S) (f : ∀ v, G →* G' v) (q : ∀ v, X → X' v) : Prop where
  global : HomGalois S G X
  localSpace : ∀ v, HomGalois (S' v) (G' v) (X' v)
  continuous : ∀ v, Continuous (r v)
  group : ∀ v s g, f v (r v s • g) = s • f v g
  space : ∀ v s x, q v (r v s • x) = s • q v x
  action : ∀ v g x, q v (g • x) = f v g • q v x

variable {r : ∀ v, S' v →* S} {f : ∀ v, G →* G' v} {q : ∀ v, X → X' v}

/-- A rational point at the place `v`. -/
def homLocalPoint (h : HomPlaces r f q) (v : V) (x : MulAction.fixedPoints S X) :
    MulAction.fixedPoints (S' v) (X' v) :=
  ⟨q v x, fun s => by rw [← h.space, x.2]⟩

/-- Localization on H¹ of the stabilizer of a rational point. -/
def homLocalize (h : HomPlaces r f q) (x : MulAction.fixedPoints S X) (v : V) :
    HomH1 S (MulAction.stabilizer G (x : X)) →
      HomH1 (S' v) (MulAction.stabilizer (G' v) (homLocalPoint h v x : X' v)) :=
  Quotient.map' (s₁ := homCohomologous S _) (s₂ := homCohomologous (S' v) _)
    (fun c => ⟨fun s => f v (c.1 (r v s)), by
      refine ⟨(c.2.1.comp_continuous (h.continuous v)).comp (f v), fun s t => ?_, fun s => ?_⟩
      · change f v (c.1 (r v (s * t))) = f v (c.1 (r v s)) * s • f v (c.1 (r v t))
        rw [map_mul, c.2.2.1, map_mul, h.group]
      · rw [MulAction.mem_stabilizer_iff]
        change f v (c.1 (r v s)) • q v x = q v x
        rw [← h.action, MulAction.mem_stabilizer_iff.mp (c.2.2.2 _)]⟩)
    (by
      rintro c d ⟨a, ha, hs⟩
      refine ⟨f v a, ?_, fun s => ?_⟩
      · rw [MulAction.mem_stabilizer_iff]
        change f v a • q v x = q v x
        rw [← h.action, MulAction.mem_stabilizer_iff.mp ha]
      · change f v (d.1 (r v s)) = (f v a)⁻¹ * f v (c.1 (r v s)) * s • f v a
        rw [hs, map_mul, map_mul, map_inv, h.group])

/-- The class of a rational point localizes to the class of its local point. -/
theorem hom_localize_class (h : HomPlaces r f q) (x y : MulAction.fixedPoints S X) (v : V) :
    homLocalize h x v (homClass h.global x y) =
      homClass (h.localSpace v) (homLocalPoint h v x) (homLocalPoint h v y) := by
  obtain ⟨g, hg⟩ := h.global.transitive x y
  have hv : f v g • (homLocalPoint h v x : X' v) = homLocalPoint h v y := by
    change f v g • q v x = q v y
    rw [← h.action, hg]
  rw [hom_class_eq h.global x y hg, hom_class_eq (h.localSpace v) _ _ hv]
  change Quotient.mk (homCohomologous (S' v) _) _ = _
  congr 1
  apply Subtype.ext
  funext s
  change f v (g⁻¹ * r v s • g) = (f v g)⁻¹ * s • f v g
  rw [map_mul, map_inv, h.group]

/-- The Hasse principle for `G`: a cocycle which is a coboundary at every place is one. -/
def HomHasse (r : ∀ v, S' v →* S) (f : ∀ v, G →* G' v) : Prop :=
  ∀ c ∈ homCocycles S (⊤ : Subgroup G),
    (∀ v, ∃ g : G' v, ∀ s, f v (c (r v s)) = g⁻¹ * s • g) → ∃ g : G, ∀ s, c s = g⁻¹ * s • g

/-- The kernel of localization on H¹ of the stabilizer of a rational point, ker¹(F, G_z). -/
def homKernel (h : HomPlaces r f q) (x : MulAction.fixedPoints S X) :
    Set (HomH1 S (MulAction.stabilizer G (x : X))) :=
  {a | ∀ v, homLocalize h x v a = homTrivial (S' v) _}

/-- Under the Hasse principle, a class which at every place is the class of a local point is the
class of a rational point. -/
theorem hom_class_global (h : HomPlaces r f q) (hH : HomHasse r f)
    (x : MulAction.fixedPoints S X) (a : HomH1 S (MulAction.stabilizer G (x : X)))
    (y : ∀ v, MulAction.fixedPoints (S' v) (X' v))
    (ha : ∀ v, homLocalize h x v a = homClass (h.localSpace v) (homLocalPoint h v x) (y v)) :
    ∃ z, homClass h.global x z = a := by
  induction a using Quotient.inductionOn with
  | h c =>
    have hloc : ∀ v, ∃ g : G' v, ∀ s, f v (c.1 (r v s)) = g⁻¹ * s • g := by
      intro v
      obtain ⟨g, hg⟩ := (h.localSpace v).transitive (homLocalPoint h v x) (y v)
      have h1 := ha v
      rw [hom_class_eq (h.localSpace v) _ _ hg] at h1
      obtain ⟨k, -, hk⟩ := Quotient.exact h1.symm
      refine ⟨g * k, fun s => ?_⟩
      have h2 : f v (c.1 (r v s)) = k⁻¹ * (g⁻¹ * s • g) * s • k := hk s
      rw [h2, smul_mul']
      group
    obtain ⟨g, hg⟩ := hH c.1 ⟨c.2.1, c.2.2.1, fun _ => Subgroup.mem_top _⟩ hloc
    exact hom_class_surjective h.global x c hg

/-- Rational points which lie in the orbit of `x` at every place. -/
def homNear (h : HomPlaces r f q) (x : MulAction.fixedPoints S X) :
    Set (Quotient (homRationalOrbit S G X)) :=
  {w | ∃ y, Quotient.mk _ y = w ∧
    ∀ v, (homRationalOrbit (S' v) (G' v) (X' v)).r (homLocalPoint h v x) (homLocalPoint h v y)}

/-- Step 2 of the proof: the rational orbits which are everywhere locally in the orbit of `x` are
parametrized by ker¹(F, G_x). -/
theorem hom_near_equiv (h : HomPlaces r f q) (hH : HomHasse r f)
    (x : MulAction.fixedPoints S X) : Nonempty (homNear h x ≃ homKernel h x) := by
  let F : Quotient (homRationalOrbit S G X) → HomH1 S (MulAction.stabilizer G (x : X)) :=
    Quotient.lift (homClass h.global x) fun y z hyz => (hom_class_iff h.global x y z).mpr hyz
  have hF : Function.Injective F := by
    intro a b
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact fun hab => Quotient.sound ((hom_class_iff h.global x _ _).mp hab)
  have himg : F '' homNear h x = homKernel h x := by
    ext a
    constructor
    · rintro ⟨_, ⟨y, rfl, hy⟩, rfl⟩ v
      change homLocalize h x v (homClass h.global x y) = _
      rw [hom_localize_class, ← hom_class_self (h.localSpace v)]
      exact ((hom_class_iff (h.localSpace v) _ _ _).mpr (hy v)).symm
    · intro ha
      obtain ⟨y, hy⟩ := hom_class_global h hH x a (fun v => homLocalPoint h v x) fun v => by
        rw [hom_class_self, ha v]
      refine ⟨Quotient.mk _ y, ⟨y, rfl, fun v => ?_⟩, hy⟩
      rw [← hom_class_iff (h.localSpace v) (homLocalPoint h v x), hom_class_self,
        ← hom_localize_class, hy, ha v]
  exact ⟨(Equiv.Set.image F _ hF).trans (Equiv.setCongr himg)⟩

/-! ### Adelic points and adelic orbits -/

/-- Integral points `M v` of the space and integral elements `C v` of the group at each place. The
last property is Lang's theorem with smooth lifting, for a connected stabilizer. -/
structure HomIntegral (h : HomPlaces r f q) (M : ∀ v, Set (MulAction.fixedPoints (S' v) (X' v)))
    (C : ∀ v, Subgroup (G' v)) : Prop where
  rational : ∀ z, ∀ᶠ v in cofinite, homLocalPoint h v z ∈ M v
  fixed : ∀ v, ∀ g ∈ C v, ∀ s : S' v, s • g = g
  transitive : ∀ᶠ v in cofinite, ∀ y ∈ M v, ∀ z ∈ M v, ∃ g ∈ C v, g • (y : X' v) = z

/-- Adelic points: families of local points which are integral at almost all places. -/
def HomAdelic (M : ∀ v, Set (MulAction.fixedPoints (S' v) (X' v))) : Type _ :=
  {y : ∀ v, MulAction.fixedPoints (S' v) (X' v) // ∀ᶠ v in cofinite, y v ∈ M v}

variable {M : ∀ v, Set (MulAction.fixedPoints (S' v) (X' v))} {C : ∀ v, Subgroup (G' v)}

/-- The orbit Ω_z of a rational point under the adelic group. -/
def homAdelicOrbit (h : HomPlaces r f q) (M : ∀ v, Set (MulAction.fixedPoints (S' v) (X' v)))
    (C : ∀ v, Subgroup (G' v)) (z : MulAction.fixedPoints S X) : Set (HomAdelic M) :=
  {y | ∃ g : ∀ v, G' v, (∀ v, ∀ s : S' v, s • g v = g v) ∧ (∀ᶠ v in cofinite, g v ∈ C v) ∧
    ∀ v, g v • (homLocalPoint h v z : X' v) = y.1 v}

/-- An adelic point is in the adelic orbit exactly when it is in the local orbit at every place. -/
theorem hom_adelic_iff (h : HomPlaces r f q) (hM : HomIntegral h M C)
    (z : MulAction.fixedPoints S X) (y : HomAdelic M) :
    y ∈ homAdelicOrbit h M C z ↔
      ∀ v, (homRationalOrbit (S' v) (G' v) (X' v)).r (homLocalPoint h v z) (y.1 v) := by
  classical
  constructor
  · rintro ⟨g, hg, -, hy⟩ v
    exact ⟨g v, hg v, hy v⟩
  · intro hy
    have hc : ∀ v, ∃ g : G' v, (∀ s : S' v, s • g = g) ∧ g • q v z = (y.1 v : X' v) ∧
        ((∃ k ∈ C v, k • q v z = (y.1 v : X' v)) → g ∈ C v) := by
      intro v
      by_cases hk : ∃ k ∈ C v, k • q v z = (y.1 v : X' v)
      · obtain ⟨k, hkC, hkz⟩ := hk
        exact ⟨k, hM.fixed v k hkC, hkz, fun _ => hkC⟩
      · obtain ⟨g, hg, hgz⟩ := hy v
        exact ⟨g, hg, hgz, fun h => absurd h hk⟩
    choose g hg hgz hgC using hc
    refine ⟨g, hg, ?_, hgz⟩
    filter_upwards [hM.rational z, hM.transitive, y.2] with v h1 h2 h3
    exact hgC v (h2 _ h1 _ h3)

/-- Rational points in one rational orbit have the same adelic orbit. -/
theorem hom_adelic_congr (h : HomPlaces r f q) (hM : HomIntegral h M C)
    {z w : MulAction.fixedPoints S X} (hzw : (homRationalOrbit S G X).r z w) :
    homAdelicOrbit h M C z = homAdelicOrbit h M C w := by
  have hl (v : V) :
      (homRationalOrbit (S' v) (G' v) (X' v)).r (homLocalPoint h v z) (homLocalPoint h v w) := by
    rw [← hom_class_iff (h.localSpace v) (homLocalPoint h v z), ← hom_localize_class,
      ← hom_localize_class, (hom_class_iff h.global z z w).mpr hzw]
  ext y
  rw [hom_adelic_iff h hM, hom_adelic_iff h hM]
  exact forall_congr' fun v => ⟨fun hy => Setoid.trans' _ (Setoid.symm' _ (hl v)) hy,
    fun hy => Setoid.trans' _ (hl v) hy⟩

/-- The adelic orbit of a rational orbit. -/
def homOrbitSet (h : HomPlaces r f q) (hM : HomIntegral h M C)
    (w : Quotient (homRationalOrbit S G X)) : Set (HomAdelic M) :=
  Quotient.lift (homAdelicOrbit h M C) (fun _ _ hzw => hom_adelic_congr h hM hzw) w

/-- The rational orbits whose adelic orbit contains a given point of Ω_z are those in Ω_z. -/
theorem hom_orbit_near (h : HomPlaces r f q) (hM : HomIntegral h M C)
    {z : MulAction.fixedPoints S X} {y : HomAdelic M} (hy : y ∈ homAdelicOrbit h M C z) :
    {w | y ∈ homOrbitSet h hM w} = homNear h z := by
  rw [hom_adelic_iff h hM] at hy
  ext w
  induction w using Quotient.inductionOn with
  | h w =>
    change y ∈ homAdelicOrbit h M C w ↔ _
    rw [hom_adelic_iff h hM]
    constructor
    · exact fun hw => ⟨w, rfl, fun v => Setoid.trans' _ (hy v) (Setoid.symm' _ (hw v))⟩
    · rintro ⟨x, hx, hzx⟩ v
      have hxw := (hom_class_iff h.global z x w).mpr (Quotient.exact hx)
      have hl : (homRationalOrbit (S' v) (G' v) (X' v)).r (homLocalPoint h v x)
          (homLocalPoint h v w) := by
        rw [← hom_class_iff (h.localSpace v) (homLocalPoint h v z), ← hom_localize_class,
          ← hom_localize_class, hxw]
      exact Setoid.trans' _ (Setoid.symm' _ (Setoid.trans' _ (hzx v) hl)) (hy v)

/-! ### The pairing and the orbit formula -/

variable {B : Type*} [AddCommGroup B]

/-- Local pairings of a group `B` with the local H¹ of the stabilizer of the base point. In the
application `B` is Pic(H). The last property says that a family of local classes, trivial at almost
all places, comes from a global class exactly when its total pairing with `B` is trivial. It
concerns cohomology only, and mentions neither orbits nor Tamagawa numbers. -/
structure HomPairing (h : HomPlaces r f q) (o : MulAction.fixedPoints S X)
    (pair : ∀ v, B → HomH1 (S' v) (MulAction.stabilizer (G' v) (homLocalPoint h v o : X' v)) → ℂ) :
    Prop where
  zero : ∀ v a, pair v 0 a = 1
  add : ∀ v b c a, pair v (b + c) a = pair v b a * pair v c a
  trivial : ∀ v b, pair v b (homTrivial (S' v) _) = 1
  exact : ∀ a : (∀ v, HomH1 (S' v) (MulAction.stabilizer (G' v) (homLocalPoint h v o : X' v))),
    (∀ᶠ v in cofinite, a v = homTrivial (S' v) _) →
      ((∀ b, ∏ᶠ v, pair v b (a v) = 1) ↔ ∃ c, ∀ v, homLocalize h o v c = a v)

/-- The evaluation e_b as the product over all places of the local pairings of `b` with the
transporter class from the base point. -/
noncomputable def homEval (h : HomPlaces r f q) (o : MulAction.fixedPoints S X)
    (pair : ∀ v, B → HomH1 (S' v) (MulAction.stabilizer (G' v) (homLocalPoint h v o : X' v)) → ℂ)
    (b : B) (y : HomAdelic M) : ℂ :=
  ∏ᶠ v, pair v b (homClass (h.localSpace v) (homLocalPoint h v o) (y.1 v))

variable {o : MulAction.fixedPoints S X}

/-- An adelic point has trivial transporter class at almost all places. -/
theorem hom_adelic_trivial (h : HomPlaces r f q) (hM : HomIntegral h M C) (y : HomAdelic M) :
    ∀ᶠ v in cofinite, homClass (h.localSpace v) (homLocalPoint h v o) (y.1 v) =
      homTrivial (S' v) _ := by
  filter_upwards [hM.rational o, hM.transitive, y.2] with v h1 h2 h3
  obtain ⟨g, hg, hgy⟩ := h2 _ h1 _ h3
  rw [← hom_class_self (h.localSpace v)]
  exact ((hom_class_iff (h.localSpace v) _ _ _).mpr ⟨g, hM.fixed v g hg, hgy⟩).symm

/-- The evaluations are characters of `B` at each adelic point. -/
theorem hom_eval_character (h : HomPlaces r f q) (hM : HomIntegral h M C)
    {pair : ∀ v, B → HomH1 (S' v) (MulAction.stabilizer (G' v) (homLocalPoint h v o : X' v)) → ℂ}
    (hP : HomPairing h o pair) (y : HomAdelic M) : homEval h o pair 0 y = 1 ∧
      ∀ b c, homEval h o pair (b + c) y = homEval h o pair b y * homEval h o pair c y := by
  have hfin (b : B) : (Function.mulSupport fun v =>
      pair v b (homClass (h.localSpace v) (homLocalPoint h v o) (y.1 v))).Finite := by
    refine (hom_adelic_trivial (o := o) h hM y).subset fun v hv ht => hv ?_
    change pair v b _ = 1
    rw [ht, hP.trivial]
  constructor
  · simp [homEval, hP.zero]
  · intro b c
    unfold homEval
    rw [← finprod_mul_distrib (hfin b) (hfin c)]
    exact finprod_congr fun v => hP.add v b c _

/-- Step 1 of the proof: an adelic point is orthogonal to `B` exactly when it lies in the adelic
orbit of a rational point. -/
theorem hom_orbit_support (h : HomPlaces r f q) (hH : HomHasse r f) (hM : HomIntegral h M C)
    {pair : ∀ v, B → HomH1 (S' v) (MulAction.stabilizer (G' v) (homLocalPoint h v o : X' v)) → ℂ}
    (hP : HomPairing h o pair) (y : HomAdelic M) :
    y ∈ brauerSet (homEval h o pair) ↔ ∃ z, y ∈ homAdelicOrbit h M C z := by
  have he := hP.exact _ (hom_adelic_trivial (o := o) h hM y)
  constructor
  · intro hy
    obtain ⟨c, hc⟩ := he.mp hy
    obtain ⟨z, hz⟩ := hom_class_global h hH o c y.1 hc
    refine ⟨z, (hom_adelic_iff h hM z y).mpr fun v => ?_⟩
    rw [← hom_class_iff (h.localSpace v) (homLocalPoint h v o), ← hom_localize_class, hz, hc v]
  · rintro ⟨z, hz⟩
    refine he.mpr ⟨homClass h.global o z, fun v => ?_⟩
    rw [hom_localize_class]
    exact (hom_class_iff (h.localSpace v) _ _ _).mpr ((hom_adelic_iff h hM z y).mp hz v)

/-- The mass formula (13.7): the weight of a rational orbit times the order of ker¹(F, G_z) is the
order of `B`. Here `Nat.card` is zero for an infinite set. -/
def HomMass [Fintype B] (h : HomPlaces r f q) (τ : Quotient (homRationalOrbit S G X) → ℝ) : Prop :=
  ∀ z : MulAction.fixedPoints S X,
    τ (Quotient.mk _ z) * Nat.card (homKernel h z) = Fintype.card B

/-- The multiplicity: only finitely many rational orbits lie in Ω_z, each of them has the same
weight, and their number times this weight is the order of `B`. -/
theorem hom_orbit_multiplicity_eq [Fintype B] (h : HomPlaces r f q) (hH : HomHasse r f)
    (hM : HomIntegral h M C) {τ : Quotient (homRationalOrbit S G X) → ℝ}
    (hm : HomMass (B := B) h τ) {z : MulAction.fixedPoints S X} {y : HomAdelic M}
    (hy : y ∈ homAdelicOrbit h M C z) :
    {w | y ∈ homOrbitSet h hM w}.Finite ∧ ∀ w, y ∈ homOrbitSet h hM w →
      τ w * Nat.card {w | y ∈ homOrbitSet h hM w} = Fintype.card B := by
  have hw : ∀ w, y ∈ homOrbitSet h hM w →
      τ w * Nat.card {w | y ∈ homOrbitSet h hM w} = Fintype.card B := by
    intro w
    induction w using Quotient.inductionOn with
    | h x =>
      intro hx
      obtain ⟨e⟩ := hom_near_equiv h hH x
      rw [hom_orbit_near h hM hx, Nat.card_congr e]
      exact hm x
  refine ⟨?_, hw⟩
  by_contra hinf
  have h0 : Nat.card {w | y ∈ homOrbitSet h hM w} = 0 :=
    Nat.card_eq_zero.mpr (Or.inr (Set.infinite_coe_iff.mpr hinf))
  have h1 := hw (Quotient.mk _ z) hy
  rw [h0, Nat.cast_zero, mul_zero] at h1
  exact (brauer_card_pos B).ne h1

/-- The orbit weights are positive, by the mass formula. -/
theorem hom_orbit_weight_pos [Fintype B] (h : HomPlaces r f q)
    {τ : Quotient (homRationalOrbit S G X) → ℝ} (hm : HomMass (B := B) h τ)
    (w : Quotient (homRationalOrbit S G X)) : 0 < τ w := by
  induction w using Quotient.inductionOn with
  | h z =>
    have h1 := hm z
    have h2 := brauer_card_pos B
    rw [← h1] at h2
    exact pos_of_mul_pos_left h2 (Nat.cast_nonneg _)

/-- The form of (13.6): the sum over rational orbits of the weight times the indicator of the
adelic orbit is the sum of the evaluations, with coefficient one on each element of `B`. -/
theorem hom_orbit_fourier [Fintype B] (h : HomPlaces r f q) (hH : HomHasse r f)
    (hM : HomIntegral h M C)
    {pair : ∀ v, B → HomH1 (S' v) (MulAction.stabilizer (G' v) (homLocalPoint h v o : X' v)) → ℂ}
    (hP : HomPairing h o pair) {τ : Quotient (homRationalOrbit S G X) → ℝ}
    (hm : HomMass (B := B) h τ) (y : HomAdelic M) :
    HasSum (fun w => (homOrbitSet h hM w).indicator (fun _ => (τ w : ℂ)) y)
      (∑ b, homEval h o pair b y) := by
  classical
  rw [sum_brauer_eval (ev := homEval h o pair) (fun a => (hom_eval_character h hM hP a).1)
    (fun c d a => (hom_eval_character h hM hP a).2 c d)]
  by_cases hy : y ∈ brauerSet (homEval h o pair)
  · obtain ⟨z, hz⟩ := (hom_orbit_support h hH hM hP y).mp hy
    obtain ⟨hfin, hw⟩ := hom_orbit_multiplicity_eq h hH hM hm hz
    have hs : ∑ w ∈ hfin.toFinset, (homOrbitSet h hM w).indicator (fun _ => (τ w : ℂ)) y =
        Fintype.card B := by
      have hn : (hfin.toFinset.card : ℝ) ≠ 0 := by
        intro h0
        have h1 := hw (Quotient.mk _ z) hz
        rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin, h0, mul_zero] at h1
        exact (brauer_card_pos B).ne h1
      have hr : ∀ w ∈ hfin.toFinset, (homOrbitSet h hM w).indicator (fun _ => (τ w : ℂ)) y =
          (((Fintype.card B : ℝ) / hfin.toFinset.card : ℝ) : ℂ) := by
        intro w hwy
        have hwy : y ∈ homOrbitSet h hM w := by simpa using hwy
        rw [indicator_of_mem hwy]
        congr 1
        rw [eq_div_iff hn, ← hw w hwy, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
      rw [Finset.sum_congr rfl hr, Finset.sum_const, nsmul_eq_mul]
      have hn' : ((hfin.toFinset.card : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
      push_cast at hn' ⊢
      field_simp
    rw [indicator_of_mem hy, ← hs]
    exact hasSum_sum_of_ne_finset_zero fun w hw' =>
      indicator_of_not_mem (by simpa using hw') _
  · rw [indicator_of_not_mem hy]
    have h0 (w : Quotient (homRationalOrbit S G X)) :
        (homOrbitSet h hM w).indicator (fun _ => (τ w : ℂ)) y = 0 := by
      refine indicator_of_not_mem (fun hw => hy ?_) _
      induction w using Quotient.inductionOn with
      | h z => exact (hom_orbit_support h hH hM hP y).mpr ⟨z, hw⟩
    simpa only [h0] using (hasSum_zero : HasSum (fun _ : Quotient (homRationalOrbit S G X) =>
      (0 : ℂ)) 0)

/-- The orbit formula integrated against an integrable function. This is `hom_brauer_orbit_sum`
with its orbit identity and the sign of the weights proved instead of assumed. -/
theorem hom_orbit_fourier_integral {A BX : Type*} [Fintype B] [AddCommGroup BX]
    [TopologicalSpace A] [MeasurableSpace (HomAdelic M)]
    [Countable (Quotient (homRationalOrbit S G X))]
    (h : HomPlaces r f q) (hH : HomHasse r f) (hM : HomIntegral h M C)
    {pair : ∀ v, B → HomH1 (S' v) (MulAction.stabilizer (G' v) (homLocalPoint h v o : X' v)) → ℂ}
    (hP : HomPairing h o pair) {τ : Quotient (homRationalOrbit S G X) → ℝ}
    (hm : HomMass (B := B) h τ) {evX : BX → A → ℂ} {ξ : HomAdelic M → A} {j : BX →+ B}
    (hE : HomBrauerBridge (homEval h o pair) evX ξ j) {ν : Measure (HomAdelic M)}
    (hΩ : ∀ w, MeasurableSet (homOrbitSet h hM w)) {φ : HomAdelic M → ℂ} (hφ : Integrable φ ν) :
    HasSum (fun w => (τ w : ℂ) * ∫ y in homOrbitSet h hM w, φ y ∂ν)
      (∑ b, ∫ y, φ y * homEval h o pair b y ∂ν) :=
  hom_brauer_orbit_sum hE (fun w => (hom_orbit_weight_pos h hm w).le) hΩ
    (hom_orbit_fourier h hH hM hP hm) hφ

end Localization

/-! ### An example with two places

The Galois group has order two and swaps the factors of `G` = (ℤ/2)², which acts on `X` = ℤ/2 by
translation by the sum of the coordinates. There are two places with full decomposition group.
Each rational point is its own orbit, with weight two. An adelic point is a pair of points, and
the nontrivial evaluation is -1 exactly when the two points differ. -/

section Example

/-- The Galois group of order two. -/
def HomSwap : Type := Multiplicative (ZMod 2)

/-- The group (ℤ/2)². -/
def HomPlane : Type := Multiplicative (ZMod 2 × ZMod 2)

/-- The space ℤ/2. -/
def HomTwo : Type := ZMod 2

instance : CommGroup HomSwap := inferInstanceAs (CommGroup (Multiplicative (ZMod 2)))
instance : Fintype HomSwap := inferInstanceAs (Fintype (ZMod 2))
instance : DecidableEq HomSwap := inferInstanceAs (DecidableEq (ZMod 2))
instance : TopologicalSpace HomSwap := ⊥
private instance : DiscreteTopology HomSwap := ⟨rfl⟩
instance : CommGroup HomPlane := inferInstanceAs (CommGroup (Multiplicative (ZMod 2 × ZMod 2)))
instance : Fintype HomPlane := inferInstanceAs (Fintype (ZMod 2 × ZMod 2))
instance : DecidableEq HomPlane := inferInstanceAs (DecidableEq (ZMod 2 × ZMod 2))
instance : Fintype HomTwo := inferInstanceAs (Fintype (ZMod 2))
instance : DecidableEq HomTwo := inferInstanceAs (DecidableEq (ZMod 2))

instance : MulDistribMulAction HomSwap HomPlane where
  smul s g := if s = 1 then g else Prod.swap (α := ZMod 2) (β := ZMod 2) g
  one_smul := by decide
  mul_smul := by decide
  smul_mul := by decide
  smul_one := by decide

instance : MulAction HomSwap HomTwo where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance : MulAction HomPlane HomTwo where
  smul g x := (show ZMod 2 × ZMod 2 from g).1 + (show ZMod 2 × ZMod 2 from g).2 +
    (show ZMod 2 from x)
  one_smul := by decide
  mul_smul := by decide

/-- The nontrivial element of the Galois group. -/
def homFlip : HomSwap := (1 : ZMod 2)

theorem hom_example_galois : HomGalois HomSwap HomPlane HomTwo where
  compat := by decide
  smooth _ := IsLocallyConstant.of_discrete _
  transitive := by decide

theorem hom_example_places : HomPlaces (V := Bool) (fun _ => MonoidHom.id HomSwap)
    (fun _ => MonoidHom.id HomPlane) (fun _ => (id : HomTwo → HomTwo)) where
  global := hom_example_galois
  localSpace _ := hom_example_galois
  continuous _ := continuous_id
  group _ _ _ := rfl
  space _ _ _ := rfl
  action _ _ _ := rfl

/-- A point of the example. Every point is rational. -/
def homExamplePoint (x : HomTwo) : MulAction.fixedPoints HomSwap HomTwo := ⟨x, fun _ => rfl⟩

theorem hom_example_stabilizer : ∀ (x : HomTwo) (g : HomPlane), g • x = x →
    ∀ s : HomSwap, s • g = g := by decide

/-- The value of a class at the nontrivial Galois element. -/
def homExampleValue (x : HomTwo) :
    HomH1 HomSwap (MulAction.stabilizer HomPlane x) → HomPlane :=
  Quotient.lift (fun c => c.1 homFlip) (by
    rintro c d ⟨g, hg, hs⟩
    have h1 := hs homFlip
    rw [hom_example_stabilizer x g (MulAction.mem_stabilizer_iff.mp hg)] at h1
    change c.1 homFlip = d.1 homFlip
    rw [h1, mul_comm, mul_inv_cancel_left])

theorem hom_example_value_injective (x : HomTwo) : Function.Injective (homExampleValue x) := by
  intro a b
  induction a using Quotient.inductionOn with
  | h c =>
    induction b using Quotient.inductionOn with
    | h d =>
      intro hcd
      have hcd : c.1 homFlip = d.1 homFlip := hcd
      have h1 (e : homCocycles HomSwap (MulAction.stabilizer HomPlane x)) : e.1 1 = 1 := by
        have := e.2.2.1 1 1
        rw [one_smul, one_mul] at this
        exact (mul_eq_left (a := e.1 1)).mp this.symm
      congr 1
      apply Subtype.ext
      funext s
      have hs : ∀ s : HomSwap, s = 1 ∨ s = homFlip := by decide
      rcases hs s with rfl | rfl
      · rw [h1, h1]
      · exact hcd

theorem hom_example_value_cases (x : HomTwo) (a : HomH1 HomSwap (MulAction.stabilizer HomPlane x)) :
    homExampleValue x a = 1 ∨ homExampleValue x a = ((1, 1) : ZMod 2 × ZMod 2) := by
  induction a using Quotient.inductionOn with
  | h c =>
    have hs : ∀ (x : HomTwo) (g : HomPlane), g • x = x → g = 1 ∨ g = ((1, 1) : ZMod 2 × ZMod 2) := by
      decide
    exact hs x _ (MulAction.mem_stabilizer_iff.mp (c.2.2.2 homFlip))

/-- The sign of a pair in ℤ/2 and the group. -/
noncomputable def homExampleSign (b : ZMod 2) (g : HomPlane) : ℂ :=
  if b = 1 ∧ g ≠ 1 then -1 else 1

theorem hom_example_sign_add (b c : ZMod 2) (g : HomPlane) :
    homExampleSign (b + c) g = homExampleSign b g * homExampleSign c g := by
  have hb : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  unfold homExampleSign
  by_cases hg : g = 1 <;> rcases hb b with rfl | rfl <;> rcases hb c with rfl | rfl <;>
    simp [hg, h2]

/-- The sign pairing at each of the two places. -/
noncomputable def homExamplePair (_ : Bool) (b : ZMod 2)
    (a : HomH1 HomSwap (MulAction.stabilizer HomPlane (homExamplePoint (0 : ZMod 2) : HomTwo))) :
    ℂ :=
  homExampleSign b (homExampleValue _ a)

theorem hom_example_hasse : HomHasse (V := Bool) (fun _ => MonoidHom.id HomSwap)
    (fun _ => MonoidHom.id HomPlane) := fun _ _ h => h true

theorem hom_example_integral : HomIntegral hom_example_places (fun _ => univ) (fun _ => ⊥) where
  rational _ := Eventually.of_forall fun _ => mem_univ _
  fixed _ g hg s := by rw [Subgroup.mem_bot.mp hg, smul_one]
  transitive := by simp [Filter.cofinite_eq_bot]

theorem hom_example_pairing :
    HomPairing hom_example_places (homExamplePoint (0 : ZMod 2)) homExamplePair where
  zero _ _ := by simp [homExamplePair, homExampleSign]
  add _ b c a := hom_example_sign_add b c _
  trivial _ b := by
    have h1 : homExampleValue _ (homTrivial HomSwap (MulAction.stabilizer HomPlane
      (homExamplePoint (0 : ZMod 2) : HomTwo))) = 1 := rfl
    exact if_neg fun h => h.2 h1
  exact a _ := by
    constructor
    · intro h
      have h1 := h 1
      rw [finprod_eq_prod_of_fintype, Fintype.prod_bool] at h1
      have hv : homExampleValue _ (a true) = homExampleValue _ (a false) := by
        rcases hom_example_value_cases _ (a true) with ht | ht <;>
          rcases hom_example_value_cases _ (a false) with hf | hf
        · rw [ht, hf]
        · exfalso
          have hne : ((1, 1) : ZMod 2 × ZMod 2) ≠ (1 : HomPlane) := by decide
          have h3 : homExamplePair true 1 (a true) = 1 := if_neg fun h => h.2 ht
          have h4 : homExamplePair false 1 (a false) = -1 :=
            if_pos ⟨rfl, fun h => hne (hf.symm.trans h)⟩
          rw [h3, h4] at h1
          norm_num at h1
        · exfalso
          have hne : ((1, 1) : ZMod 2 × ZMod 2) ≠ (1 : HomPlane) := by decide
          have h3 : homExamplePair false 1 (a false) = 1 := if_neg fun h => h.2 hf
          have h4 : homExamplePair true 1 (a true) = -1 :=
            if_pos ⟨rfl, fun h => hne (ht.symm.trans h)⟩
          rw [h3, h4] at h1
          norm_num at h1
        · rw [ht, hf]
      refine ⟨a true, fun v => hom_example_value_injective _ ?_⟩
      have hl : homExampleValue _ (homLocalize hom_example_places
          (homExamplePoint (0 : ZMod 2)) v (a true)) = homExampleValue _ (a true) := by
        induction a true using Quotient.inductionOn with
        | h c => rfl
      cases v
      · exact hl.trans hv
      · exact hl
    · rintro ⟨c, hc⟩ b
      have hl (v : Bool) : homExampleValue _ (a v) = homExampleValue _ c := by
        rw [← hc v]
        induction c using Quotient.inductionOn with
        | h c => rfl
      rw [finprod_eq_prod_of_fintype, Fintype.prod_bool]
      have h1 : homExamplePair true b (a true) = homExamplePair true b c :=
        congrArg (homExampleSign b) (hl true)
      have h2 : homExamplePair false b (a false) = homExamplePair true b c :=
        congrArg (homExampleSign b) (hl false)
      rw [h1, h2]
      unfold homExamplePair homExampleSign
      split_ifs <;> norm_num

theorem hom_example_mass : HomMass (B := ZMod 2) hom_example_places (fun _ => 2) := by
  intro z
  have hk : homKernel hom_example_places z = {homTrivial HomSwap _} := by
    ext a
    constructor
    · intro ha
      refine hom_example_value_injective _ ?_
      have h1 := congrArg (homExampleValue (z : HomTwo)) (ha true)
      have hl : homExampleValue (z : HomTwo) (homLocalize hom_example_places z true a) =
          homExampleValue (z : HomTwo) a := by
        induction a using Quotient.inductionOn with
        | h c => rfl
      exact hl.symm.trans h1
    · rintro rfl v
      exact hom_example_value_injective _ rfl
  rw [hk]
  simp [ZMod.card]

/-- In the example the sum of the evaluations is two on the diagonal and zero off it. -/
theorem hom_example_sum (y : HomAdelic fun _ : Bool =>
    (univ : Set (MulAction.fixedPoints HomSwap HomTwo))) :
    ∑ b, homEval hom_example_places (homExamplePoint (0 : ZMod 2)) homExamplePair b y =
      if y.1 true = y.1 false then 2 else 0 := by
  have hc := hom_eval_character hom_example_places hom_example_integral hom_example_pairing
  have hs := hom_orbit_support hom_example_places hom_example_hasse hom_example_integral
    hom_example_pairing y
  rw [sum_brauer_eval (fun a => (hc a).1) (fun c d a => (hc a).2 c d)]
  have hfix : ∀ (g : HomPlane) (x : HomTwo), (∀ s : HomSwap, s • g = g) → g • x = x := by decide
  have hd : y ∈ brauerSet (homEval hom_example_places (homExamplePoint (0 : ZMod 2))
      homExamplePair) ↔ y.1 true = y.1 false := by
    rw [hs]
    constructor
    · rintro ⟨z, g, hg, -, hy⟩
      apply Subtype.ext
      rw [← hy true, ← hy false, hfix _ _ (hg true), hfix _ _ (hg false)]
      rfl
    · intro h
      refine ⟨y.1 true, fun _ => 1, fun _ s => smul_one s, by simp, fun v => ?_⟩
      rw [one_smul]
      cases v
      · exact congrArg Subtype.val h
      · rfl
  by_cases h : y.1 true = y.1 false
  · rw [indicator_of_mem (hd.mpr h), if_pos h, ZMod.card]
    norm_num
  · rw [indicator_of_not_mem (mt hd.mp h), if_neg h]

/-- `hom_orbit_fourier` applied to the example: the orbit sum with weight two is two on the
diagonal and zero off it. -/
theorem hom_example_fourier (y : HomAdelic fun _ : Bool =>
    (univ : Set (MulAction.fixedPoints HomSwap HomTwo))) :
    HasSum (fun w => (homOrbitSet hom_example_places hom_example_integral w).indicator
      (fun _ => ((2 : ℝ) : ℂ)) y) (if y.1 true = y.1 false then 2 else 0) := by
  rw [← hom_example_sum y]
  exact hom_orbit_fourier hom_example_places hom_example_hasse hom_example_integral
    hom_example_pairing hom_example_mass y

end Example

end Manin
