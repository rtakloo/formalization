import Manin.HomSmoothedUnfolding
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.SumTwoSquares

/-! Rational orbits and stabilizer cosets for §13.

The manuscript sums over z ∈ U(F)/G(F) and then over γ ∈ G_z(F)\G(F), for the right action z·g. The
structure `HomRationalOrbits` records this indexing. Here it is derived from the action.

* A right action of Γ = G(F) on P = U(F) is an action of the opposite group: `op γ • x` is x·γ.
  Every such action gives `HomRationalOrbits`, with one representative for each orbit.
* The points split into the cosets G_z(F)\G(F). A sum over G(F) counts each point #G_z(F) times.
* U(F)/G(F) is the kernel of H¹(F, H) → H¹(F, G), for the nonabelian H¹ of cocycles. This is proved
  from U(F) = U(F̄)^Gal, G(F) = G(F̄)^Gal and transitivity over F̄.
* Examples: binary forms of determinant one under SL₂(ℚ), and ℚˣ acting through squares.

The number-field data themselves, the local cohomology and the Hasse principle are hypotheses. -/

namespace Manin

open MulOpposite Set
open scoped ENNReal Matrix

/-! ### The right action, stabilizers and cosets -/

section Action

variable {G P A : Type*} [Group G] {Γ : Subgroup G} [MulAction (Γ)ᵐᵒᵖ P] [MulAction Gᵐᵒᵖ A]

/-- The stabilizer G_z(F) = {γ ∈ G(F) : z·γ = z}, as a subgroup of the ambient group G(𝔸). -/
def homRobStab (Γ : Subgroup G) [MulAction (Γ)ᵐᵒᵖ P] (x : P) : Subgroup G :=
  (MulAction.stabilizer (Γ)ᵐᵒᵖ x).unop.map Γ.subtype

/-- The full stabilizer {g : y·g = y} of a right action. For y ∈ U(𝔸) this is G_y(𝔸). -/
def homRobFull (G : Type*) [Group G] [MulAction Gᵐᵒᵖ A] (y : A) : Subgroup G :=
  (MulAction.stabilizer Gᵐᵒᵖ y).unop

/-- Membership in the full stabilizer. -/
theorem hom_rob_full_mem {y : A} {g : G} : g ∈ homRobFull G y ↔ op g • y = y := Iff.rfl

/-- Membership in G_z(F). -/
theorem hom_rob_stab_mem {x : P} {g : G} :
    g ∈ homRobStab Γ x ↔ ∃ h : g ∈ Γ, op (⟨g, h⟩ : Γ) • x = x := by
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨γ.2, hγ⟩
  · rintro ⟨h, hx⟩
    exact ⟨⟨g, h⟩, hx, rfl⟩

/-- G_z(F) ≤ G(F). -/
theorem hom_rob_stab_le (x : P) : homRobStab Γ x ≤ Γ := fun _ h => (hom_rob_stab_mem.1 h).1

/-- G_z(F) = G_z(𝔸) ∩ G(F), if U(F) → U(𝔸) is injective and equivariant under G(F). -/
theorem hom_rob_stab_adelic {ι : P → A} (hι : Function.Injective ι)
    (he : ∀ x (γ : Γ), ι (op γ • x) = op (γ : G) • ι x) (x : P) :
    homRobStab Γ x = homRobFull G (ι x) ⊓ Γ := by
  ext g
  rw [hom_rob_stab_mem, Subgroup.mem_inf, hom_rob_full_mem]
  constructor
  · rintro ⟨h, hx⟩
    exact ⟨by rw [← he x ⟨g, h⟩, hx], h⟩
  · rintro ⟨hx, h⟩
    exact ⟨h, hι (by rw [he]; exact hx)⟩

/-- z·γ = z·γ' exactly when γ'γ⁻¹ ∈ G_z(F), that is G_z(F)γ = G_z(F)γ'. -/
theorem hom_rob_act_eq (x : P) (γ γ' : Γ) :
    op γ • x = op γ' • x ↔ (γ' : G) * (γ : G)⁻¹ ∈ homRobStab Γ x := by
  have h1 : op (γ' * γ⁻¹) • x = x ↔ op γ • x = op γ' • x := by
    rw [op_mul, mul_smul, op_inv, inv_smul_eq_iff, eq_comm]
  rw [← h1, hom_rob_stab_mem]
  exact ⟨fun h => ⟨(γ' * γ⁻¹).2, h⟩, fun ⟨_, h⟩ => h⟩

/-- G_{z·γ}(F) = γ⁻¹G_z(F)γ. Another representative has a conjugate stabilizer. -/
theorem hom_rob_stab_conj (x : P) (γ : Γ) (g : G) :
    g ∈ homRobStab Γ (op γ • x) ↔ (γ : G) * g * (γ : G)⁻¹ ∈ homRobStab Γ x := by
  by_cases hg : g ∈ Γ
  · have h := hom_rob_act_eq x γ (γ * ⟨g, hg⟩)
    rw [op_mul, mul_smul] at h
    rw [show (γ : G) * g * (γ : G)⁻¹ = ((γ * ⟨g, hg⟩ : Γ) : G) * (γ : G)⁻¹ from rfl, ← h,
      hom_rob_stab_mem]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨hg, h.symm⟩⟩
  · refine iff_of_false (fun h => hg (hom_rob_stab_le _ h)) fun h => hg ?_
    have h1 := Γ.mul_mem (Γ.mul_mem (Γ.inv_mem γ.2) (hom_rob_stab_le _ h)) γ.2
    simpa [mul_assoc] using h1

/-- The set Δ\Γ of cosets Δγ, for a subgroup Δ of the ambient group. -/
abbrev HomRobCosets (Γ Δ : Subgroup G) : Type _ :=
  Quotient (QuotientGroup.rightRel (Δ.subgroupOf Γ))

/-- Two elements are in one coset Δγ = Δγ' exactly when γ'γ⁻¹ ∈ Δ. -/
theorem hom_rob_coset_rel {Δ : Subgroup G} {γ γ' : Γ} :
    QuotientGroup.rightRel (Δ.subgroupOf Γ) γ γ' ↔ (γ' : G) * (γ : G)⁻¹ ∈ Δ := by
  rw [QuotientGroup.rightRel_apply]
  exact Iff.rfl

/-- **Orbit and stabilizer** (TeX 3756): G_z(F)\G(F) ≃ z·G(F), by G_z(F)γ ↦ z·γ. -/
noncomputable def homRobOrbitEquiv (x : P) :
    HomRobCosets Γ (homRobStab Γ x) ≃ MulAction.orbit (Γ)ᵐᵒᵖ x :=
  Equiv.ofBijective
    (Quotient.lift (fun γ => ⟨op γ • x, op γ, rfl⟩) fun γ γ' h =>
      Subtype.ext ((hom_rob_act_eq x γ γ').2 (hom_rob_coset_rel.1 h))) <| by
  constructor
  · rintro ⟨γ⟩ ⟨γ'⟩ h
    exact Quotient.sound (hom_rob_coset_rel.2
      ((hom_rob_act_eq x γ γ').1 (congrArg Subtype.val h)))
  · rintro ⟨_, γ, rfl⟩
    exact ⟨Quotient.mk _ γ.unop, rfl⟩

/-- The orbit bijection on a coset, and its equivariance: G_z(F)γδ ↦ (z·γ)·δ. -/
theorem hom_rob_orbit_equiv (x : P) (γ δ : Γ) :
    (homRobOrbitEquiv x (Quotient.mk _ γ) : P) = op γ • x ∧
      (homRobOrbitEquiv x (Quotient.mk _ (γ * δ)) : P) =
        op δ • (homRobOrbitEquiv x (Quotient.mk _ γ) : P) :=
  ⟨rfl, mul_smul (op δ) (op γ) x⟩

/-! ### The interface from an action -/

/-- A family of points meeting every orbit, with no two in one orbit, gives `HomRationalOrbits`, and
conversely. So the index set must be U(F)/G(F), without repetition. -/
theorem hom_rob_reps_iff {O : Type*} (rep : O → P) :
    HomRationalOrbits Γ (fun z => homRobStab Γ (rep z)) (fun z γ => op γ • rep z) ↔
      Function.Bijective fun z => (⟦rep z⟧ : MulAction.orbitRel.Quotient (Γ)ᵐᵒᵖ P) := by
  constructor
  · intro h
    constructor
    · intro z z' he
      obtain ⟨γ, hγ⟩ := Quotient.exact he
      exact ((h.fiber z' z γ.unop 1).1 (by simpa using hγ)).1.symm
    · rintro ⟨x⟩
      obtain ⟨z, γ, hx⟩ := h.cover x
      exact ⟨z, (Quotient.sound ⟨op γ, hx⟩ : (⟦x⟧ : MulAction.orbitRel.Quotient _ P) = _).symm⟩
  · rintro ⟨hi, hs⟩
    refine ⟨fun z => hom_rob_stab_le _, fun x => ?_, fun z z' γ γ' => ?_⟩
    · obtain ⟨z, hz⟩ := hs ⟦x⟧
      obtain ⟨γ, hγ⟩ := Quotient.exact hz.symm
      exact ⟨z, γ.unop, hγ⟩
    · constructor
      · intro h
        obtain rfl : z = z' := hi (Quotient.sound ⟨(op γ)⁻¹ * op γ', by
          show ((op γ)⁻¹ * op γ') • rep z' = rep z
          rw [mul_smul, inv_smul_eq_iff]
          exact h.symm⟩)
        exact ⟨rfl, (hom_rob_act_eq _ _ _).1 h⟩
      · rintro ⟨rfl, h⟩
        exact (hom_rob_act_eq _ _ _).2 h

/-- **The instance.** Every right action of G(F) on U(F) gives `HomRationalOrbits`, indexed by the
set of orbits U(F)/G(F) with one chosen representative for each. No hypothesis is used. -/
theorem hom_rob_rational_orbits : HomRationalOrbits Γ
    (fun z : MulAction.orbitRel.Quotient (Γ)ᵐᵒᵖ P => homRobStab Γ z.out)
    (fun z γ => op γ • z.out) :=
  (hom_rob_reps_iff _).2 <| by
    simpa only [Quotient.out_eq] using Function.bijective_id

/-- The inclusion U(F) ⊂ U(𝔸) induces a map from rational orbits to adelic orbits. -/
def homRobAdelic {ι : P → A} (he : ∀ x (γ : Γ), ι (op γ • x) = op (γ : G) • ι x) :
    MulAction.orbitRel.Quotient (Γ)ᵐᵒᵖ P → MulAction.orbitRel.Quotient Gᵐᵒᵖ A :=
  Quotient.map ι <| by
    rintro _ y ⟨γ, rfl⟩
    exact ⟨op (γ.unop : G), (he y γ.unop).symm⟩

end Action

/-! ### Sums over cosets and finite or infinite stabilizers -/

section Sums

variable {G O P : Type*} [Group G] {Γ : Subgroup G} {Γz : O → Subgroup G} {pt : O → Γ → P}

/-- The point z·γ attached to the coset G_z(F)γ. -/
def homRobPoint (h : HomRationalOrbits Γ Γz pt) (z : O) : HomRobCosets Γ (Γz z) → P :=
  Quotient.lift (pt z) fun γ γ' hr => (h.fiber z z γ γ').2 ⟨rfl, hom_rob_coset_rel.1 hr⟩

/-- U(F) is the disjoint union over z ∈ U(F)/G(F) of the cosets G_z(F)\G(F). -/
noncomputable def homRobPoints (h : HomRationalOrbits Γ Γz pt) :
    (Σ z, HomRobCosets Γ (Γz z)) ≃ P :=
  Equiv.ofBijective (fun w => homRobPoint h w.1 w.2) <| by
  constructor
  · rintro ⟨z, ⟨γ⟩⟩ ⟨z', ⟨γ'⟩⟩ he
    obtain ⟨rfl, hm⟩ := (h.fiber z z' γ γ').1 he
    exact congrArg (Sigma.mk z) (Quotient.sound (hom_rob_coset_rel.2 hm))
  · intro x
    obtain ⟨z, γ, hx⟩ := h.cover x
    exact ⟨⟨z, Quotient.mk _ γ⟩, hx⟩

/-- Σ_{x ∈ U(F)} f(x) = Σ_{z ∈ U(F)/G(F)} Σ_{γ ∈ G_z(F)\G(F)} f(z·γ), for values in [0, ∞]. -/
theorem hom_rob_sum (h : HomRationalOrbits Γ Γz pt) (f : P → ℝ≥0∞) :
    ∑' x, f x = ∑' z, ∑' c, f (homRobPoint h z c) := by
  rw [← (homRobPoints h).tsum_eq f, ENNReal.tsum_sigma']
  rfl

/-- The same identity for an absolutely convergent sum. -/
theorem hom_rob_sum_complex (h : HomRationalOrbits Γ Γz pt) {f : P → ℂ} (hf : Summable f) :
    ∑' x, f x = ∑' z, ∑' c, f (homRobPoint h z c) := by
  rw [← (homRobPoints h).tsum_eq f]
  exact ((homRobPoints h).summable_iff.2 hf).tsum_sigma

/-- G(F) as the product of G_z(F) and G_z(F)\G(F), from representatives of the cosets. -/
noncomputable def homRobSplit (h : HomRationalOrbits Γ Γz pt) (z : O) :
    HomRobCosets Γ (Γz z) × Γz z ≃ Γ :=
  Equiv.ofBijective (fun w => Subgroup.inclusion (h.le z) w.2 * w.1.out) <| by
  have hq (c : HomRobCosets Γ (Γz z)) (δ : Γz z) :
      (Quotient.mk _ (Subgroup.inclusion (h.le z) δ * c.out) : HomRobCosets Γ (Γz z)) = c := by
    conv_rhs => rw [← c.out_eq]
    exact Quotient.sound (hom_rob_coset_rel.2 (by simp))
  constructor
  · rintro ⟨c, δ⟩ ⟨c', δ'⟩ he
    obtain rfl : c = c' := by rw [← hq c δ, ← hq c' δ']; exact congrArg _ he
    exact congrArg (Prod.mk c) (Subgroup.inclusion_injective (h.le z) (mul_right_cancel he))
  · intro γ
    have h1 := hom_rob_coset_rel.1 (Quotient.mk_out (s := QuotientGroup.rightRel
      ((Γz z).subgroupOf Γ)) γ)
    exact ⟨(Quotient.mk _ γ, ⟨_, h1⟩), Subtype.ext (by simp)⟩

/-- A sum over all of G(F) counts each point of the orbit #G_z(F) times, with #G_z(F) = ∞ allowed:
Σ_{γ ∈ G(F)} f(z·γ) = #G_z(F) · Σ_{γ ∈ G_z(F)\G(F)} f(z·γ). -/
theorem hom_rob_sum_group (h : HomRationalOrbits Γ Γz pt) (z : O) (f : P → ℝ≥0∞) :
    ∑' γ, f (pt z γ) = ENat.card (Γz z) * ∑' c, f (homRobPoint h z c) := by
  rw [← (homRobSplit h z).tsum_eq, ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
  refine tsum_congr fun c => ?_
  rw [← ENNReal.tsum_const]
  refine tsum_congr fun δ => congrArg f ?_
  refine (hom_point_shift h z c.out δ).trans ?_
  conv_rhs => rw [← c.out_eq]
  rfl

/-- If G_z(F) is infinite, a function on U(F) that is nonzero at some point of the orbit has no
convergent sum over G(F). The cosets in (13.8) cannot be replaced by the group. -/
theorem hom_rob_not_summable {E : Type*} [NormedAddCommGroup E] (h : HomRationalOrbits Γ Γz pt)
    (z : O) [Infinite (Γz z)] {f : P → E} {γ : Γ} (hf : f (pt z γ) ≠ 0) :
    ¬ Summable fun γ => f (pt z γ) := by
  intro hs
  have hi : Function.Injective fun δ : Γz z => Subgroup.inclusion (h.le z) δ * γ :=
    (mul_left_injective γ).comp (Subgroup.inclusion_injective (h.le z))
  have h1 := hs.tendsto_cofinite_zero.comp hi.tendsto_cofinite
  simp only [Function.comp_def, hom_point_shift h] at h1
  exact hf (tendsto_nhds_unique tendsto_const_nhds h1)

/-- If G(F) is countable, then U(F) is countable exactly when U(F)/G(F) is. -/
theorem hom_rob_countable_iff (h : HomRationalOrbits Γ Γz pt) [Countable Γ] :
    Countable P ↔ Countable O := by
  constructor
  · intro _
    exact Function.Injective.countable (f := fun z => pt z 1)
      fun z z' he => ((h.fiber z z' 1 1).1 he).1
  · intro _
    exact Function.Surjective.countable (f := fun w : O × Γ => pt w.1 w.2)
      fun x => let ⟨z, γ, hx⟩ := h.cover x; ⟨(z, γ), hx⟩

/-- Points with coordinates in a number field F form a countable set. This applies to U(F) and G(F)
for affine U and G. -/
theorem hom_rob_points_countable (F : Type*) [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    {Q n : Type*} [Finite n] {j : Q → n → F} (hj : Function.Injective j) : Countable Q := by
  haveI : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  exact hj.countable

end Sums

/-! ### Rational orbits from Galois cohomology -/

section Galois

variable {S K : Type*} [Group S] [TopologicalSpace S] [Group K] [MulDistribMulAction S K]

/-- Continuous cocycles c(στ) = c(σ)·σ(c(τ)) on S with values in the discrete group H, up to
c'(σ) = b⁻¹c(σ)σ(b) with b ∈ H. -/
instance homRobCocycles (S : Type*) [Group S] [TopologicalSpace S] [MulDistribMulAction S K]
    (H : Subgroup K) : Setoid {c : S → K // IsLocallyConstant c ∧
      (∀ σ τ, c (σ * τ) = c σ * σ • c τ) ∧ ∀ σ, c σ ∈ H} where
  r c d := ∃ b ∈ H, ∀ σ, d.1 σ = b⁻¹ * c.1 σ * σ • b
  iseqv := by
    refine ⟨fun c => ⟨1, H.one_mem, by simp⟩, ?_, ?_⟩
    · rintro c d ⟨b, hb, h⟩
      exact ⟨b⁻¹, H.inv_mem hb, fun σ => by rw [h]; simp [mul_assoc]⟩
    · rintro c d e ⟨b, hb, h⟩ ⟨b', hb', h'⟩
      exact ⟨b * b', H.mul_mem hb hb', fun σ => by rw [h', h]; simp [mul_assoc]⟩

/-- The pointed set H¹(S, H), for a subgroup H of K stable under S. -/
def HomRobH1 (S : Type*) [Group S] [TopologicalSpace S] [MulDistribMulAction S K]
    (H : Subgroup K) : Type _ :=
  Quotient (homRobCocycles S H)

/-- The trivial class. -/
def homRobOne (S : Type*) [Group S] [TopologicalSpace S] [MulDistribMulAction S K]
    (H : Subgroup K) : HomRobH1 S H :=
  Quotient.mk _ ⟨fun _ => 1, IsLocallyConstant.const 1, by simp, fun _ => H.one_mem⟩

/-- The map H¹(S, H) → H¹(S, K). -/
def homRobMap (S : Type*) [Group S] [TopologicalSpace S] [MulDistribMulAction S K]
    (H : Subgroup K) :
    HomRobH1 S H → HomRobH1 S (⊤ : Subgroup K) :=
  Quotient.map (fun c => ⟨c.1, c.2.1, c.2.2.1, fun _ => trivial⟩)
    fun _ _ ⟨b, _, h⟩ => ⟨b, trivial, h⟩

/-- ker(H¹(S, H) → H¹(S, K)). -/
def homRobKernel (S : Type*) [Group S] [TopologicalSpace S] [MulDistribMulAction S K]
    (H : Subgroup K) :
    Set (HomRobH1 S H) := {ξ | homRobMap S H ξ = homRobOne S ⊤}

/-- The rational points as the Galois-fixed points: S = Gal(F̄/F), K = G(F̄), V = U(F̄), Γ = G(F)
and P = U(F). The fields say that G(F̄) is a discrete Galois module, that G(F) → G(F̄) and U(F) →
U(F̄) have the fixed points as image, that the actions are compatible, and that G(F̄) is transitive
on U(F̄). Nothing is said on rational orbits. -/
structure HomRobDescent (S Γ P K V : Type*) [Group S] [TopologicalSpace S] [Group Γ]
    [MulAction Γᵐᵒᵖ P] [Group K] [MulDistribMulAction S K] [MulAction S V] [MulAction Kᵐᵒᵖ V] where
  disc : ∀ b : K, IsLocallyConstant fun σ : S => σ • b
  grp : Γ →* K
  pts : P → V
  grp_range : ∀ g, (∀ σ : S, σ • g = g) → ∃ γ, grp γ = g
  grp_fixed : ∀ (σ : S) γ, σ • grp γ = grp γ
  pts_inj : Function.Injective pts
  pts_range : ∀ x, (∀ σ : S, σ • x = x) → ∃ y, pts y = x
  pts_fixed : ∀ (σ : S) y, σ • pts y = pts y
  equi : ∀ x γ, pts (op γ • x) = op (grp γ) • pts x
  semi : ∀ (σ : S) (x : V) (g : K), σ • (op g • x) = op (σ • g) • σ • x
  trans : ∀ x y : V, ∃ g : K, op g • x = y

variable {Γ P V : Type*} [Group Γ] [MulAction Γᵐᵒᵖ P] [MulAction S V]
  [MulAction Kᵐᵒᵖ V] (D : HomRobDescent S Γ P K V)

/-- The geometric stabilizer H(F̄) of the base point o ∈ U(F). -/
def HomRobDescent.stab (o : P) : Subgroup K := homRobFull K (D.pts o)

/-- H(F̄) is stable under the Galois group, so `HomRobH1 S (D.stab o)` is H¹(F, H). -/
theorem hom_rob_stab_stable (o : P) (σ : S) {g : K} (hg : g ∈ D.stab o) : σ • g ∈ D.stab o := by
  have h := D.semi σ (D.pts o) g
  rw [hom_rob_full_mem.1 hg, D.pts_fixed] at h
  exact h.symm

/-- An element a ∈ G(F̄) with o·a = x. -/
noncomputable def HomRobDescent.move (o x : P) : K := (D.trans (D.pts o) (D.pts x)).choose

/-- o·a = x. -/
theorem hom_rob_move (o x : P) : op (D.move o x) • D.pts o = D.pts x :=
  (D.trans (D.pts o) (D.pts x)).choose_spec

/-- o·a = o·b exactly when ab⁻¹ ∈ H(F̄). -/
theorem hom_rob_mem_stab (o : P) (a b : K) :
    a * b⁻¹ ∈ D.stab o ↔ op a • D.pts o = op b • D.pts o := by
  show op (a * b⁻¹) • D.pts o = D.pts o ↔ _
  rw [op_mul, mul_smul, op_inv, inv_smul_eq_iff]

/-- o·σ(a) = σ(o·a). -/
theorem hom_rob_smul_move (o : P) (σ : S) (a : K) :
    op (σ • a) • D.pts o = σ • (op a • D.pts o) := by rw [D.semi, D.pts_fixed]

/-- The class of x = o·a in H¹(F, H), given by the cocycle a σ(a)⁻¹. -/
noncomputable def HomRobDescent.cls (o x : P) : HomRobH1 S (D.stab o) :=
  Quotient.mk _ ⟨fun σ => D.move o x * (σ • D.move o x)⁻¹,
    (D.disc _).comp fun g => D.move o x * g⁻¹, fun σ τ => by simp [mul_smul, mul_assoc],
    fun σ => by
      rw [hom_rob_mem_stab, hom_rob_smul_move, hom_rob_move, D.pts_fixed]⟩

/-- Two rational points have the same class exactly when they are in one orbit of G(F). -/
theorem hom_rob_class_eq (o x y : P) : D.cls o x = D.cls o y ↔ ∃ γ : Γ, op γ • x = y := by
  have hx := hom_rob_move D o x
  have hy := hom_rob_move D o y
  constructor
  · intro h
    obtain ⟨b, hb, hc⟩ := Quotient.exact h
    replace hc (σ : S) : D.move o y * (σ • D.move o y)⁻¹ =
      b⁻¹ * (D.move o x * (σ • D.move o x)⁻¹) * σ • b := hc σ
    obtain ⟨γ, hγ⟩ := D.grp_range ((D.move o x)⁻¹ * b * D.move o y) fun σ => by
      have h1 : σ • b = σ • D.move o x * ((D.move o x)⁻¹ * b *
          (D.move o y * (σ • D.move o y)⁻¹)) := by rw [hc]; group
      rw [smul_mul', smul_mul', smul_inv', h1]
      group
    refine ⟨γ, D.pts_inj ?_⟩
    rw [D.equi, hγ, ← hx, ← mul_smul, ← op_mul, ← hy, mul_assoc, mul_inv_cancel_left, op_mul,
      mul_smul, hom_rob_full_mem.1 hb]
  · rintro ⟨γ, rfl⟩
    refine Quotient.sound ⟨D.move o x * D.grp γ * (D.move o (op γ • x))⁻¹, ?_, fun σ => ?_⟩
    · rw [hom_rob_mem_stab, op_mul, mul_smul, hx, hy, D.equi]
    · show _ = _ * (D.move o x * (σ • D.move o x)⁻¹) * _
      simp only [smul_mul', smul_inv', D.grp_fixed]
      group

/-- **The classes of rational points are ker(H¹(F, H) → H¹(F, G)).** -/
theorem hom_rob_class_range (o : P) : range (D.cls o) = homRobKernel S (D.stab o) := by
  ext ξ
  constructor
  · rintro ⟨x, rfl⟩
    exact Quotient.sound ⟨D.move o x, trivial, fun σ => by simp [mul_assoc]⟩
  · obtain ⟨c⟩ := ξ
    intro h
    obtain ⟨b, _, hb⟩ := Quotient.exact h
    replace hb (σ : S) : c.1 σ = b * (σ • b)⁻¹ := by
      have h2 : (1 : K) = b⁻¹ * c.1 σ * σ • b := hb σ
      rw [eq_mul_inv_iff_mul_eq, ← mul_right_inj b⁻¹, ← mul_assoc, ← h2, inv_mul_cancel]
    obtain ⟨x, hx⟩ := D.pts_range (op b • D.pts o) fun σ => by
      rw [← hom_rob_smul_move, eq_comm, ← hom_rob_mem_stab, ← hb]
      exact c.2.2.2 σ
    refine ⟨x, Quotient.sound ⟨D.move o x * b⁻¹, ?_, fun σ => ?_⟩⟩
    · rw [hom_rob_mem_stab, hom_rob_move, hx]
    · show c.1 σ = _ * (D.move o x * (σ • D.move o x)⁻¹) * _
      rw [hb, smul_mul', smul_inv']
      group

/-- The base point has the trivial class. -/
theorem hom_rob_class_base (o : P) : D.cls o o = homRobOne S (D.stab o) :=
  Quotient.sound ⟨D.move o o, hom_rob_move D o o, fun σ => by simp [mul_assoc]⟩

/-- The class of a rational orbit. -/
noncomputable def HomRobDescent.orbitCls (o : P) :
    MulAction.orbitRel.Quotient Γᵐᵒᵖ P → HomRobH1 S (D.stab o) :=
  Quotient.lift (D.cls o) <| by
    rintro _ y ⟨γ, rfl⟩
    exact ((hom_rob_class_eq D o y _).2 ⟨γ.unop, rfl⟩).symm

/-- U(F)/G(F) ≃ ker(H¹(F, H) → H¹(F, G)). -/
theorem hom_rob_class_bij (o : P) : BijOn (D.orbitCls o) univ (homRobKernel S (D.stab o)) := by
  rw [← hom_rob_class_range]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x⟩ _
    exact ⟨x, rfl⟩
  · rintro ⟨x⟩ _ ⟨y⟩ _ h
    obtain ⟨γ, hγ⟩ := (hom_rob_class_eq D o x y).1 h
    exact (Quotient.sound ⟨op γ, hγ⟩ : (⟦y⟧ : MulAction.orbitRel.Quotient Γᵐᵒᵖ P) = ⟦x⟧).symm
  · rintro _ ⟨x, rfl⟩
    exact ⟨⟦x⟧, trivial, rfl⟩

/-- A rational point with a given class in the kernel. -/
noncomputable def HomRobDescent.rep (o : P) (ξ : homRobKernel S (D.stab o)) : P :=
  ((hom_rob_class_range D o).ge ξ.2).choose

/-- The chosen point has the given class. -/
theorem hom_rob_rep_class (o : P) (ξ : homRobKernel S (D.stab o)) : D.cls o (D.rep o ξ) = ξ :=
  ((hom_rob_class_range D o).ge ξ.2).choose_spec

end Galois

section Arithmetic

variable {G P A S K V : Type*} [Group G] {Γ : Subgroup G} [MulAction (Γ)ᵐᵒᵖ P] [MulAction Gᵐᵒᵖ A]
  [Group S] [TopologicalSpace S] [Group K] [MulDistribMulAction S K] [MulAction S V]
  [MulAction Kᵐᵒᵖ V] (D : HomRobDescent S Γ P K V)

/-- **`HomRationalOrbits` indexed by ker(H¹(F, H) → H¹(F, G))**, with one representative z_ξ ∈ U(F)
for each class. -/
theorem hom_rob_galois_orbits (o : P) :
    HomRationalOrbits Γ (fun ξ : homRobKernel S (D.stab o) => homRobStab Γ (D.rep o ξ))
      (fun ξ γ => op γ • D.rep o ξ) := by
  refine (hom_rob_reps_iff _).2 ⟨fun ξ η h => Subtype.ext ?_, ?_⟩
  · rw [← hom_rob_rep_class D o ξ, ← hom_rob_rep_class D o η]
    exact congrArg (D.orbitCls o) h
  · rintro ⟨x⟩
    refine ⟨⟨D.cls o x, (hom_rob_class_range D o).le ⟨x, rfl⟩⟩, ?_⟩
    obtain ⟨γ, hγ⟩ := (hom_rob_class_eq D o x _).1 (hom_rob_rep_class D o
      ⟨D.cls o x, (hom_rob_class_range D o).le ⟨x, rfl⟩⟩).symm
    exact Quotient.sound ⟨op γ, hγ⟩

/-- **The rational orbits in one adelic orbit** (Lemma 13.3, Step 2). They correspond to ker¹(F, H),
the classes that are locally trivial. In the statement `locH`, `locG` and `q` are arbitrary maps, to
be taken as the localization maps to the products of the H¹(F_v, ·) and the map between these
products, which are not constructed here. With that choice `hasse` is the Hasse principle for G, and
`hloc` says that x ∈ o·G(𝔸) exactly when its class is locally trivial. -/
theorem hom_rob_adelic_fiber {ι : P → A} (he : ∀ x (γ : Γ), ι (op γ • x) = op (γ : G) • ι x)
    (o : P) {L M : Type*} {locH : HomRobH1 S (D.stab o) → L}
    {locG : HomRobH1 S (⊤ : Subgroup K) → M} {q : L → M}
    (hq : ∀ ξ, locG (homRobMap S _ ξ) = q (locH ξ))
    (hasse : ∀ η, locG η = locG (homRobOne S ⊤) → η = homRobOne S ⊤)
    (hloc : ∀ x, (∃ g : G, op g • ι o = ι x) ↔ locH (D.cls o x) = locH (homRobOne S _)) :
    BijOn (D.orbitCls o) {w | homRobAdelic he w = ⟦ι o⟧} {ξ | locH ξ = locH (homRobOne S _)} := by
  have h1 (x : P) : homRobAdelic he ⟦x⟧ = ⟦ι o⟧ ↔ ∃ g : G, op g • ι o = ι x :=
    ⟨fun h => let ⟨g, hg⟩ := Quotient.exact h; ⟨g.unop, hg⟩,
      fun ⟨g, hg⟩ => Quotient.sound ⟨op g, hg⟩⟩
  refine ⟨?_, (hom_rob_class_bij D o).injOn.mono (subset_univ _), ?_⟩
  · rintro ⟨x⟩ h
    exact (hloc x).1 ((h1 x).1 h)
  · intro ξ h
    have h2 : ξ ∈ homRobKernel S (D.stab o) := hasse _ <| by
      rw [hq, h, ← hq]
      rfl
    obtain ⟨x, rfl⟩ := (hom_rob_class_range D o).ge h2
    exact ⟨⟦x⟧, (h1 x).2 ((hloc x).2 h), rfl⟩

end Arithmetic

/-! ### An embedded group of rational points -/

section Embedding

variable {G GF P : Type*} [Group G] [Group GF] [MulAction GFᵐᵒᵖ P] {j : GF →* G}

/-- If G(F) → G(𝔸) is injective, its image acts on U(F) on the right. -/
@[reducible] noncomputable def homRobRange (hj : Function.Injective j) : MulAction (j.range)ᵐᵒᵖ P :=
  MulAction.compHom P (MonoidHom.op (MonoidHom.ofInjective hj).symm.toMonoidHom)

/-- The image j(γ) acts as γ. -/
theorem hom_rob_range_smul (hj : Function.Injective j) (γ : GF) (x : P) :
    letI := homRobRange (P := P) hj
    op (⟨j γ, γ, rfl⟩ : j.range) • x = op γ • x := by
  show op ((MonoidHom.ofInjective hj).symm (MonoidHom.ofInjective hj γ)) • x = _
  rw [MulEquiv.symm_apply_apply]

variable {S K V : Type*} [Group S] [TopologicalSpace S] [Group K] [MulDistribMulAction S K]
  [MulAction S V] [MulAction Kᵐᵒᵖ V]

/-- Galois data for G(F) give Galois data for its image in G(𝔸). -/
noncomputable def HomRobDescent.embed (D : HomRobDescent S GF P K V) (hj : Function.Injective j) :
    letI := homRobRange (P := P) hj
    HomRobDescent S j.range P K V :=
  letI := homRobRange (P := P) hj
  { disc := D.disc
    grp := D.grp.comp (MonoidHom.ofInjective hj).symm.toMonoidHom
    pts := D.pts
    grp_range := fun g hg => by
      obtain ⟨γ, hγ⟩ := D.grp_range g hg
      refine ⟨MonoidHom.ofInjective hj γ, ?_⟩
      show D.grp ((MonoidHom.ofInjective hj).symm (MonoidHom.ofInjective hj γ)) = g
      rw [MulEquiv.symm_apply_apply, hγ]
    grp_fixed := fun σ _ => D.grp_fixed σ _
    pts_inj := D.pts_inj
    pts_range := D.pts_range
    pts_fixed := D.pts_fixed
    equi := fun x _ => D.equi x _
    semi := D.semi
    trans := D.trans }

/-- **The form for the manuscript.** For an injective homomorphism j : G(F) → G(𝔸) and Galois data
for U(F), the interface holds for the image of j, with index set ker(H¹(F, H) → H¹(F, G)). -/
theorem hom_rob_embedded_orbits (D : HomRobDescent S GF P K V) (hj : Function.Injective j) (o : P) :
    letI := homRobRange (P := P) hj
    HomRationalOrbits j.range
      (fun ξ : homRobKernel S (D.stab o) => homRobStab j.range ((D.embed hj).rep o ξ))
      (fun ξ γ => op γ • (D.embed hj).rep o ξ) :=
  letI := homRobRange (P := P) hj
  hom_rob_galois_orbits (D.embed hj) o

end Embedding

/-! ### Binary forms of determinant one -/

section Forms

/-- Symmetric 2 × 2 matrices of determinant one. TeX 3889 has the ternary case. -/
def HomRobForm (R : Type*) [CommRing R] : Type _ :=
  {M : Matrix (Fin 2) (Fin 2) R // Mᵀ = M ∧ M.det = 1}

/-- The right action M·g = gᵀMg of SL₂. -/
instance (R : Type*) [CommRing R] :
    MulAction (Matrix.SpecialLinearGroup (Fin 2) R)ᵐᵒᵖ (HomRobForm R) where
  smul g M := ⟨(g.unop.1)ᵀ * M.1 * g.unop.1, by
    simp [Matrix.transpose_mul, M.2.1, Matrix.mul_assoc], by simp [Matrix.det_mul, M.2.2]⟩
  one_smul M := Subtype.ext (by
    show (1 : Matrix (Fin 2) (Fin 2) R)ᵀ * M.1 * 1 = M.1
    simp)
  mul_smul g g' M := Subtype.ext (by
    show (g'.unop.1 * g.unop.1)ᵀ * M.1 * (g'.unop.1 * g.unop.1) =
      (g.unop.1)ᵀ * ((g'.unop.1)ᵀ * M.1 * g'.unop.1) * g.unop.1
    simp [Matrix.transpose_mul, Matrix.mul_assoc])

/-- The action on matrices. -/
theorem hom_rob_form_smul {R : Type*} [CommRing R] (g : Matrix.SpecialLinearGroup (Fin 2) R)
    (M : HomRobForm R) : (op g • M).1 = (g.1)ᵀ * M.1 * g.1 := rfl

/-- The diagonal form ax² + a⁻¹y². -/
def homRobDiag {R : Type*} [Field R] (a : R) (ha : a ≠ 0) : HomRobForm R :=
  ⟨!![a, 0; 0, a⁻¹], by ext i k; fin_cases i <;> fin_cases k <;> rfl, by simp [ha]⟩

/-- SL₂(ℚ) → SL₂(ℝ). -/
noncomputable def homRobSL :
    Matrix.SpecialLinearGroup (Fin 2) ℚ →* Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  Matrix.SpecialLinearGroup.map (Rat.castHom ℝ)

/-- The entries of the image. -/
theorem hom_rob_sl_val (g : Matrix.SpecialLinearGroup (Fin 2) ℚ) :
    (homRobSL g).1 = g.1.map (Rat.castHom ℝ) := rfl

/-- The map is injective. -/
theorem hom_rob_sl_injective : Function.Injective homRobSL := fun _ _ h =>
  Subtype.ext (Matrix.map_injective (Rat.castHom ℝ).injective (congrArg Subtype.val h))

noncomputable instance : MulAction (homRobSL.range)ᵐᵒᵖ (HomRobForm ℚ) :=
  homRobRange hom_rob_sl_injective

/-- A rational form as a real form. -/
noncomputable def homRobReal (M : HomRobForm ℚ) : HomRobForm ℝ :=
  ⟨M.1.map (Rat.castHom ℝ), by rw [← Matrix.transpose_map, M.2.1], by
    have h := (Rat.castHom ℝ).map_det M.1
    rw [M.2.2, map_one] at h
    exact h.symm⟩

/-- The inclusion of the rational forms is equivariant. -/
theorem hom_rob_real_equi (M : HomRobForm ℚ) (γ : homRobSL.range) :
    homRobReal (op γ • M) = op (γ : Matrix.SpecialLinearGroup (Fin 2) ℝ) • homRobReal M := by
  obtain ⟨_, g, rfl⟩ := γ
  rw [show op (⟨homRobSL g, g, rfl⟩ : homRobSL.range) • M = op g • M from
    hom_rob_range_smul hom_rob_sl_injective g M]
  refine Subtype.ext ?_
  show ((g.1)ᵀ * M.1 * g.1).map (Rat.castHom ℝ) = _
  rw [hom_rob_form_smul, hom_rob_sl_val, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
  rfl

/-- px² + p⁻¹y² and qx² + q⁻¹y² are not equivalent over ℚ, for primes p ≠ q congruent to 3 mod 4.
Otherwise pq would be a sum of two rational squares. -/
theorem hom_rob_form_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp3 : p % 4 = 3) (hpq : p ≠ q)
    (hp0 : (p : ℚ) ≠ 0) (hq0 : (q : ℚ) ≠ 0) (g : Matrix.SpecialLinearGroup (Fin 2) ℚ) :
    op g • homRobDiag (p : ℚ) hp0 ≠ homRobDiag (q : ℚ) hq0 := by
  intro h
  have h1 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
  rw [hom_rob_form_smul] at h1
  simp only [homRobDiag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, add_zero, zero_add] at h1
  set x := g.1 0 0
  set y := g.1 1 0
  have h2 : (p * q : ℚ) * (x.den * y.den) ^ 2 = (p * x.num * y.den) ^ 2 + (y.num * x.den) ^ 2 := by
    have hx : x * x.den = x.num := Rat.mul_den_eq_num x
    have hy : y * y.den = y.num := Rat.mul_den_eq_num y
    have h3 : (p * q : ℚ) = (p * x) ^ 2 + y ^ 2 := by
      rw [← h1]
      field_simp
      ring
    rw [← hx, ← hy]
    linear_combination (x.den * y.den : ℚ) ^ 2 * h3
  have h3 : p * q * (x.den * y.den) ^ 2 =
      (p * x.num.natAbs * y.den) ^ 2 + (y.num.natAbs * x.den) ^ 2 := by
    zify
    simp only [mul_pow, sq_abs]
    have h4 : ((p * q * (x.den * y.den) ^ 2 : ℤ) : ℚ) =
      ((p * x.num * y.den) ^ 2 + (y.num * x.den) ^ 2 : ℤ) := by push_cast; exact h2
    have h5 := Int.cast_injective h4
    simpa only [mul_pow] using h5
  haveI := Fact.mk hp
  haveI := Fact.mk hq
  have h6 := Nat.eq_sq_add_sq_iff.1 ⟨_, _, h3⟩ hp hp3
  have hd : x.den * y.den ≠ 0 := mul_ne_zero x.den_nz y.den_nz
  rw [padicValNat.mul (mul_ne_zero hp.ne_zero hq.ne_zero) (pow_ne_zero 2 hd),
    padicValNat.mul hp.ne_zero hq.ne_zero, padicValNat.self hp.one_lt,
    padicValNat.pow 2 hd, padicValNat_primes hpq] at h6
  obtain ⟨k, hk⟩ := h6
  omega

/-- x² + y² as a rational form. -/
def homRobUnit : HomRobForm ℚ := homRobDiag 1 one_ne_zero

/-- **Infinitely many rational orbits in one real orbit.** -/
theorem hom_rob_forms_infinite :
    {w | homRobAdelic hom_rob_real_equi w = ⟦homRobReal homRobUnit⟧}.Infinite := by
  have h3 : {p : ℕ | p.Prime ∧ (p : ZMod 4) = 3}.Infinite :=
    Nat.setOf_prime_and_eq_mod_infinite (by decide)
  have hm {p : ℕ} (h : (p : ZMod 4) = 3) : p % 4 = 3 :=
    (ZMod.natCast_eq_natCast_iff' p 3 4).1 (by exact_mod_cast h)
  haveI := h3.to_subtype
  refine Set.infinite_of_injective_forall_mem (f := fun p : {p : ℕ | p.Prime ∧ (p : ZMod 4) = 3} =>
    ⟦homRobDiag ((p : ℕ) : ℚ) (Nat.cast_ne_zero.2 p.2.1.ne_zero)⟧) ?_ ?_
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ he
    by_contra hpq
    obtain ⟨⟨⟨_, g, rfl⟩⟩, hγ⟩ := Quotient.exact he.symm
    exact hom_rob_form_primes hp.1 hq.1 (hm hp.2) (fun h => hpq (Subtype.ext h)) _ _ g
      ((hom_rob_range_smul hom_rob_sl_injective g _).symm.trans hγ)
  · rintro ⟨p, hp⟩
    have hs : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp.1.pos
    have hr : √(p : ℝ) ≠ 0 := (Real.sqrt_pos.2 hs).ne'
    have h4 : √(p : ℝ) * √(p : ℝ) = p := Real.mul_self_sqrt hs.le
    have h5 : (√(p : ℝ))⁻¹ * (√(p : ℝ))⁻¹ = (p : ℝ)⁻¹ := by rw [← mul_inv, h4]
    refine Quotient.sound ⟨op ⟨!![√(p : ℝ), 0; 0, (√(p : ℝ))⁻¹], by simp [hr]⟩, Subtype.ext ?_⟩
    show (!![√(p : ℝ), 0; 0, (√(p : ℝ))⁻¹])ᵀ * (homRobReal homRobUnit).1 *
      !![√(p : ℝ), 0; 0, (√(p : ℝ))⁻¹] = (homRobReal (homRobDiag _ _)).1
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [homRobReal, homRobUnit, homRobDiag, Matrix.mul_apply, Fin.sum_univ_two, h4, h5]

/-- The stabilizer of x² + y² contains the rational rotations, so it is infinite. -/
theorem hom_rob_forms_stab : Infinite (homRobStab homRobSL.range homRobUnit) := by
  have hn (t : ℕ) : (1 + (t : ℚ) ^ 2) ≠ 0 := by positivity
  let r (t : ℕ) : Matrix.SpecialLinearGroup (Fin 2) ℚ :=
    ⟨!![(1 - (t : ℚ) ^ 2) / (1 + (t : ℚ) ^ 2), -(2 * t / (1 + (t : ℚ) ^ 2));
      2 * t / (1 + (t : ℚ) ^ 2), (1 - (t : ℚ) ^ 2) / (1 + (t : ℚ) ^ 2)], by
      have := hn t
      rw [Matrix.det_fin_two_of]
      field_simp
      ring⟩
  have hr (t : ℕ) : op (r t) • homRobUnit = homRobUnit := by
    have := hn t
    refine Subtype.ext ?_
    rw [hom_rob_form_smul]
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [r, homRobUnit, homRobDiag, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> ring
  refine Infinite.of_injective (fun t : ℕ => (⟨homRobSL (r t), hom_rob_stab_mem.2
    ⟨⟨r t, rfl⟩, (hom_rob_range_smul hom_rob_sl_injective _ _).trans (hr t)⟩⟩ :
      homRobStab homRobSL.range homRobUnit)) fun s t h => ?_
  have h1 := congrFun (congrFun (congrArg Subtype.val
    (hom_rob_sl_injective (congrArg Subtype.val h))) 0) 0
  have h2 : (1 - (s : ℚ) ^ 2) / (1 + (s : ℚ) ^ 2) = (1 - (t : ℚ) ^ 2) / (1 + (t : ℚ) ^ 2) := h1
  rw [div_eq_div_iff (hn s) (hn t)] at h2
  have h3 : ((s ^ 2 : ℕ) : ℚ) = ((t ^ 2 : ℕ) : ℚ) := by push_cast; linarith
  exact Nat.pow_left_injective two_ne_zero (Nat.cast_injective h3)

/-- **First example.** For SL₂(ℚ) acting on the rational forms of determinant one, the interface
holds with infinitely many orbits. Some orbit has an infinite stabilizer, and there a sum over the
group of a function that does not vanish at the base point diverges. -/
theorem hom_rob_forms_example :
    HomRationalOrbits homRobSL.range
      (fun z : MulAction.orbitRel.Quotient (homRobSL.range)ᵐᵒᵖ (HomRobForm ℚ) =>
        homRobStab homRobSL.range z.out) (fun z γ => op γ • z.out) ∧
      Infinite (MulAction.orbitRel.Quotient (homRobSL.range)ᵐᵒᵖ (HomRobForm ℚ)) ∧
      ∃ z : MulAction.orbitRel.Quotient (homRobSL.range)ᵐᵒᵖ (HomRobForm ℚ),
        Infinite (homRobStab homRobSL.range z.out) ∧
        ∀ f : HomRobForm ℚ → ℝ, f homRobUnit ≠ 0 →
          ¬ Summable fun γ : homRobSL.range => f (op γ • z.out) := by
  refine ⟨hom_rob_rational_orbits, hom_rob_forms_infinite.to_subtype.of_injective _
    Subtype.val_injective, ⟦homRobUnit⟧, ?_⟩
  set y := Quotient.out (⟦homRobUnit⟧ : MulAction.orbitRel.Quotient (homRobSL.range)ᵐᵒᵖ
    (HomRobForm ℚ)) with hy
  obtain ⟨⟨γ⟩, hγ⟩ := Quotient.exact (Quotient.out_eq (⟦homRobUnit⟧ :
    MulAction.orbitRel.Quotient (homRobSL.range)ᵐᵒᵖ (HomRobForm ℚ))).symm
  replace hγ : op γ • y = homRobUnit := hγ
  have hi : Infinite (homRobStab homRobSL.range y) := by
    haveI := hom_rob_forms_stab
    refine Infinite.of_injective (fun g : homRobStab homRobSL.range homRobUnit =>
      (⟨γ * g * (γ : Matrix.SpecialLinearGroup (Fin 2) ℝ)⁻¹,
        (hom_rob_stab_conj y γ g).1 (hγ.symm ▸ g.2)⟩ : homRobStab homRobSL.range y)) ?_
    intro g g' h
    exact Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val h)))
  refine ⟨hi, fun f hf => ?_⟩
  exact hom_rob_not_summable (hom_rob_rational_orbits (Γ := homRobSL.range) (P := HomRobForm ℚ))
    ⟦homRobUnit⟧ (γ := γ) (f := f) (by show f (op γ • y) ≠ 0; rwa [hγ])

end Forms

/-! ### The multiplicative group acting through squares -/

section Squares

/-- The units of a field, as a space for the action x·g = xg². -/
def HomRobSq (R : Type*) [Field R] : Type _ := Rˣ

/-- The action x·g = xg². -/
instance (R : Type*) [Field R] : MulAction (Rˣ)ᵐᵒᵖ (HomRobSq R) where
  smul g x := (show Rˣ from x) * g.unop ^ 2
  one_smul x := by show (show Rˣ from x) * 1 ^ 2 = x; simp
  mul_smul g g' x := by
    show (show Rˣ from x) * (g'.unop * g.unop) ^ 2 = (show Rˣ from x) * g'.unop ^ 2 * g.unop ^ 2
    rw [mul_pow, mul_assoc]

noncomputable instance (k R : Type*) [Field k] [Field R] [Algebra k R] :
    MulAction (R ≃ₐ[k] R) (HomRobSq R) :=
  inferInstanceAs (MulAction (R ≃ₐ[k] R) Rˣ)

/-- The Galois data for ℚˣ acting on ℚˣ through squares. All fields are proved. The base stabilizer
is μ₂. -/
noncomputable def homRobSquares : HomRobDescent (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    ℚˣ (HomRobSq ℚ) (AlgebraicClosure ℚ)ˣ (HomRobSq (AlgebraicClosure ℚ)) :=
  have hr (x : (AlgebraicClosure ℚ)ˣ)
      (hx : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ • x = x) :
      ∃ γ : ℚˣ, Units.map (algebraMap ℚ (AlgebraicClosure ℚ)).toMonoidHom γ = x := by
    have h1 : (x : AlgebraicClosure ℚ) ∈ IntermediateField.fixedField
        (⊤ : Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) :=
      fun σ => congrArg Units.val (hx σ.1)
    rw [InfiniteGalois.fixedField_bot, IntermediateField.mem_bot] at h1
    obtain ⟨y, hy⟩ := h1
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact x.ne_zero (by rw [← hy, map_zero])
    exact ⟨Units.mk0 y hy0, Units.ext hy⟩
  have hf (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (γ : ℚˣ) :
      σ • Units.map (algebraMap ℚ (AlgebraicClosure ℚ)).toMonoidHom γ =
        Units.map (algebraMap ℚ (AlgebraicClosure ℚ)).toMonoidHom γ :=
    Units.ext (σ.commutes γ)
  have hd (b : (AlgebraicClosure ℚ)ˣ) :
      IsLocallyConstant fun σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ => σ • b := by
    haveI := IntermediateField.adjoin.finiteDimensional (K := ℚ)
      (Algebra.IsIntegral.isIntegral (b : AlgebraicClosure ℚ))
    refine (IsLocallyConstant.iff_exists_open _).2 fun σ =>
      ⟨(fun τ => σ⁻¹ * τ) ⁻¹'
          (IntermediateField.adjoin ℚ {(b : AlgebraicClosure ℚ)}).fixingSubgroup,
        (IntermediateField.fixingSubgroup_isOpen _).preimage (continuous_mul_left _),
        by simp [Subgroup.one_mem], fun τ hτ => Units.ext ?_⟩
    have h := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ b
      (IntermediateField.mem_adjoin_simple_self ℚ _)
    have h1 := congrArg σ h
    rwa [← AlgEquiv.mul_apply, mul_inv_cancel_left] at h1
  { disc := hd
    grp := Units.map (algebraMap ℚ (AlgebraicClosure ℚ)).toMonoidHom
    pts := fun x => Units.map (algebraMap ℚ (AlgebraicClosure ℚ)).toMonoidHom x
    grp_range := hr
    grp_fixed := hf
    pts_inj := Units.map_injective (algebraMap ℚ (AlgebraicClosure ℚ)).injective
    pts_range := hr
    pts_fixed := hf
    equi := fun x γ => by
      show Units.map _ ((show ℚˣ from x) * γ ^ 2) = _
      rw [map_mul, map_pow]
      rfl
    semi := fun σ x g => by
      have h (y : (AlgebraicClosure ℚ)ˣ) : σ • (y * g ^ 2) = σ • y * (σ • g) ^ 2 := by
        rw [smul_mul', smul_pow']
      exact h x
    trans := fun x y => by
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq
        (((show (AlgebraicClosure ℚ)ˣ from x)⁻¹ * (show (AlgebraicClosure ℚ)ˣ from y) :
          (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ) two_pos
      have hz0 : z ≠ 0 := by
        rintro rfl
        exact Units.ne_zero _ (hz.symm.trans (zero_pow two_ne_zero))
      refine ⟨Units.mk0 z hz0, ?_⟩
      have h1 : Units.mk0 z hz0 ^ 2 = (show (AlgebraicClosure ℚ)ˣ from x)⁻¹ *
        (show (AlgebraicClosure ℚ)ˣ from y) := Units.ext hz
      show (show (AlgebraicClosure ℚ)ˣ from x) * Units.mk0 z hz0 ^ 2 = y
      rw [h1, mul_inv_cancel_left] }

/-- **Second example.** The orbits of ℚˣ on ℚˣ through squares are in bijection with
ker(H¹(ℚ, μ₂) → H¹(ℚ, 𝔾ₘ)). There are at least two, and each stabilizer is {±1}. -/
theorem hom_rob_squares_example :
    BijOn (homRobSquares.orbitCls (1 : ℚˣ)) univ (homRobKernel _ (homRobSquares.stab (1 : ℚˣ))) ∧
      homRobSquares.cls (1 : ℚˣ) (-1 : ℚˣ) ≠ homRobOne _ _ ∧
      ∀ x : HomRobSq ℚ, (homRobFull ℚˣ x : Set ℚˣ) = {1, -1} := by
  refine ⟨hom_rob_class_bij _ _, fun h => ?_, fun x => ?_⟩
  · rw [← hom_rob_class_base, eq_comm, hom_rob_class_eq] at h
    obtain ⟨γ, hγ⟩ := h
    have h1 : (1 : ℚˣ) * γ ^ 2 = -1 := hγ
    have h2 := congrArg Units.val h1
    push_cast at h2
    nlinarith [sq_nonneg (γ : ℚ)]
  · ext g
    have h1 : g ∈ (homRobFull ℚˣ x : Set ℚˣ) ↔ (show ℚˣ from x) * g ^ 2 = (show ℚˣ from x) :=
      Iff.rfl
    rw [h1, mul_eq_left, mem_insert_iff, mem_singleton_iff, pow_two,
      ← inv_eq_iff_mul_eq_one, Units.inv_eq_self_iff]

/-- ℚˣ → ℝˣ. -/
noncomputable def homRobUnits : ℚˣ →* ℝˣ := Units.map (algebraMap ℚ ℝ).toMonoidHom

/-- The map is injective. -/
theorem hom_rob_units_injective : Function.Injective homRobUnits :=
  Units.map_injective (algebraMap ℚ ℝ).injective

/-- The interface for the second example, inside ℝˣ and indexed by the Galois cohomology classes. -/
theorem hom_rob_squares_orbits :
    letI := homRobRange (P := HomRobSq ℚ) hom_rob_units_injective
    HomRationalOrbits homRobUnits.range
      (fun ξ : homRobKernel _ (homRobSquares.stab (1 : ℚˣ)) => homRobStab homRobUnits.range
        ((homRobSquares.embed hom_rob_units_injective).rep (1 : ℚˣ) ξ))
      (fun ξ γ => op γ • (homRobSquares.embed hom_rob_units_injective).rep (1 : ℚˣ) ξ) :=
  hom_rob_embedded_orbits homRobSquares hom_rob_units_injective (1 : ℚˣ)

end Squares

end Manin
