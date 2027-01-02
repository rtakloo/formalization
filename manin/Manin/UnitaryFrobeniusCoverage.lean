import Manin.UnitaryLocalTriviality
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.NumberField.Basic

/-! §20, Characters (v1 lines 5755–5762). Chebotarev supplies an unramified
prime outside any finite exceptional set for each class of a finite Galois
extension. The local comparison chooses a prime above it. The image of its
Frobenius then detects coboundaries on cyclic subgroups of the quotient.

The Galois realization, decomposition maps, archimedean cyclicity and local
pairing in the manuscript remain separate inputs. -/

namespace Manin

open NumberField IsDedekindDomain groupCohomology

universe u a b

variable {K E : Type u} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]

/-- Arithmetic Frobenius at a prime above `v`, acting on the residue field by the
power given by the absolute norm of `v`. -/
def UnitaryFrobeniusAt (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 E))
    (f : E ≃ₐ[K] E) : Prop :=
  let σ : 𝓞 E → 𝓞 E := fun x ↦ (f.restrictScalars ℤ).mapIntegralClosure x
  ∀ x : 𝓞 E, σ x - x ^ Nat.card (𝓞 K ⧸ v.asIdeal) ∈ w.asIdeal

/-- The infinitude consequence of Milne, *Class Field Theory* v4.03, V.3.23
and V.1.9. Each class has density its size divided by the group order among
base prime ideals. At every prime over a counted ideal the arithmetic
Frobenius belongs to that class. -/
def UnitaryClassChebotarev (K : Type u) [Field K] [NumberField K] : Prop :=
  ∀ (E : Type u) [Field E] [NumberField E] [Algebra K E] [IsGalois K E],
    ∀ g : E ≃ₐ[K] E, Set.Infinite {v : HeightOneSpectrum (𝓞 K) |
      v.asIdeal.ramificationIdxIn (𝓞 E) = 1 ∧
        ∀ w : HeightOneSpectrum (𝓞 E), w.asIdeal.LiesOver v.asIdeal →
          ∃ f : E ≃ₐ[K] E, IsConj f g ∧ UnitaryFrobeniusAt v w f}

variable {V : Type*} {G : Type a} [Group G]

/-- A finite Galois realization with local comparison at a chosen prime above
each unramified place outside a finite exceptional set. -/
def UnitaryFrobeniusRealization (K : Type u) [Field K] [NumberField K]
    (D : HeightOneSpectrum (𝓞 K) → Subgroup G) : Prop :=
  ∃ (E : Type u) (_ : Field E) (_ : NumberField E) (_ : Algebra K E) (_ : IsGalois K E)
    (π : (E ≃ₐ[K] E) →* G) (T : Set (HeightOneSpectrum (𝓞 K))),
    Function.Surjective π ∧ T.Finite ∧
      ∀ v ∉ T, v.asIdeal.ramificationIdxIn (𝓞 E) = 1 →
        ∃ w : HeightOneSpectrum (𝓞 E), w.asIdeal.LiesOver v.asIdeal ∧
          ∀ f : E ≃ₐ[K] E, UnitaryFrobeniusAt v w f → π f ∈ D v

variable {S : Set V} {i : HeightOneSpectrum (𝓞 K) → V}

/-- Lift a quotient element before choosing the class. The local comparison
can pick any prime above the resulting unramified base prime. -/
theorem unitary_frobenius_coverage (ht : UnitaryClassChebotarev K)
    (D : V → Subgroup G) (hi : ∀ v, i v ∈ S)
    (hr : UnitaryFrobeniusRealization K (D ∘ i)) :
    ∀ y : G, ∃ v ∈ S, ∃ f ∈ D v, IsConj f y := by
  obtain ⟨E, _, _, _, _, π, T, hπ, hT, hD⟩ := hr
  intro y
  obtain ⟨g, rfl⟩ := hπ y
  obtain ⟨v, ⟨he, hclass⟩, hv⟩ := (ht E g).exists_not_mem_finite hT
  obtain ⟨w, hw, hmem⟩ := hD v hv he
  obtain ⟨f, hf, hF⟩ := hclass w hw
  exact ⟨i v, hi v, π f, hmem f hF, π.map_isConj hf⟩

variable {M : Type b} [Finite G] [AddCommGroup M] [DistribMulAction G M]

/-- Finite-place coboundaries detect every cyclic subgroup of the quotient. -/
theorem unitary_frobenius_cyclic_restrictions (ht : UnitaryClassChebotarev K)
    {d : G → M} (hd : IsOneCocycle d) (D : V → Subgroup G) (hi : ∀ v, i v ∈ S)
    (hr : UnitaryFrobeniusRealization K (D ∘ i))
    (hlocal : ∀ v ∈ S, ∃ m : M, ∀ x ∈ D v, x • m - m = d x)
    (H : Subgroup G) (hH : IsCyclic H) : IsOneCoboundary (fun x : H ↦ d x) := by
  choose w hw F hF hconj using unitary_frobenius_coverage ht D hi hr
  exact unitary_cyclic_restrictions hd (fun y ↦ D (w y)) F hF (fun y ↦ ⟨y, hconj y⟩)
    (fun y ↦ hlocal (w y) (hw y)) H hH

/-- Transfer to all places, retaining the local tests at every place in `S`,
including ramified and exceptional places. -/
theorem unitary_frobenius_local_coboundary_iff (ht : UnitaryClassChebotarev K)
    {d : G → M} (hd : IsOneCocycle d) (D : V → Subgroup G) (hi : ∀ v, i v ∈ S)
    (hr : UnitaryFrobeniusRealization K (D ∘ i)) (hcyc : ∀ v ∉ S, IsCyclic (D v)) :
    (∀ v ∈ S, ∃ m : M, ∀ x ∈ D v, x • m - m = d x) ↔
      ∀ v, ∃ m : M, ∀ x ∈ D v, x • m - m = d x :=
  unitary_finite_local_coboundary_iff hd D S hcyc (unitary_frobenius_coverage ht D hi hr)

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [TopologicalSpace G] [DiscreteTopology G]
  [Finite M] [TopologicalSpace M] [DiscreteTopology M]

/-- Apply the Galois realization to the joint quotient of the action and
continuous cocycle constructed by `unitary_finite_cocycle_quotient`. -/
theorem unitary_continuous_frobenius_local_coboundary_iff (ht : UnitaryClassChebotarev K)
    {q : Γ →* G} {c : Γ → M} (hq : Continuous q) (hc : Continuous c)
    (h : ∀ x y, c (x * y) = q x • c y + c x)
    (D : V → Subgroup Γ) (hi : ∀ v, i v ∈ S) (hcyc : ∀ v ∉ S, IsCyclic (D v))
    (hr : ∀ {H : Type (max a b)} [Group H] [Finite H] [TopologicalSpace H]
      [DiscreteTopology H] (π : Γ →* H), Continuous π → Function.Surjective π →
        UnitaryFrobeniusRealization K (fun v ↦ (D (i v)).map π)) :
    (∀ v ∈ S, ∃ m : M, ∀ x ∈ D v, q x • m - m = c x) ↔
      ∀ v, ∃ m : M, ∀ x ∈ D v, q x • m - m = c x := by
  apply unitary_continuous_local_coboundary_iff hq hc h D S hcyc
  intro H _ _ _ _ π hπ hs
  exact unitary_frobenius_coverage ht (fun v ↦ (D v).map π) hi (hr π hπ hs)

end Manin
