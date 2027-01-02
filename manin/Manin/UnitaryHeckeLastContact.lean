import Manin.UnitaryHeckeHaarUniform
import Manin.UnitaryContactConvolution

/-! Provisional A177. arXiv:2612.37749v1, §31, lines 7220–7243, 7246–7253,
7272–7278 and §32, lines 7499–7515. For one last contact, the split level
factorization supplies transitivity of the reduced covering subgroup. Left
invariance gives the contact average on the finite orbit. The reduction action
and the geometric insertion identity are inputs. The weights here are indexed
by double cosets. The individual contact law is grouped separately. -/

namespace Manin

open MeasureTheory

variable {U V K L D : Type} [Group U] [Group V] [Group K] [Group L] [MulAction L D]

/-- If the torus fixes the base contact, the reduced covering subgroup reaches
every contact in the level orbit. -/
theorem unitary_hecke_contact_transitive (π : U →* K) (t : V →* K) (red : K →* L)
    (H : Subgroup L) (c : D) (hfactor : Function.Surjective (fun z : U × V ↦ π z.1 * t z.2))
    (hfix : ∀ v, red (t v) • c = c) (hcover : ∀ u, red (π u) ∈ H)
    (horbit : Function.Surjective (fun k ↦ red k • c)) :
    MulAction.IsPretransitive H D := by
  have hreach (d : D) : ∃ h : H, h • c = d := by
    obtain ⟨k, rfl⟩ := horbit d
    obtain ⟨⟨u, v⟩, rfl⟩ := hfactor k
    refine ⟨⟨red (π u), hcover u⟩, ?_⟩
    change red (π u) • c = red (π u * t v) • c
    rw [map_mul, mul_smul, hfix]
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨h, rfl⟩ := hreach x
  obtain ⟨g, rfl⟩ := hreach y
  exact ⟨g * h⁻¹, by rw [mul_smul, inv_smul_smul]⟩

variable [MeasurableSpace K] {μK : Measure K}
  [IsProbabilityMeasure μK] [μK.IsMulLeftInvariant]

/-- Left translations identify the masses of the measurable fibers of the orbit
map. The probability normalization gives the uniform average on the contacts. -/
theorem unitary_hecke_contact_average [MeasurableMul K] [Fintype D] (red : K →* L) (c : D)
    (horbit : Function.Surjective (fun k ↦ red k • c))
    (hmeas : ∀ d, MeasurableSet {k | red k • c = d}) (f : D → ℝ) :
    (∫ k, f (red k • c) ∂μK) = (∑ d, f d) / Fintype.card D := by
  classical
  letI : Nonempty D := ⟨c⟩
  let S := fun d ↦ {k | red k • c = d}
  have hmass (d : D) : μK.real (S d) = μK.real (S c) := by
    obtain ⟨k, hk⟩ := horbit d
    have he : (k * ·) ⁻¹' S d = S c := by
      ext x
      change red (k * x) • c = d ↔ red x • c = c
      rw [map_mul, mul_smul, ← hk]
      exact (MulAction.toPerm (red k)).injective.eq_iff
    rw [← he]
    exact ((measurePreserving_mul_left μK k).measureReal_preimage
      (hmeas d).nullMeasurableSet).symm
  have hsum (g : D → ℝ) : (∫ k, g (red k • c) ∂μK) = μK.real (S c) * ∑ d, g d := by
    let F := fun d ↦ (S d).indicator (fun _ ↦ g d)
    have he : (fun k ↦ g (red k • c)) = fun k ↦ ∑ d, F d k := by
      funext k
      simp [F, S, Set.indicator]
    have hi (d : D) : Integrable (F d) μK := (integrable_const _).indicator (hmeas d)
    rw [he, integral_finset_sum _ (fun d _ ↦ hi d), Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    unfold F
    rw [integral_indicator_const _ (hmeas d), hmass, smul_eq_mul]
  have htotal : μK.real (S c) * (Fintype.card D : ℝ) = 1 := by
    simpa using (hsum (fun _ ↦ 1)).symm
  rw [hsum, eq_div_iff (by positivity), mul_right_comm, htotal, one_mul]

variable {H G X A : Type} [Group H] [Group G] [MeasurableSpace U] [MeasurableSpace V]
  [TopologicalSpace U] [Fintype A]

/-- For the double-coset weights, the weighted counting average of the inserted
tests is the Hecke mixture at the recorded point. The frame identity
identifies the action of a level element with insertion at its reduced contact. -/
theorem unitary_hecke_last_contact [MeasurableMul K] {cover : G →* H} {q : ℕ}
    (localData : A → UnitaryHeckeSplitLocal U V K H G cover q)
    (red : K →* L) (Hplus : Subgroup L) (D : A → Type)
    [∀ a, Fintype (D a)] [∀ a, MulAction L (D a)]
    (c : ∀ a, D a) (hfix : ∀ a v, red ((localData a).t v) • c a = c a)
    (hcover : ∀ a u, red ((localData a).π u) ∈ Hplus)
    (horbit : ∀ a, Function.Surjective (fun k ↦ red k • c a))
    (hmeas : ∀ a d, MeasurableSet {k | red k • c a = d})
    (insert : ∀ a, D a → X) (point : A → K → X)
    (hframe : ∀ a k, point a k = insert a (red k • c a))
    (x : X) (φ : X → ℝ) (ξ : A → ℝ) (T : (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (op : A → (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (hoperator : ∀ a, op a φ x = ∫ k, φ (point a k) ∂μK)
    (hmix : T φ x = ∑ a, ξ a * op a φ x) :
    (∀ a, MulAction.IsPretransitive Hplus (D a)) ∧
      (∑ a, ξ a * ((∑ d, φ (insert a d)) / Fintype.card (D a))) = T φ x := by
  refine ⟨fun a ↦ unitary_hecke_contact_transitive (localData a).π (localData a).t
    red Hplus (c a) (localData a).factorization (hfix a) (hcover a) (horbit a), ?_⟩
  rw [hmix]
  refine Finset.sum_congr rfl fun a _ ↦ congrArg (ξ a * ·) ?_
  rw [hoperator, ← unitary_hecke_contact_average (μK := μK) red (c a) (horbit a)
    (hmeas a) (fun d ↦ φ (insert a d))]
  simp_rw [hframe]

/-- Commutation with the representative turns the torus action into right
multiplication by a level element, which fixes the right coset. -/
theorem unitary_hecke_contact_torus_fix {cover : G →* H} {q : ℕ}
    (localData : UnitaryHeckeSplitLocal U V K H G cover q) (red : K →* L)
    (coset : H → D)
    (hact : ∀ k, red k • coset localData.a = coset (localData.k k * localData.a))
    (hright : ∀ k, coset (localData.a * localData.k k) = coset localData.a)
    (v : V) : red (localData.t v) • coset localData.a = coset localData.a := by
  rw [hact, localData.commute, hright]

/-- At each retained record the insertion uses the chosen archimedean frame
and state. The adelic translation and the frame identity are given before
averaging. The coset map records the right coset of the local representative. -/
theorem unitary_hecke_recorded_contact [MeasurableMul K] {cover : G →* H} {q : ℕ}
    {R F S : Type} [Group F]
    (localData : A → UnitaryHeckeSplitLocal U V K H G cover q)
    (red : K →* L) (Hplus : Subgroup L) (D : A → Type)
    [∀ a, Fintype (D a)] [∀ a, MulAction L (D a)]
    (coset : ∀ a, H → D a)
    (hact : ∀ a k, red k • coset a (localData a).a =
      coset a ((localData a).k k * (localData a).a))
    (hright : ∀ a k, coset a ((localData a).a * (localData a).k k) = coset a (localData a).a)
    (hcover : ∀ a u, red ((localData a).π u) ∈ Hplus)
    (horbit : ∀ a, Function.Surjective (fun k ↦ coset a ((localData a).k k * (localData a).a)))
    (hmeas : ∀ a d, MeasurableSet {k | coset a ((localData a).k k * (localData a).a) = d})
    (frame : R → F) (state : R → S) (point : F → S → X)
    (shift : S → ∀ a, D a → F) (next : S → ∀ a, D a → S)
    (translate : X → A → H → X)
    (hframe : ∀ r a k,
      translate (point (frame r) (state r)) a ((localData a).k k * (localData a).a) =
      let d := coset a ((localData a).k k * (localData a).a)
      point (frame r * shift (state r) a d) (next (state r) a d))
    (φ : X → ℝ) (ξ : A → ℝ) (T : (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (op : A → (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (hoperator : ∀ r a, op a φ (point (frame r) (state r)) =
      ∫ k, φ (translate (point (frame r) (state r)) a
        ((localData a).k k * (localData a).a)) ∂μK)
    (hmix : ∀ r, T φ (point (frame r) (state r)) =
      ∑ a, ξ a * op a φ (point (frame r) (state r))) :
    (∀ a, MulAction.IsPretransitive Hplus (D a)) ∧
      ∀ r, (∑ a, ξ a * ((∑ d, φ (point (frame r * shift (state r) a d)
        (next (state r) a d))) / Fintype.card (D a))) = T φ (point (frame r) (state r)) := by
  have hfix a := unitary_hecke_contact_torus_fix (localData a) red (coset a) (hact a) (hright a)
  have hsurj (a : A) : Function.Surjective (fun k ↦ red k • coset a (localData a).a) := by
    simp_rw [hact]
    exact horbit a
  refine ⟨fun a ↦ unitary_hecke_contact_transitive (localData a).π (localData a).t red Hplus
    (coset a (localData a).a) (localData a).factorization (hfix a) (hcover a) (hsurj a), ?_⟩
  intro r
  refine (unitary_hecke_last_contact localData red Hplus D (fun a ↦ coset a (localData a).a)
    hfix hcover hsurj ?_ (fun a d ↦ point (frame r * shift (state r) a d) (next (state r) a d))
    (fun a k ↦ translate (point (frame r) (state r)) a ((localData a).k k * (localData a).a))
    ?_ (point (frame r) (state r)) φ ξ T op (hoperator r) (hmix r)).2
  · intro a d
    simp_rw [hact]
    exact hmeas a d
  · intro a k
    rw [hact]
    exact hframe r a k

end Manin
