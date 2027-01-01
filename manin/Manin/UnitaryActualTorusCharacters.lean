import Manin.UnitaryActualTorusFinite
import Manin.UnitaryActualBoundaryNorm
import Manin.UnitaryActualPrimeIndex
import Manin.UnitaryCommon

/-! §8, Lemmas 8.2 and 8.3 (v1 lines 2508–2660). The norm-one characters
are extended along the logarithmic section and pulled back by each boundary
map. The selected subgroup has principal pullbacks. For the other characters
the same construction retains the nonprincipal coordinates. The common omission
set concerns finite places of the base field, and the first-order terms use
the equal-norm part of each labelled prime fiber. -/

namespace Manin

open Additive Multiplicative NumberField IsDedekindDomain
open scoped Classical nonZeroDivisors

variable {I : Type} (K : I → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [DecidableEq I] {G A J : Type*} [CommGroup G] [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] (d : G →* A) (q : (∀ i, NarrowIdele (K i)) →ₜ* A)
    (hq : UnitaryBoundaryDiagonal K ≤ d.range.comap q.toMonoidHom)
    (M : (A ⧸ d.range) →ₜ* Multiplicative (J → ℝ))
    (σ : Multiplicative (J → ℝ) →ₜ* (A ⧸ d.range)) (hσ : ∀ u, M (σ u) = u)

/-- The complex-valued idèle character of the labelled boundary field. -/
noncomputable def unitaryTorusIdele (χ : Additive (M.toMonoidHom.ker →ₜ* Circle))
    (i : I) : NarrowIdele (K i) →* ℂ :=
  Circle.coeHom.comp (unitaryBoundaryCharacter K d q (unitaryTorusExtend M σ hσ χ).toMul i).toMonoidHom

include hq in
/-- The character factors through the idèle class group of its own field. -/
theorem unitary_torus_idele_descent (χ : Additive (M.toMonoidHom.ker →ₜ* Circle)) (i : I) :
    ∃ ξ : UnitaryClassGroup (K i) →* ℂ, Continuous ξ ∧ (∀ z, ‖ξ z‖ = 1) ∧
      ∀ x, ξ (QuotientGroup.mk x) = unitaryTorusIdele K d q M σ hσ χ i x := by
  let ψ := unitaryBoundaryClassCharacter K d q hq (unitaryTorusExtend M σ hσ χ).toMul i
  exact ⟨Circle.coeHom.comp ψ.toMonoidHom, continuous_subtype_val.comp (map_continuous ψ),
    fun z ↦ Circle.norm_coe (ψ z), fun _ ↦ rfl⟩

/-- All labelled pullbacks are principal exactly on the selected subgroup. -/
theorem unitary_torus_idele_selected_iff [Fintype I]
    (χ : Additive (M.toMonoidHom.ker →ₜ* Circle)) :
    χ ∈ unitaryTorusSelected M σ hσ (R := UnitaryBoundaryClass K)
      (unitaryBoundaryClassMap K d q hq) ↔
      ∀ i, unitaryTorusIdele K d q M σ hσ χ i = 1 := by
  rw [unitary_torus_selected_iff K d q hq M σ hσ χ]
  constructor
  · intro h i
    apply MonoidHom.ext
    intro x
    exact Circle.coe_eq_one.mpr (DFunLike.congr_fun (h i) (QuotientGroup.mk x))
  · intro h i
    apply ContinuousMonoidHom.ext
    intro z
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
    exact Circle.coe_eq_one.mp (DFunLike.congr_fun (h i) x)

include hq in
/-- The real section contains the image of each positive diagonal. This is
the section identity proved in A70 for the geometric cocharacter data. -/
theorem unitary_torus_idele_family
    (harch : ∀ i t, let x : A ⧸ d.range := QuotientGroup.mk (q (Pi.mulSingle i (unitaryArch (K i) t)))
      σ (M x) = x)
    {α : Type*} (f : α → Additive (M.toMonoidHom.ker →ₜ* Circle)) :
    ∀ a i, let χ := unitaryTorusIdele K d q M σ hσ (f a) i
      Continuous χ ∧ (∀ x, ‖χ x‖ = 1) ∧ (∀ x, χ (narrowDiagonal (K i) x) = 1) ∧
        ∀ t, χ (unitaryArch (K i) t) = 1 := by
  intro a i
  let ψ := (unitaryTorusExtend M σ hσ (f a)).toMul
  let θ := unitaryBoundaryCharacter K d q ψ i
  refine ⟨continuous_subtype_val.comp (map_continuous θ), fun x ↦ Circle.norm_coe (θ x),
    fun x ↦ Circle.coe_eq_one.mpr (unitary_boundary_character_diagonal K d q hq ψ i x), ?_⟩
  intro t
  let x : A ⧸ d.range := QuotientGroup.mk (q (Pi.mulSingle i (unitaryArch (K i) t)))
  have he : unitaryTorusNormalize M σ hσ x = 1 := by
    apply Subtype.ext
    change x / σ (M x) = 1
    rw [show σ (M x) = x from harch i t, div_self']
  change (↑((f a).toMul (unitaryTorusNormalize M σ hσ x)) : ℂ) = 1
  rw [he, map_one, Circle.coe_one]

variable (F : Type) [Field F] [NumberField F] [∀ i, Algebra F (K i)]

include hq in
/-- Both the character and the field label are retained in the finite union
of contractions. Every further enlargement preserves the original weights. -/
theorem unitary_torus_idele_support [Fintype I]
    (harch : ∀ i t, let x : A ⧸ d.range := QuotientGroup.mk (q (Pi.mulSingle i (unitaryArch (K i) t)))
      σ (M x) = x)
    {α : Type} [Fintype α] (f : α → Additive (M.toMonoidHom.ker →ₜ* Circle))
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ T, S ⊆ T ∧ ∀ U, T ⊆ U → ∀ a i,
      let χ := unitaryTorusIdele K d q M σ hσ (f a) i
      NarrowUnramified (primeModulus (K i) U) χ ∧
        ∀ (h : T ⊆ U) (P : PrimeToIdeal (primeModulus (K i) U)),
          narrowIdealWeight χ (unitaryRestrict (unitary_modulus_mono (K i) h) P) =
            narrowIdealWeight χ P := by
  let E := fun p : α × I ↦ K p.2
  let χ := fun p : α × I ↦ unitaryTorusIdele K d q M σ hσ (f p.1) p.2
  have H := unitary_torus_idele_family K d q hq M σ hσ harch f
  obtain ⟨T, hS, hT⟩ := unitary_common_support F E χ (fun p ↦ (H p.1 p.2).1)
    (fun p ↦ (H p.1 p.2).2.1) S
  exact ⟨T, hS, fun U hU a i ↦ ⟨hT U hU (a, i), fun h ↦
    unitary_nested_weight (unitary_modulus_mono (K i) h) (hT T (fun _ hv ↦ hv) (a, i))⟩⟩

omit [NumberField F] in
/-- For the finite group from A72 the initial set already suffices, and
every surviving ideal has weight one, including all prime powers. -/
theorem unitary_torus_selected_idele_family [Fintype I]
    [Finite (unitaryTorusSelected M σ hσ (R := UnitaryBoundaryClass K)
      (unitaryBoundaryClassMap K d q hq))]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∀ χ : unitaryTorusSelected M σ hσ (R := UnitaryBoundaryClass K)
        (unitaryBoundaryClassMap K d q hq), ∀ i,
      let ψ := unitaryTorusIdele K d q M σ hσ χ.val i
      Continuous ψ ∧ (∀ x, ‖ψ x‖ = 1) ∧ (∀ x, ψ (narrowDiagonal (K i) x) = 1) ∧
      (∀ t, ψ (unitaryArch (K i) t) = 1) ∧ ∀ U, S ⊆ U →
        NarrowUnramified (primeModulus (K i) U) ψ ∧
        ∀ P : PrimeToIdeal (primeModulus (K i) U), narrowIdealWeight ψ P = 1 := by
  intro χ i
  dsimp only
  rw [(unitary_torus_idele_selected_iff K d q hq M σ hσ χ.val).mp χ.property i]
  exact ⟨continuous_const, fun _ ↦ norm_one, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ _ ↦ ⟨fun _ _ _ _ _ _ ↦ rfl, fun P ↦ (unitary_weight _ P).trans rfl⟩⟩

/-- At a good place take the image of the integral torus as `H`. The
geometric valuation comparison supplies membership of the ratio in `H`,
and unramifiedness supplies triviality on `H`. -/
theorem unitary_torus_idele_contact
    (χ : Additive (M.toMonoidHom.ker →ₜ* Circle)) (i : I) (H : Subgroup A)
    (hH : ∀ z ∈ H, (unitaryTorusExtend M σ hσ χ).toMul (QuotientGroup.mk z) = 1)
    (a : A) (y : NarrowIdele (K i)) (hratio : a / q (Pi.mulSingle i y) ∈ H) :
    (↑((unitaryTorusExtend M σ hσ χ).toMul (QuotientGroup.mk a)) : ℂ) =
      unitaryTorusIdele K d q M σ hσ χ i y := by
  let ψ := (unitaryTorusExtend M σ hσ χ).toMul
  let f := ψ.toMonoidHom.comp (QuotientGroup.mk' d.range)
  have he : f (a / q (Pi.mulSingle i y)) = 1 := hH _ hratio
  rw [map_div, div_eq_one] at he
  exact congrArg Circle.coeHom he

section Geometry

variable {Γ B L : Type*} [Group Γ] [AddCommGroup B] [Fintype L]
    (ρ : Representation ℤ Γ B) (ev : UnitaryTorusCharacters ρ → A →ₜ* NarrowIdele F)
    (b : Basis J ℤ (UnitaryTorusCharacters ρ)) (r : UnitaryTorusCharacters ρ → G →* Fˣ)
    (hd : ∀ m x, ev m (d x) = narrowDiagonal F (r m x))
    (c : L → Multiplicative ℝ →ₜ* A) (k : L → UnitaryTorusCharacters ρ →+ ℤ)
    (η : I → L → ℝ)
    (hc : ∀ l m t, ev m (c l (ofAdd t)) =
      unitaryArch F (-t / (Module.finrank ℚ F : ℝ)) ^ (k l m))
    (harch : ∀ i t, q (Pi.mulSingle i (unitaryArch (K i) t)) =
      ∏ l, c l (ofAdd (-(Module.finrank ℚ F : ℝ) * t * η i l)))
    (R : (J → ℝ) →ₗ[ℝ] (L → ℝ))
    (hR : ∀ y, R (fun j ↦ ∑ l, y l * (k l (b j) : ℝ)) = y)
    (hsection : ∀ u, σ (ofAdd u) = unitaryTorusMeasureSection d c R u)
    (hs : ∀ u, unitaryTorusClassLog ev b d r hd (σ u) = u)

omit [∀ i, Algebra F (K i)] in
include hq hc harch hR hsection in
/-- The A70 cocharacter calculation supplies the section identity for
every norm-one character, including those outside the selected group. -/
theorem unitary_torus_idele_geometric
    (χ : Additive ((unitaryTorusClassLog ev b d r hd).toMonoidHom.ker →ₜ* Circle)) (i : I) :
    let ψ := unitaryTorusIdele K d q (unitaryTorusClassLog ev b d r hd) σ hs χ i
    Continuous ψ ∧ (∀ x, ‖ψ x‖ = 1) ∧ (∀ x, ψ (narrowDiagonal (K i) x) = 1) ∧
      ∀ t, ψ (unitaryArch (K i) t) = 1 :=
  unitary_torus_idele_family K d q hq (unitaryTorusClassLog ev b d r hd) σ hs
    (unitary_boundary_arch_section ρ ev K b d r hd q c k η hc harch R hR σ hsection)
    (fun _ : Unit ↦ χ) () i

end Geometry

section Primes

variable {U : Finset (HeightOneSpectrum (𝓞 F))} {V : ℕ → HeightOneSpectrum (𝓞 F)}
    (hV : Function.Injective V) (hcov : ∀ v, v ∉ U ↔ ∃ n, V n = v)

/-- Restrict the labelled prime bijection to primes of the same norm as
their contraction. The target consists of every degree-one branch once. -/
noncomputable def unitaryTorusPrimeIndex :
    {p : Σ i, PrimeAway (primeModulus (K i) U) //
      Ideal.absNorm p.2.val = Ideal.absNorm (p.2.val.under (𝓞 F))} ≃
    {x : Σ i, Σ n, (fieldRow (K i) hcov).primes n //
      (fieldRow (K x.1) hcov).degree x.2.1 x.2.2 = 1} :=
  (unitaryActualPrimeIndex K hV hcov).subtypeEquiv (by
    rintro ⟨i, P⟩
    let hQ := not_dvd_primeModulus_iff (K i) hcov
    let x := primeIndexEquiv hV hQ P
    change Ideal.absNorm P.val = Ideal.absNorm (P.val.under (𝓞 F)) ↔
      (V x.1).asIdeal.inertiaDeg x.2.val = 1
    rw [primeIndexEquiv_under hV hQ P, ← primeIndexEquiv_val hV hQ P]
    exact relativePrime_equal_norm_iff x.2.property)

/-- For an equal-norm prime the logarithmic shift is the base-place shift
and the normalized coefficient is the value at any uniformizer divided by
the base norm. The geometric comparison of the local phase is separate. -/
theorem unitary_torus_idele_prime_data
    (χ : Additive (M.toMonoidHom.ker →ₜ* Circle)) (i : I)
    (hu : NarrowUnramified (primeModulus (K i) U) (unitaryTorusIdele K d q M σ hσ χ i))
    (P : PrimeAway (primeModulus (K i) U))
    (hn : Ideal.absNorm P.val = Ideal.absNorm (P.val.under (𝓞 F)))
    (y : NarrowIdele (K i)) (hy : NarrowUniformizer P y) :
    let x := (unitaryTorusPrimeIndex K F hV hcov ⟨⟨i, P⟩, hn⟩).val.2
    let ψ := unitaryTorusIdele K d q M σ hσ χ i
    let r := arithmeticRow (not_dvd_primeModulus_iff (K i) hcov) (narrowIdealWeight ψ)
    P.val.under (𝓞 F) = (V x.1).asIdeal ∧ r.degree x.1 x.2 = 1 ∧
      rowLog (placeNorm V) r x.1 x.2 = Real.log (placeNorm V x.1) ∧
      rowWeight (placeNorm V) r x.1 x.2 = ψ y / (placeNorm V x.1 : ℂ) := by
  let ψ := fun j ↦ unitaryTorusIdele K d q M σ hσ χ j
  obtain ⟨hp, _, he, hl, hw⟩ := unitary_actual_prime_data K hV hcov
    (fun j ↦ narrowIdealWeight (ψ j)) i P
  let x := (unitaryActualPrimeIndex K hV hcov ⟨i, P⟩).2
  have hd : (arithmeticRow (not_dvd_primeModulus_iff (K i) hcov)
      (narrowIdealWeight (ψ i))).degree x.1 x.2 = 1 :=
    (unitaryTorusPrimeIndex K F hV hcov ⟨⟨i, P⟩, hn⟩).property
  rw [hd, pow_one] at he
  refine ⟨hp, hd, hl.trans (congrArg Real.log he.symm), hw.trans ?_⟩
  rw [unitary_weight_prime hu hy, ← he]
  rfl

end Primes

end Manin
