import Manin.UnitaryActualPrimeIndex
import Manin.UnitaryActualTorusCharacters
import Manin.UnitaryLiterature

/-! §8, Lemma 8.3 (v1 lines 2611–2660). The finite family may include
characters outside the selected group. All boundary coordinates are active.
We retain the original individual moduli and their weights on surviving
ideals. The local geometric comparison of a contact with the image of a
uniformizer, and the local measure error, are separate inputs. -/

namespace Manin

open NumberField IsDedekindDomain Filter Topology Additive Multiplicative
open scoped Classical nonZeroDivisors

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {U : Finset (HeightOneSpectrum (𝓞 F))} {V : ℕ → HeightOneSpectrum (𝓞 F)}
    (hV : Function.Injective V) (hcov : ∀ v, v ∉ U ↔ ∃ n, V n = v)

/-- The given modulus controls unramified support. Keep the individual local
depths as well, so that the same kernels work after any enlargement. -/
def UnitaryTorusConductor (C : (Ideal (𝓞 E))⁰) (n : HeightOneSpectrum (𝓞 E) → ℕ)
    (χ : NarrowIdele E →* ℂ) : Prop :=
  NarrowUnramified C χ ∧
    ∀ v, 0 < n v ∧ ∀ x : (v.adicCompletion E)ˣ,
      Valued.v (x.val - 1) ≤ Multiplicative.ofAdd (-(n v : ℤ)) → χ (unitaryLocal v x) = 1

/-- The comparison at one boundary coordinate. The original modulus and
local depth data are retained with the surviving ideal weights. -/
def UnitaryTorusWindow (U : Finset (HeightOneSpectrum (𝓞 F)))
    (C : (Ideal (𝓞 E))⁰) (n : HeightOneSpectrum (𝓞 E) → ℕ) (χ : NarrowIdele E →* ℂ) : Prop :=
  let Q := primeModulus E U
  UnitaryTorusConductor C n χ ∧ NarrowUnramified Q χ ∧
  (∃ h : UnitaryNested C Q, ∀ I : PrimeToIdeal Q,
    narrowIdealWeight χ (unitaryRestrict h I) = narrowIdealWeight χ I) ∧
  rayResidue Q (fullZetaResidue E) = fullZetaResidue E * ∏ v ∈ U, (extensionZeta E v)⁻¹ ∧
  (χ ≠ 1 → UnitaryTate Q χ) ∧ UnitaryWindowResult Q χ

include hV in
/-- The norm-window limits give the exact Euler row used by the box theorem.
The ordinary count is available even when the twist is nonprincipal. -/
theorem unitary_torus_window_row {C : (Ideal (𝓞 E))⁰} {n : HeightOneSpectrum (𝓞 E) → ℕ}
    {χ : NarrowIdele E →* ℂ} (hw : UnitaryTorusWindow U C n χ) (hn : ∀ x, ‖χ x‖ = 1)
    (hz : UnitaryVoight E) (hk : UnitaryKato) :
    let Q := primeModulus E U
    ValidRow (placeNorm V)
      (arithmeticRow (not_dvd_primeModulus_iff E hcov) (narrowIdealWeight χ))
      (if χ = 1 then (rayResidue Q (fullZetaResidue E) : ℂ) else 0) := by
  let Q := primeModulus E U
  have hcnt : Tendsto (fun X : ℝ ↦ ((normWindow Q X).card : ℝ) / X)
      atTop (𝓝 (rayResidue Q (fullZetaResidue E))) := by
    apply tendsto_ofReal_iff.mp
    simpa only [unitary_weight, MonoidHom.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one,
      Complex.ofReal_div, Complex.ofReal_natCast, Function.comp_def] using
      (unitary_trivial_windows Q (unitary_voight_apply hz) (unitary_kato_apply hk)).1
  have hb (I : PrimeToIdeal Q) := (unitary_weight_norm hn I).le
  exact validRow_arithmetic hV hcov hb
    (eulerCoordinate_ideal (unitary_weight_multiplicative χ) hb hcnt hw.2.2.2.2.2.1)

variable {I : Type} (K : I → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, Algebra F (K i)] [Fintype I] [DecidableEq I]
    {G A J : Type*} [CommGroup G] [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] (d : G →* A) (q : (∀ i, NarrowIdele (K i)) →ₜ* A)
    (hq : UnitaryBoundaryDiagonal K ≤ d.range.comap q.toMonoidHom)
    (M : (A ⧸ d.range) →ₜ* Multiplicative (J → ℝ))
    (σ : Multiplicative (J → ℝ) →ₜ* (A ⧸ d.range)) (hσ : ∀ u, M (σ u) = u)

/-- At each equal-norm branch the geometric contact differs from the
image of a uniformizer by an element of the supplied integral subgroup.
Triviality there gives the coefficient in the first-order prediction.
The mass at zero is normalized as in (solmeas). -/
theorem unitary_torus_first_contact (θ : Additive (M.toMonoidHom.ker →ₜ* Circle))
    (hu : ∀ i, NarrowUnramified (primeModulus (K i) U) (unitaryTorusIdele K d q M σ hσ θ i))
    (a : ∀ i, PrimeAway (primeModulus (K i) U) → A)
    (H : ∀ i, PrimeAway (primeModulus (K i) U) → Subgroup A)
    (hH : ∀ i P, ∀ z ∈ H i P, (unitaryTorusExtend M σ hσ θ).toMul (QuotientGroup.mk z) = 1)
    (hratio : ∀ i (P : PrimeAway (primeModulus (K i) U)),
      Ideal.absNorm P.val = Ideal.absNorm (P.val.under (𝓞 F)) →
      ∀ x, NarrowUniformizer P x → a i P / q (Pi.mulSingle i x) ∈ H i P)
    (n : ℕ) :
    let χ := unitaryTorusIdele K d q M σ hσ θ
    let phase := fun i P ↦ (↑((unitaryTorusExtend M σ hσ θ).toMul
      (QuotientGroup.mk (a i P))) : ℂ)
    firstContact (placeNorm V) (fun i ↦ arithmeticRow (not_dvd_primeModulus_iff (K i) hcov)
      (narrowIdealWeight (χ i))) n =
      atomMeasure 0 1 + ∑ i, ∑ P : (fieldRow (K i) hcov).primes n,
        let R := primeAwayOfOver (not_dvd_primeModulus_iff (K i) hcov) ⟨n, P⟩
        if Ideal.absNorm R.val = Ideal.absNorm (V n).asIdeal then
          atomMeasure (Pi.single i (Real.log (placeNorm V n)))
            (phase i R / (placeNorm V n : ℂ)) else 0 := by
  let χ := unitaryTorusIdele K d q M σ hσ θ
  let t := fun i ↦ IdealTwist.twisted (q := primeModulus (K i) U) (narrowIdealWeight (χ i))
  refine (unitary_actual_first_contact K hcov t n).trans ?_
  refine congrArg (atomMeasure 0 1 + ·) (Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun P _ ↦ ?_)
  let R := primeAwayOfOver (not_dvd_primeModulus_iff (K i) hcov) ⟨n, P⟩
  change (if Ideal.absNorm R.val = Ideal.absNorm (V n).asIdeal then
    atomMeasure _ (narrowIdealWeight (χ i) (primeToIdealOfPrime R) / _) else 0) = _
  dsimp only
  split
  · rename_i he
    have hb : R.val.under (𝓞 F) = (V n).asIdeal := P.property.2.over.symm
    obtain ⟨x, hx⟩ := narrow_uniformizer_exists R
    have hp := unitary_torus_idele_contact K d q M σ hσ θ i (H i R) (hH i R)
      (a i R) x (hratio i R (by rw [hb]; exact he) x hx)
    rw [unitary_weight_prime (hu i) hx, ← hp]
  · rfl

variable
    (harch : ∀ i t,
      let x : A ⧸ d.range := QuotientGroup.mk (q (Pi.mulSingle i (unitaryArch (K i) t)))
      σ (M x) = x)
    (hz : ∀ i, UnitaryVoight (K i))
    (hl : ∀ i (v : HeightOneSpectrum (𝓞 (K i))),
      IsCompact (v.adicCompletionIntegers (K i) : Set (v.adicCompletion (K i))))
    (hJ : ∀ i, UnitaryGeneralTate (K i)) (hk : UnitaryKato)

include hq harch hz hl hJ hk in
/-- Apply the simultaneous theorem to the product of the character and field
labels. A common enlargement covers all supplied individual moduli. The
selected characters have only the residue branch. Every other character has
at least one coordinate with zero limit. -/
theorem unitary_torus_idele_windows {α : Type} [Fintype α]
    (f : α → Additive (M.toMonoidHom.ker →ₜ* Circle))
    (C : ∀ (_ : α) i, (Ideal (𝓞 (K i)))⁰)
    (n : ∀ (_ : α) i, HeightOneSpectrum (𝓞 (K i)) → ℕ)
    (hu : ∀ a i, UnitaryTorusConductor (C a i) (n a i) (unitaryTorusIdele K d q M σ hσ (f a) i))
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ T, S ⊆ T ∧ ∀ U, T ⊆ U → ∀ a,
      (∀ i, UnitaryTorusWindow U (C a i) (n a i) (unitaryTorusIdele K d q M σ hσ (f a) i)) ∧
      (f a ∈ unitaryTorusSelected M σ hσ (R := UnitaryBoundaryClass K)
        (unitaryBoundaryClassMap K d q hq) ↔
        ∀ i, unitaryTorusIdele K d q M σ hσ (f a) i = 1) := by
  let E := fun p : α × I ↦ K p.2
  let ψ := fun p : α × I ↦ unitaryTorusIdele K d q M σ hσ (f p.1) p.2
  have H := unitary_torus_idele_family K d q hq M σ hσ harch f
  obtain ⟨R, hR, hC⟩ := unitary_common_cover F E (fun p ↦ C p.1 p.2) S
  obtain ⟨T, hT, hw⟩ := unitary_simultaneous_of_literature F E ψ
    (fun p ↦ (H p.1 p.2).1) (fun p ↦ (H p.1 p.2).2.1)
    (fun p ↦ (H p.1 p.2).2.2.1) (fun p ↦ (H p.1 p.2).2.2.2)
    (fun p ↦ hz p.2) (fun p ↦ hl p.2) (fun p ↦ hJ p.2) hk R
  refine ⟨T, hR.trans hT, fun U hU a ↦ ⟨fun i ↦ ?_,
    unitary_torus_idele_selected_iff K d q hq M σ hσ (f a)⟩⟩
  obtain ⟨hm, hr, ht, hn, he⟩ := hw U hU (a, i)
  let h := hC U (hT.trans hU) (a, i)
  refine ⟨hu a i, hm, ⟨h, unitary_nested_weight h (hu a i).1⟩, hr, ht, ?_⟩
  unfold UnitaryWindowResult
  by_cases hχ : unitaryTorusIdele K d q M σ hσ (f a) i = 1
  · simpa only [if_pos hχ] using he hχ
  · simpa only [if_neg hχ] using hn hχ

include hq harch hz hl hJ hk in
/-- A single arbitrary Fourier character needs no prescribed modulus. Its
initial support is chosen before applying the simultaneous comparison. -/
theorem unitary_torus_idele_window (θ : Additive (M.toMonoidHom.ker →ₜ* Circle))
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ (R T : Finset (HeightOneSpectrum (𝓞 F))) (n : ∀ i, HeightOneSpectrum (𝓞 (K i)) → ℕ),
      S ⊆ R ∧ R ⊆ T ∧ ∀ U, T ⊆ U →
      (∀ i, UnitaryTorusWindow U (primeModulus (K i) R) (n i)
        (unitaryTorusIdele K d q M σ hσ θ i)) ∧
      (θ ∈ unitaryTorusSelected M σ hσ (R := UnitaryBoundaryClass K)
        (unitaryBoundaryClassMap K d q hq) ↔
        ∀ i, unitaryTorusIdele K d q M σ hσ θ i = 1) := by
  let f := fun _ : Unit ↦ θ
  have H := unitary_torus_idele_family K d q hq M σ hσ harch f
  choose n hn using fun i v ↦ unitaryLocal_conductor v (H () i).1 (H () i).2.1
  obtain ⟨R, hR, hu⟩ := unitary_torus_idele_support K d q hq M σ hσ F harch f S
  obtain ⟨T, hT, hw⟩ := unitary_torus_idele_windows K d q hq M σ hσ harch hz hl hJ hk f
    (fun _ i ↦ primeModulus (K i) R) (fun _ ↦ n)
    (fun a i ↦ ⟨(hu R (Finset.Subset.refl R) a i).1, hn i⟩) R
  exact ⟨R, T, n, hR, hT, fun U hU ↦ hw U hU ()⟩

include hq harch hz hl hJ hk in
/-- For the finite subgroup of Lemma 8.2 every boundary pullback is principal.
The unit ideal is an admissible original modulus, and the two means at each
label have the deleted residue for every further common enlargement. -/
theorem unitary_torus_selected_windows
    [Finite (unitaryTorusSelected M σ hσ (R := UnitaryBoundaryClass K)
      (unitaryBoundaryClassMap K d q hq))]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    let B := unitaryTorusSelected M σ hσ (R := UnitaryBoundaryClass K)
      (unitaryBoundaryClassMap K d q hq)
    ∃ T, S ⊆ T ∧ ∀ U, T ⊆ U → ∀ (θ : B) i,
      let ψ := unitaryTorusIdele K d q M σ hσ θ.val i
      let Q := primeModulus (K i) U
      UnitaryTorusWindow U 1 (fun _ ↦ 1) ψ ∧
      (∀ P : PrimeToIdeal Q, narrowIdealWeight ψ P = 1) ∧
      Tendsto (fun X : ℝ ↦ (∑ P ∈ normWindow Q X, narrowIdealWeight ψ P) / (X : ℂ))
        atTop (𝓝 (rayResidue Q (fullZetaResidue (K i)) : ℂ)) ∧
      Tendsto (fun X : ℝ ↦ (∑ P ∈ normWindow Q X, star (narrowIdealWeight ψ P)) / (X : ℂ))
        atTop (𝓝 (rayResidue Q (fullZetaResidue (K i)) : ℂ)) := by
  let B := unitaryTorusSelected M σ hσ (R := UnitaryBoundaryClass K)
    (unitaryBoundaryClassMap K d q hq)
  letI := Fintype.ofFinite B
  have he (θ : B) := (unitary_torus_idele_selected_iff K d q hq M σ hσ θ.val).mp θ.property
  have hu (θ : B) (i : I) :
      UnitaryTorusConductor 1 (fun _ ↦ 1) (unitaryTorusIdele K d q M σ hσ θ.val i) := by
    rw [he θ i]
    exact ⟨fun _ _ _ _ _ _ ↦ rfl, fun _ ↦ ⟨Nat.one_pos, fun _ _ ↦ rfl⟩⟩
  let e := (Fintype.equivFin B).symm
  obtain ⟨T, hT, hw⟩ := unitary_torus_idele_windows K d q hq M σ hσ harch hz hl hJ hk
    (fun a ↦ (e a).val) (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun a ↦ hu (e a)) S
  refine ⟨T, hT, fun U hU θ i ↦ ?_⟩
  obtain ⟨a, rfl⟩ := e.surjective θ
  have h := (hw U hU a).1 i
  refine ⟨h, fun P ↦ ?_, ?_⟩
  · rw [he (e a) i, unitary_weight]
    rfl
  · simpa only [UnitaryWindowResult, if_pos (he (e a) i)] using h.2.2.2.2.2

end Manin
