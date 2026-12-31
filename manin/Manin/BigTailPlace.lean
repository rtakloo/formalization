import Manin.BigApplication
import Manin.BigBase
import Manin.ArithmeticRows
import Manin.PrimeFibers

/-! Theorem 10.1, Step 1. Single out one good place of the original
Haar measure. The tail integral there equals the weighted mass over
the complement of the integral part of the base. -/

namespace Manin

open MeasureTheory Set Filter Asymptotics IsDedekindDomain
open scoped ENNReal NumberField

variable {J : Type*} [Fintype J] [Nonempty J] (ℓ κ : J → ℝ)

section Place

variable {N : Type*} [Group N] [MeasurableSpace N] {M : Subgroup N}
    [MeasurableSpace (BigQuotient M)] (d : BigIntegralBase κ M)

noncomputable def bigTailMass : ℝ :=
  (bigWeighted ℓ κ d.η d.u).real (bigProjection M ⁻¹' d.U)ᶜ

theorem big_tail_integral (hℓ : ∀ j, 0 < ℓ j) :
    (∫⁻ x in (bigProjection M ⁻¹' d.U)ᶜ,
      ENNReal.ofReal ((Real.exp (∑ j, ℓ j * d.u x j)) ^ (-bigA ℓ κ)) ∂d.dg) =
      ENNReal.ofReal (bigTailMass ℓ κ d) := by
  letI : IsFiniteMeasure d.η := d.finite
  letI : IsFiniteMeasure (bigWeighted ℓ κ d.η d.u) :=
    big_weighted_finite ℓ κ d.η d.u hℓ d.nonneg
  rw [bigTailMass,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),
    d.form,big_weighted_height ℓ κ d.u d.dg d.meas,bumpMeasure,
    withDensity_apply _ (d.projectionMeas d.baseMeas).compl]

variable {G Z Y : Type*} [MeasurableSpace G] [MeasurableSpace Z]
    {μ : Measure G} {ν : Measure Z} [SFinite ν] {e : G → N × Z}
    {h : Z → ℝ} {H : G → ℝ} {π : G → Y} {U : Set Y} {w : ℝ}

/-- The local projection only has to detect integrality. The second
factor carries the product of the remaining local heights. -/
noncomputable def big_tail_place (hℓ : ∀ j, 0 < ℓ j)
    (he : Measurable e) (hlaw : μ.map e = d.dg.prod ν) (hh : Measurable h)
    (hH : ∀ g, H g = Real.exp (∑ j, ℓ j * d.u (e g).1 j) * h (e g).2)
    (hπ : ∀ g, π g ∈ U ↔ bigProjection M (e g).1 ∈ d.U)
    (hw : bigTailMass ℓ κ d ≤ w) :
    BigPlace μ (bigBall H) (π ⁻¹' Uᶜ) (bigA ℓ κ) w := by
  let L := fun x : N => Real.exp (∑ j, ℓ j * d.u x j)
  have hm : Measurable L :=
    (show Continuous (fun z : J → ℝ => Real.exp (∑ j, ℓ j * z j)) by
      fun_prop).measurable.comp d.meas
  refine {
    X := N
    Z := Z
    localMass := d.dg
    rest := ν
    g := e
    mg := he
    law := hlaw
    H := L
    h := h
    D := fun B => {t | L t.1 * h t.2 ≤ B}
    md := fun _ => measurableSet_le
      ((hm.comp measurable_fst).mul (hh.comp measurable_snd)) measurable_const
    height := fun _ _ _ => Iff.rfl
    ball := ?_
    U := (d.K : Set N)
    mass := d.cellMass
    unit := ?_
    S := (bigProjection M ⁻¹' d.U)ᶜ
    bad := ?_
    ms := (d.projectionMeas d.baseMeas).compl
    lower := ?_
    localTail := (big_tail_integral ℓ κ d hℓ).le.trans (ENNReal.ofReal_le_ofReal hw) }
  · intro B
    ext g
    change L (e g).1 * h (e g).2 ≤ B ↔ H g ≤ B
    simp only [hH g,L]
  · intro x hx
    simp [L,d.zero x hx]
  · ext g
    exact not_congr (hπ g).symm
  · intro x _
    exact Real.one_le_exp_iff.mpr (Finset.sum_nonneg fun j _ =>
      mul_nonneg (hℓ j).le (d.nonneg x j))

end Place

section Family

variable {K : Type} [Field K] [NumberField K] {V : ℕ → HeightOneSpectrum (𝓞 K)}
    {N : ℕ → Type*} [∀ i, Group (N i)] [∀ i, MeasurableSpace (N i)]
    {M : ∀ i, Subgroup (N i)} [∀ i, MeasurableSpace (BigQuotient (M i))]
    (d : ∀ i, BigIntegralBase κ (M i)) {ε : ℝ}

/-- The bad-base estimate from the local comparison supplies the
summable tail. No weight is needed on the exceptional block. -/
theorem big_tail_weights {A Ω : Type*} [Finite A] (e : (A ⊕ ℕ) ≃ Ω)
    (hV : Function.Injective V) (hε : 0 < ε)
    (hbad : (fun i => (bigWeighted ℓ κ (d i).η (d i).u).real
      (bigProjection (M i) ⁻¹' (d i).U)ᶜ) =O[atTop]
        (fun i => placeNorm V i ^ (-(1 + ε)))) :
    ∃ w : Ω → ℝ, (∀ v, 0 ≤ w v) ∧ Summable w ∧
      ∀ i, w (e (.inr i)) = bigTailMass ℓ κ (d i) := by
  have hs : Summable (fun i => bigTailMass ℓ κ (d i)) :=
    summable_of_isBigO_nat (summable_prime_absNorm_rpow hV hε) hbad
  let w := fun v => Sum.elim (fun _ : A => (0 : ℝ)) (fun i => bigTailMass ℓ κ (d i)) (e.symm v)
  have hw (i : ℕ) : w (e (.inr i)) = bigTailMass ℓ κ (d i) := by simp [w]
  refine ⟨w,?_,?_,hw⟩
  · intro v
    obtain ⟨v,rfl⟩ := e.surjective v
    rcases v with a | i
    · simp [w]
    · rw [hw]
      exact measureReal_nonneg
  · apply e.summable_iff.mp
    exact Summable.sum _ (summable_of_finite_support (Set.toFinite _))
      (hs.congr fun i => (hw i).symm)

end Family

end Manin
