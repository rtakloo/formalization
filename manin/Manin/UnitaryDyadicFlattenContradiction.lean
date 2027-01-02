import Manin.UnitaryDyadicConvolution
import Manin.UnitaryDyadicSupportApplication
import Manin.UnitaryDyadicFlattenSymmetrize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Provisional A206, §29 (v1 lines 6873–6905). Numeric consequences
of a separately supplied Bourgain–Gamburd flattening output. The source
is Breuillard, *Approximate subgroups and super-strong approximation*,
arXiv:1407.3158, Definition 4.2 and Lemma 3.8 (the numbering cited by the
manuscript). The input must provide a symmetric approximate subgroup,
translate mass and growth inequalities with their absolute exponent `c`.
The application to the actual finite reduction group, together with
full-group lifting from sixfold support, remains separate. -/

namespace Manin

open Finset Real
open scoped Classical Pointwise

variable {E R : Type} [Group E] [Fintype E] [Group R]
  [DecidableEq R]

/-- A finite test set has mass at most its number of occupied reduction
fibers times a uniform bound on every full fiber. -/
theorem unitary_reduction_mass_le_card (red : E →* R) (μ : E → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (T : Finset E) (C : ℝ)
    (hcap : ∀ r : R, unitaryResiduePush red μ r ≤ C) :
    ∑ x ∈ T, μ x ≤ ((T.image red).card : ℝ) * C := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (t := T.image red) (fun x hx ↦ Finset.mem_image_of_mem red hx) μ]
  calc
    ∑ r ∈ T.image red, ∑ x ∈ T.filter (fun x ↦ red x = r), μ x
        ≤ ∑ r ∈ T.image red, unitaryResiduePush red μ r := by
          apply Finset.sum_le_sum
          intro r hr
          unfold unitaryResiduePush
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (by
              intro x hx
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
            (fun x _ _ ↦ hμ x)
    _ ≤ ∑ _r ∈ T.image red, C := by
      exact Finset.sum_le_sum fun r _ ↦ hcap r
    _ = ((T.image red).card : ℝ) * C := by simp

/-- Translation of a finite source set preserves the number of occupied
reduction fibers, including for a noninjective reduction homomorphism. -/
theorem unitary_reduction_translate_mass (red : E →* R) (μ : E → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (S : Finset E) (y : E) (C : ℝ)
    (hcap : ∀ r : R, unitaryResiduePush red μ r ≤ C) :
    ∑ s ∈ S, μ (s * y) ≤ ((S.image red).card : ℝ) * C := by
  classical
  let T := S.image (fun s ↦ s * y)
  have hinj : Function.Injective (fun s : E ↦ s * y) :=
    fun a b h ↦ mul_right_cancel h
  have hmass : (∑ s ∈ S, μ (s * y)) = ∑ t ∈ T, μ t := by
    exact (Finset.sum_image hinj.injOn).symm
  have himage : T.image red = (S.image red).image (fun r ↦ r * red y) := by
    simp only [T, Finset.image_image]
    congr 1
    funext s
    simp [map_mul]
  have hcard : (T.image red).card = (S.image red).card := by
    rw [himage]
    exact Finset.card_image_of_injective _ (fun a b h ↦ mul_right_cancel h)
  rw [hmass, ← hcard]
  exact unitary_reduction_mass_le_card red μ hμ T C hcap

/-- The BG translate-mass conclusion and the actual reduction-pushforward
cap force the source's reduction image past the sixfold-support threshold.
The parameter inequality follows from `2δcl < 1/12` when `1 ≤ l`. -/
theorem unitary_bg_reduction_large (red : E →* R) (μ : E → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (S : Finset E) (y : E)
    {q δ c K : ℝ} {n : ℕ}
    (hq : 1 ≤ q) (hK : K = q ^ (2 * δ))
    (hexponent : 2 * δ * c ≤ 1 / 12)
    (hbg : K ^ (-c) ≤ ∑ s ∈ S, μ (s * y))
    (hcap : ∀ r : R,
      unitaryResiduePush red μ r ≤ q ^ (-(n : ℝ) + 1 / 12)) :
    q ^ ((n : ℝ) - 1 / 6) ≤ ((S.image red).card : ℝ) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hD : 0 < q ^ (-(n : ℝ) + 1 / 12) := Real.rpow_pos_of_pos hq0 _
  have hmass := unitary_reduction_translate_mass red μ hμ S y
    (q ^ (-(n : ℝ) + 1 / 12)) hcap
  have hpow : q ^ (-(1 / 12 : ℝ)) ≤ K ^ (-c) := by
    rw [hK, ← Real.rpow_mul hq0.le]
    apply Real.rpow_le_rpow_of_exponent_le hq
    nlinarith [hexponent]
  have hid : q ^ ((n : ℝ) - 1 / 6) * q ^ (-(n : ℝ) + 1 / 12) =
      q ^ (-(1 / 12 : ℝ)) := by
    rw [← Real.rpow_add hq0]
    congr 1
    ring
  apply (mul_le_mul_right hD).mp
  rw [hid]
  exact hpow.trans (hbg.trans hmass)

/-- The bad branch of the pair estimate, together with the four-way
symmetrization lower bound, gives the inverse-square estimate used in the
BG size inequality. `b` is the counting L² norm of the ordered pair
convolution and `u` that of its four-way symmetrization. -/
theorem unitary_bg_bad_inverse_square {q g b u : ℝ}
    (hq : 0 < q) (hg : 0 < g) (hu : 0 < u)
    (hbad : q ^ (1 / 12 : ℝ) / √g < b)
    (hsym : b / 4 ≤ u) :
    u ^ (-(2 : ℝ)) < 16 * q ^ (-(1 / 6 : ℝ)) * g := by
  have hsg : 0 < √g := Real.sqrt_pos.mpr hg
  have hqa : 0 < q ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos hq _
  have hqu : q ^ (1 / 12 : ℝ) < 4 * u * √g := by
    have hb : q ^ (1 / 12 : ℝ) < b * √g := (div_lt_iff₀ hsg).mp hbad
    have hbu : b ≤ 4 * u := by linarith [hsym]
    nlinarith [mul_le_mul_of_nonneg_right hbu hsg.le]
  have hsq : q ^ (1 / 6 : ℝ) < 16 * g * u ^ (2 : ℕ) := by
    have h := (sq_lt_sq₀ hqa.le (mul_nonneg (by positivity) hsg.le)).mpr hqu
    have hqa2 : (q ^ (1 / 12 : ℝ)) ^ (2 : ℕ) = q ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
      norm_num
    rw [hqa2, mul_pow, Real.sq_sqrt hg.le] at h
    nlinarith [h]
  have hqpow : 0 < q ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hq _
  calc
    u ^ (-(2 : ℝ)) = 1 / u ^ (2 : ℕ) := by
      rw [Real.rpow_neg hu.le]
      simp [one_div, Real.rpow_natCast]
    _ < 16 * g / q ^ (1 / 6 : ℝ) := by
      apply (div_lt_div_iff₀ (pow_pos hu 2) hqpow).2
      nlinarith [hsq]
    _ = 16 * q ^ (-(1 / 6 : ℝ)) * g := by
      rw [Real.rpow_neg hq.le]
      ring

/-- The strict exponent window makes the BG growth factor too small to
cover a positive finite group. The inverse-square bound is the numerical
consequence of the failed pair estimate and four-way symmetrization. -/
theorem unitary_bg_numeric_impossible {q δ c K M g u : ℝ} {l : ℕ}
    (hq : 1 < q) (hM : 0 < M) (hg : 0 < g)
    (hK : K = q ^ (2 * δ))
    (hexponent : 2 * δ * c * (l : ℝ) < 1 / 12)
    (hlarge : 16 * M < q ^ (1 / 12 : ℝ))
    (hinv : u ^ (-(2 : ℝ)) < 16 * q ^ (-(1 / 6 : ℝ)) * g)
    (hsize : g ≤ M * K ^ (c * (l : ℝ)) * u ^ (-(2 : ℝ))) : False := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hK0 : 0 < K := by rw [hK]; exact Real.rpow_pos_of_pos hq0 _
  have hpow : K ^ (c * (l : ℝ)) * q ^ (-(1 / 6 : ℝ)) ≤
      q ^ (-(1 / 12 : ℝ)) := by
    rw [hK, ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    nlinarith [hexponent]
  have hsmall : 16 * M * K ^ (c * (l : ℝ)) * q ^ (-(1 / 6 : ℝ)) < 1 := by
    have he : 16 * M * q ^ (-(1 / 12 : ℝ)) < 1 := by
      have hh := mul_lt_mul_of_pos_right hlarge
        (Real.rpow_pos_of_pos hq0 (-(1 / 12 : ℝ)))
      have hid : q ^ (1 / 12 : ℝ) * q ^ (-(1 / 12 : ℝ)) = 1 := by
        rw [← Real.rpow_add hq0]
        norm_num
      rwa [hid] at hh
    calc
      16 * M * K ^ (c * (l : ℝ)) * q ^ (-(1 / 6 : ℝ))
          = 16 * M * (K ^ (c * (l : ℝ)) * q ^ (-(1 / 6 : ℝ))) := by ring
      _ ≤ 16 * M * q ^ (-(1 / 12 : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ < 1 := he
  have hsize' : g < (16 * M * K ^ (c * (l : ℝ)) * q ^ (-(1 / 6 : ℝ))) * g := by
    calc
      g ≤ M * K ^ (c * (l : ℝ)) * u ^ (-(2 : ℝ)) := hsize
      _ < M * K ^ (c * (l : ℝ)) * (16 * q ^ (-(1 / 6 : ℝ)) * g) :=
        mul_lt_mul_of_pos_left hinv (mul_pos hM (Real.rpow_pos_of_pos hK0 _))
      _ = (16 * M * K ^ (c * (l : ℝ)) * q ^ (-(1 / 6 : ℝ))) * g := by ring
  nlinarith [mul_lt_mul_of_pos_right hsmall hg]

/-- Assemble the BG translate and growth outputs, the actual reduction
cap, the sixfold support interface and an independent full-group lift.
The latter is not inferred from sixfold support here: it is a separate
finite congruence-layer application premise. -/
theorem unitary_bg_contradiction
    (red : E →* R) (μ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (source : Finset E) (y : E)
    (Hred : Subgroup R) (Hfull : Subgroup E)
    {q δ c K M u b : ℝ} {n l : ℕ}
    (hq : 1 < q) (hM : 0 < M) (hu : 0 < u)
    (hl : 1 ≤ l) (hδc : 0 ≤ 2 * δ * c)
    (hK : K = q ^ (2 * δ))
    (hexponent : 2 * δ * c * (l : ℝ) < 1 / 12)
    (hlarge : 16 * M < q ^ (1 / 12 : ℝ))
    (hcap : ∀ r : R,
      unitaryResiduePush red μ r ≤ q ^ (-(n : ℝ) + 1 / 12))
    (hone : (1 : E) ∈ source)
    (hsourceSym : ∀ s ∈ source, s⁻¹ ∈ source)
    (hBGtranslate : K ^ (-c) ≤ ∑ s ∈ source, μ (s * y))
    (hBGgrowth : (((source : Set E) ^ l).ncard : ℝ) ≤
      K ^ (c * (l : ℝ)) * u ^ (-(2 : ℝ)))
    (hbad : q ^ (1 / 12 : ℝ) / √(Fintype.card E : ℝ) < b)
    (hsym : b / 4 ≤ u)
    (hsixfold : (1 : E) ∈ source → (∀ s ∈ source, s⁻¹ ∈ source) →
      q ^ ((n : ℝ) - 1 / 6) ≤ ((source.image red).card : ℝ) →
      (Hred : Set R) ⊆ red '' ((source : Set E) ^ (6 : ℕ)))
    (hfullLift : (1 : E) ∈ source →
      (∀ s ∈ source, s⁻¹ ∈ source) →
      (Hred : Set R) ⊆ red '' ((source : Set E) ^ (6 : ℕ)) →
      (Hfull : Set E) ⊆ (source : Set E) ^ l)
    (hindex : (Fintype.card E : ℝ) ≤ M * (Fintype.card Hfull : ℝ)) : False := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hexp : 2 * δ * c ≤ 1 / 12 := by
    have hle : 2 * δ * c ≤ 2 * δ * c * (l : ℝ) := by
      have hl' : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      nlinarith [mul_nonneg hδc (sub_nonneg.mpr hl')]
    exact hle.trans hexponent.le
  have hred := unitary_bg_reduction_large red μ hμ source y
    (le_of_lt hq) hK hexp hBGtranslate hcap
  have hfull : (Hfull : Set E) ⊆ (source : Set E) ^ l :=
    hfullLift hone hsourceSym (hsixfold hone hsourceSym hred)
  have hcard : (Fintype.card Hfull : ℝ) ≤ (((source : Set E) ^ l).ncard : ℝ) := by
    have hs := Set.ncard_le_ncard hfull
    have hHcard : (Hfull : Set E).ncard = Fintype.card Hfull := by
      rw [← Set.Nat.card_coe_set_eq]
      exact Nat.card_eq_fintype_card
    rw [hHcard] at hs
    exact_mod_cast hs
  have hsize : (Fintype.card E : ℝ) ≤
      M * K ^ (c * (l : ℝ)) * u ^ (-(2 : ℝ)) := by
    calc
      (Fintype.card E : ℝ) ≤ M * (Fintype.card Hfull : ℝ) := hindex
      _ ≤ M * (((source : Set E) ^ l).ncard : ℝ) :=
        mul_le_mul_of_nonneg_left hcard hM.le
      _ ≤ M * (K ^ (c * (l : ℝ)) * u ^ (-(2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hBGgrowth hM.le
      _ = M * K ^ (c * (l : ℝ)) * u ^ (-(2 : ℝ)) := by ring
  have hinv := unitary_bg_bad_inverse_square hq0
    (by exact_mod_cast Fintype.card_pos) hu hbad hsym
  exact unitary_bg_numeric_impossible hq hM
    (by exact_mod_cast Fintype.card_pos) hK hexponent hlarge hinv hsize

/-- The two-factor estimate follows from an independently supplied
Bourgain--Gamburd flattening implication, sixfold support, and a full
congruence-layer lift. The BG implication is stated at its exact trigger;
the trigger itself follows from failure of the pair estimate. -/
theorem unitary_dyadic_pair_of_bg
    [Fintype R]
    (red : E →* R) (Hred : Subgroup R) (Hfull : Subgroup E)
    {q δ c M : ℝ} {n l : ℕ}
    (hq : 1 < q) (hδ : 0 < δ)
    (htriggerLarge : 16 ≤ q ^ δ)
    (hM : 0 < M) (hl : 1 ≤ l)
    (hδc : 0 ≤ 2 * δ * c)
    (hexponent : 2 * δ * c * (l : ℝ) < 1 / 12)
    (hlarge : 16 * M < q ^ (1 / 12 : ℝ))
    (hBG : ∀ υ : E → ℝ, UnitaryDyadicLaw n q red υ →
      (q ^ (2 * δ))⁻¹ * unitaryCountingL2 υ <
        unitaryCountingL2 (unitaryFiniteConvolution υ υ) →
      ∃ source : Finset E, ∃ y : E,
        (1 : E) ∈ source ∧
        (∀ s ∈ source, s⁻¹ ∈ source) ∧
        (q ^ (2 * δ)) ^ (-c) ≤ ∑ s ∈ source, υ (s * y) ∧
        (((source : Set E) ^ l).ncard : ℝ) ≤
          (q ^ (2 * δ)) ^ (c * (l : ℝ)) *
            (unitaryCountingL2 υ) ^ (-(2 : ℝ)))
    (hsixfold : ∀ source : Finset E,
      (1 : E) ∈ source → (∀ s ∈ source, s⁻¹ ∈ source) →
      q ^ ((n : ℝ) - 1 / 6) ≤ ((source.image red).card : ℝ) →
      (Hred : Set R) ⊆ red '' ((source : Set E) ^ (6 : ℕ)))
    (hfullLift : ∀ source : Finset E,
      (1 : E) ∈ source → (∀ s ∈ source, s⁻¹ ∈ source) →
      (Hred : Set R) ⊆ red '' ((source : Set E) ^ (6 : ℕ)) →
      (Hfull : Set E) ⊆ (source : Set E) ^ l)
    (hindex : (Fintype.card E : ℝ) ≤ M * (Fintype.card Hfull : ℝ)) :
    UnitaryDyadicPair n q δ red := by
  intro μ ν hμ hν
  by_contra hnot
  have hbadMax :
      max (q ^ (-δ) * max (unitaryCountingL2 μ) (unitaryCountingL2 ν))
        (q ^ (1 / 12 : ℝ) / √(Fintype.card E : ℝ)) <
          unitaryCountingL2 (unitaryFiniteConvolution μ ν) :=
    lt_of_not_ge hnot
  have hbadFirst :
      q ^ (-δ) * max (unitaryCountingL2 μ) (unitaryCountingL2 ν) <
        unitaryCountingL2 (unitaryFiniteConvolution μ ν) :=
    (le_max_left _ _).trans_lt hbadMax
  have hbadSecond :
      q ^ (1 / 12 : ℝ) / √(Fintype.card E : ℝ) <
        unitaryCountingL2 (unitaryFiniteConvolution μ ν) :=
    (le_max_right _ _).trans_lt hbadMax
  let υ := unitaryFourWayAverage μ ν
  have hυlaw : UnitaryDyadicLaw n q red υ := hμ.fourWay hν
  have htrigger := unitary_four_way_bad_pair_trigger μ ν
    hμ.nonneg hν.nonneg q δ hq hδ htriggerLarge hbadFirst
  obtain ⟨source, y, hone, hsourceSym, htranslate, hgrowth⟩ :=
    hBG υ hυlaw htrigger
  have hsym :
      unitaryCountingL2 (unitaryFiniteConvolution μ ν) / 4 ≤
        unitaryCountingL2 υ :=
    unitary_four_way_l2_lower μ ν hμ.nonneg hν.nonneg hν.mass
  have hg : 0 < (Fintype.card E : ℝ) := by exact_mod_cast Fintype.card_pos
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hbpos : 0 < unitaryCountingL2 (unitaryFiniteConvolution μ ν) :=
    (div_pos (Real.rpow_pos_of_pos hq0 _)
      (Real.sqrt_pos.mpr hg)).trans hbadSecond
  have hu : 0 < unitaryCountingL2 υ :=
    (div_pos hbpos (by norm_num)).trans_le hsym
  exact unitary_bg_contradiction red υ hυlaw.nonneg source y Hred Hfull
    hq hM hu hl hδc rfl hexponent hlarge hυlaw.reduced
    hone hsourceSym htranslate hgrowth hbadSecond hsym
    (hsixfold source) (hfullLift source) hindex

end Manin
