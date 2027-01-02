import Manin.UnitaryWholeWedgeHouse
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Provisional A172. arXiv:2612.37749v1, §28, lines 6511–6533, 6673–6678
and 6688–6692. The residual frame and class representative determine one
cleared wedge. A fixed leading row over the component field gives a second
integral entry. The product of the two norms is independent of the slot draw.
The choice of row, nonvanishing, and the local contact estimates are inputs. -/

namespace Manin

open Module NumberField Real Submodule

variable {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]

/-- Every complex embedding of the component field restricts to one of the
ground field. Passing to the component field therefore preserves the house bound. -/
private theorem house_extension (φ : F →+* E) (x : F) : house (φ x) ≤ house x := by
  apply (pi_norm_le_iff_of_nonneg (house_nonneg x)).mpr
  intro σ
  exact norm_le_pi_norm (canonicalEmbedding F x) (σ.comp φ)

/-- One cleared row of the leading coefficient matrix gives an integral
coefficient over the component field, with the number of terms explicit. -/
theorem unitary_whole_leading_coefficient {J : Type*} [Fintype J]
    (φ : F →+* E) (v : J → F) (c : J → 𝓞 E) {U L : ℝ}
    (hv : ∀ j, ∃ x : 𝓞 F, (x : F) = v j ∧ house (x : F) ≤ U)
    (hc : ∀ j, house (c j : E) ≤ L) :
    ∃ y : 𝓞 E, (y : E) = ∑ j, (c j : E) * φ (v j) ∧
      house (y : E) ≤ (Fintype.card J : ℝ) * L * U := by
  choose x hx hU using hv
  let ψ := RingOfIntegers.mapRingHom φ
  have he (j : J) : (ψ (x j) : E) = φ (v j) := congrArg φ (hx j)
  refine ⟨∑ j, c j * ψ (x j), ?_, ?_⟩
  · change algebraMap (𝓞 E) E _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul]
    exact congrArg ((c j : E) * ·) (he j)
  · change house (algebraMap (𝓞 E) E _) ≤ _
    rw [map_sum]
    refine (house_sum_le_sum_house _ _).trans ?_
    calc
      _ ≤ ∑ _j : J, L * U := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [map_mul]
        exact (house_mul_le _ _).trans (mul_le_mul (hc j)
          ((house_extension φ (x j : F)).trans (hU j)) (house_nonneg _)
          ((house_nonneg _).trans (hc j)))
      _ = _ := by simp [mul_assoc]

/-- An entry bounded by a power of the base contributes its field degree
times the exponent to the logarithmic cost of excluding its norm divisors. -/
private theorem log_norm_bound {x : 𝓞 F} (hx : x ≠ 0) {B a : ℝ}
    (hB : 0 < B) (hh : house (x : F) ≤ B ^ a) :
    log |(Algebra.norm ℤ x : ℝ)| ≤ (finrank ℚ F : ℝ) * a * log B := by
  obtain ⟨hn, hnorm⟩ := unitary_whole_coordinate_norm x hx
  have hp : 0 < |(Algebra.norm ℤ x : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
  have hu := hnorm.trans (pow_le_pow_left₀ (house_nonneg _) hh (finrank ℚ F))
  calc
    _ ≤ log ((B ^ a) ^ finrank ℚ F) := log_le_log hp hu
    _ = _ := by rw [log_pow, log_rpow hB, mul_assoc]

/-- The two exceptional norms are combined before sampling. A prime outside
their product cannot contain either of the corresponding entries at a place
of that norm in its field. -/
theorem unitary_whole_exceptional_integer {x : 𝓞 F} {y : 𝓞 E}
    (hx : x ≠ 0) (hy : y ≠ 0) {B a b : ℝ} (hB : 0 < B)
    (h₁ : house (x : F) ≤ B ^ a) (h₂ : house (y : E) ≤ B ^ b) :
    ∃ D : ℤ, D = Algebra.norm ℤ x * Algebra.norm ℤ y ∧ D ≠ 0 ∧
      log |(D : ℝ)| ≤ ((finrank ℚ F : ℝ) * a + (finrank ℚ E : ℝ) * b) * log B ∧
      ∀ p : ℕ, ¬(p : ℤ) ∣ D →
        (∀ I : Ideal (𝓞 F), Ideal.absNorm I = p → x ∉ I) ∧
        (∀ I : Ideal (𝓞 E), Ideal.absNorm I = p → y ∉ I) := by
  have hn₁ := (Algebra.norm_ne_zero_iff (R := ℤ)).mpr hx
  have hn₂ := (Algebra.norm_ne_zero_iff (R := ℤ)).mpr hy
  refine ⟨_, rfl, mul_ne_zero hn₁ hn₂, ?_, ?_⟩
  · rw [Int.cast_mul, abs_mul, log_mul (abs_ne_zero.mpr (by exact_mod_cast hn₁))
      (abs_ne_zero.mpr (by exact_mod_cast hn₂)), add_mul]
    exact add_le_add (log_norm_bound hx hB h₁) (log_norm_bound hy hB h₂)
  · intro p hp
    constructor
    · intro I hI h
      apply hp
      rw [← hI]
      exact dvd_mul_of_dvd_left (Ideal.absNorm_dvd_norm_of_mem h) _
    · intro I hI h
      apply hp
      rw [← hI]
      exact dvd_mul_of_dvd_right (Ideal.absNorm_dvd_norm_of_mem h) _

variable {G M ι : Type*} [Group G] [AddCommGroup M] [Module F M]
  [Fintype ι] [LinearOrder ι] {t : ℕ}

/-- Fix the residual frame `r` and one class representative `h₀`. The inverse
full frame acts by left multiplication by `Ad (r * h₀)` on the generators.
The same cleared representative and exceptional integer serve every witness
whose transported line is this line. The leading row is already cleared over
the component field and is required to have nonzero evaluation there. -/
theorem unitary_whole_class_exceptional (Ad : G →* (End F M)ˣ) (r h₀ : G)
    (e : Basis ι F (End F M)) {b : Fin t → End F M} (hb : LinearIndependent F b)
    {H P L B a β : ℝ} (hB : 0 < B)
    (hgen : ∀ i j, ∃ x : 𝓞 F, (x : F) = e.repr (b i) j ∧ house (x : F) ≤ H)
    {d : ℕ} (hd : 0 < d)
    (hframe : ∀ i j, ∃ x : 𝓞 F,
      (x : F) = (d : F) * e.repr ((Ad (r * h₀)).val * e i) j ∧ house (x : F) ≤ P)
    (φ : F →+* E) (c : (Fin t ↪o ι) → 𝓞 E) (hc : ∀ j, house (c j : E) ≤ L)
    (hU : (t.factorial : ℝ) * ((Fintype.card ι : ℝ) * P * H) ^ t ≤ B ^ a)
    (hL : (Fintype.card (Fin t ↪o ι) : ℝ) * L *
      ((t.factorial : ℝ) * ((Fintype.card ι : ℝ) * P * H) ^ t) ≤ B ^ β)
    (hlead :
      let u := (d : F) ^ t • unitaryWholeWedgeRight Ad t (r * h₀)⁻¹
        (exteriorPower.ιMulti F t b)
      ∑ j, (c j : E) * φ (unitaryWholeWedgeCoord e j u) ≠ 0) :
    let w := exteriorPower.ιMulti F t b
    let u := (d : F) ^ t • unitaryWholeWedgeRight Ad t (r * h₀)⁻¹ w
    u ≠ 0 ∧ (F ∙ u) = (F ∙ w).map (unitaryWholeWedgeRight Ad t (r * h₀)⁻¹) ∧
      (∀ j, ∃ x : 𝓞 F,
        (x : F) = unitaryWholeWedgeCoord e j u ∧ house (x : F) ≤ B ^ a) ∧
      ∃ (j : Fin t ↪o ι) (x : 𝓞 F) (y : 𝓞 E) (D : ℤ),
        (x : F) = unitaryWholeWedgeCoord e j u ∧
        (y : E) = ∑ i, (c i : E) * φ (unitaryWholeWedgeCoord e i u) ∧
        D = Algebra.norm ℤ x * Algebra.norm ℤ y ∧ D ≠ 0 ∧
        log |(D : ℝ)| ≤ ((finrank ℚ F : ℝ) * a + (finrank ℚ E : ℝ) * β) * log B ∧
        ∀ p : ℕ, ¬(p : ℤ) ∣ D →
          (∀ I : Ideal (𝓞 F), Ideal.absNorm I = p → x ∉ I) ∧
          (∀ I : Ideal (𝓞 E), Ideal.absNorm I = p → y ∉ I) := by
  let A := Ad (r * h₀)
  let T : End F M ≃ₗ[F] End F M :=
    { LinearMap.mulLeft F A.val with
      invFun := fun x ↦ (A⁻¹).val * x
      left_inv := fun x ↦ by simp [← mul_assoc]
      right_inv := fun x ↦ by simp [← mul_assoc] }
  dsimp only [unitaryWholeWedgeRight] at hlead ⊢
  rw [inv_inv] at hlead ⊢
  obtain ⟨hn, hspan, hcoord, j, x, hx, hnx, _⟩ :=
    unitary_whole_wedge_cleared_house e hb hgen T hd hframe
  refine ⟨hn, ?_, ?_, ?_⟩
  · rw [Submodule.map_span, Set.image_singleton]
    exact hspan
  · intro i
    obtain ⟨z, hz, hbz⟩ := hcoord i
    exact ⟨z, hz, hbz.trans hU⟩
  · obtain ⟨y, hy, hyb⟩ := unitary_whole_leading_coefficient φ _ c hcoord hc
    have hny : y ≠ 0 := by
      intro h
      apply hlead
      rw [← hy, h]
      exact map_zero (algebraMap (𝓞 E) E)
    obtain ⟨z, hz, hbz⟩ := hcoord j
    have hxe : x = z := RingOfIntegers.ext (hx.trans hz.symm)
    have hxb : house (x : F) ≤ B ^ a := hxe ▸ hbz.trans hU
    obtain ⟨D, hD⟩ := unitary_whole_exceptional_integer
      (Algebra.norm_ne_zero_iff.mp hnx) hny hB hxb (hyb.trans hL)
    exact ⟨j, x, y, D, hx, hy, hD⟩

end Manin
