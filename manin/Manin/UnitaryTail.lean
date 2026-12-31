import Manin.UnitaryRamification

/-! Kill the compact unit tail of each cylinder, using the
single-coordinate unramifiedness hypotheses and continuity. -/

namespace Manin
open NumberField IsDedekindDomain
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

def UnitaryTail (q : (Ideal (𝓞 K))⁰) (χ : NarrowIdele K →* ℂ) : Prop :=
  ∀ x : NarrowIdele K, x.val.1 = 1 →
    (∀ v : HeightOneSpectrum (𝓞 K), Valued.v (x.val.2 v) = 1) →
    (∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ q.val → x.val.2 v = 1) → χ x = 1

theorem unitary_compact_tail {q : (Ideal (𝓞 K))⁰} {χ : NarrowIdele K →* ℂ}
    (hc : Continuous χ) (hn : ∀ x, ‖χ x‖ = 1) (hu : NarrowUnramified q χ) :
    UnitaryTail q χ := by
  obtain ⟨T, hT⟩ := unitary_tail_units hc hn
  have hT' : ∀ x : NarrowIdele K, x.val.1 = 1 →
      (∀ v : HeightOneSpectrum (𝓞 K), Valued.v (x.val.2 v) = 1) →
      (∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ q.val → x.val.2 v = 1) →
      (∀ v ∈ T, x.val.2 v = 1) → χ x = 1 := fun x hi hx _ => hT x hi hx
  clear hT
  induction T using Finset.induction_on with
  | empty => exact fun x hi hv ho => hT' x hi hv ho (by simp)
  | @insert v S hv ih =>
    apply ih
    intro x hi hx ho hs
    by_cases he : x.val.2 v = 1
    · exact hT' x hi hx ho (by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | h
        · exact he
        · exact hs w h)
    have hd : ¬ v.asIdeal ∣ q.val := fun h => he (ho v h)
    let u : (v.adicCompletion K)ˣ := Units.mk0 (x.val.2 v) (by
      intro h
      have he' := hx v
      rw [h, map_zero] at he'
      exact zero_ne_one he')
    let y := unitaryLocal v u⁻¹
    have hy : Valued.v (y.val.2 v) = 1 := by
      rw [show y = unitaryLocal v u⁻¹ from rfl, unitaryLocal_same, Units.val_inv_eq_inv_val,
        map_inv₀, show Valued.v u.val = 1 from hx v, inv_one]
    have hne (w : HeightOneSpectrum (𝓞 K)) (h : w ≠ v) : y.val.2 w = 1 := unitaryLocal_ne _ _ h
    have hc' := hu v hd y rfl hy hne
    have hm (w : HeightOneSpectrum (𝓞 K)) :
        (x * y).val.2 w = x.val.2 w * y.val.2 w := rfl
    have hv1 : (x * y).val.2 v = 1 := by
      rw [hm, show y.val.2 v = (u⁻¹).val from unitaryLocal_same v _]
      exact u.val_inv
    have hw (w : HeightOneSpectrum (𝓞 K)) (h : w ≠ v) :
        (x * y).val.2 w = x.val.2 w := by rw [hm, hne w h, mul_one]
    have hi' : (x * y).val.1 = 1 := by
      change x.val.1 * 1 = 1
      rw [hi, one_mul]
    have ht := hT' (x * y) hi' (by
      intro w
      by_cases h : w = v
      · rw [h, hv1, map_one]
      · rw [hw w h, hx]) (by
      intro w h
      rw [hw w (fun e => hd (e ▸ h)), ho w h]) (by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | h
      · exact hv1
      · rw [hw w (fun he => hv (he ▸ h)), hs w h])
    rwa [map_mul, hc', mul_one] at ht

end Manin
