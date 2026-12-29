import HilbertMollifierCoefficientBound

/-! §28, TeX lines 6499–6512 and 6540–6542. Replacement values `z'`
given on the actual ideals are the same as a profile on the divisor
cube supported up to `X`: the replacement coefficient `x'_a` is the
coefficient of that profile. Because the eligible ideals (squarefree,
prime to `S`, norm at most `X`) are closed under divisors, the
inversion `z'_d = ∑_{db ∈ D} α(b) x'_{db}` holds for every replacement,
the profile is bounded by one exactly when `|z'_d| ≤ N d/φ(d)`, and the
replaced mollifier is the ideal mollifier of the profile. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real QuadraticTwists.Squarefree
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {X : ℝ}
local notation "I" => Ideal (𝓞 F)
local notation "N" => Ideal.absNorm
set_option maxHeartbeats 900000

/-- The profile on the divisor cube attached to replacement values on ideals. -/
def replacedProfile (S : Set I) (X : ℝ) (z : I → ℝ) (d : Divisor (Places S X)) : ℝ :=
  if index normP d ≤ X then z (sf d) * phi normP d / (mob d * index normP d) else 0

theorem replacedProfile_support (z : I → ℝ) (d : Divisor (Places S X))
    (h : X < index normP d) : replacedProfile S X z d = 0 :=
  if_neg (not_le.mpr h)

theorem replacedProfile_z (z : I → ℝ) (d : Divisor (Places S X)) :
    zValue normP (replacedProfile S X z) d = if index normP d ≤ X then z (sf d) else 0 := by
  have hp (q : Places S X) : 1 < normP q := one_lt_two.trans_le (normP_lower q)
  have hi : index normP d ≠ 0 :=
    (prod_pos fun j _ => by split <;> linarith [hp j]).ne'
  have hf : phi normP d ≠ 0 :=
    (prod_pos fun j _ => by split <;> linarith [hp j]).ne'
  have hm : mob d ≠ 0 := by
    unfold mob
    exact prod_ne_zero_iff.mpr fun j _ => by split <;> norm_num
  unfold zValue replacedProfile
  by_cases h : index normP d ≤ X
  · rw [if_pos h,if_pos h]
    field_simp
    ring
  · rw [if_neg h,if_neg h,mul_zero]

theorem replaced_eq_xValue (z : I → ℝ) (u : Divisor (Places S X)) :
    replacedIdealX S X z (sf u) =
      xValue normP (replacedProfile S X z) (bits (sf u)) := by
  simp only [replacedIdealX,xValue]
  unfold eligible
  rw [sum_filter,sum_image (fun _ _ _ _ h => sf_injective h),sum_filter,sum_filter]
  refine sum_congr rfl fun d _ => ?_
  rw [sf_dvd_mask,bits_sf,bits_sf,replacedProfile_z]
  by_cases hd : index normP d ≤ X
  · rw [if_pos hd,if_pos hd]
  · rw [if_neg hd,if_neg hd,mul_zero,ite_self]

theorem replaced_inversion (z : I → ℝ) {d : Divisor (Places S X)}
    (hd : index normP d ≤ X) :
    (∑ J ∈ (eligible S X).filter (fun J => sf d ∣ J),
      divisors (Hecke.rest d (bits J)) / index normP (Hecke.rest d (bits J)) *
        replacedIdealX S X z J) = z (sf d) := by
  have h := ideal_inversion (replacedProfile S X z) (replacedProfile_support z) d
  rw [replacedProfile_z,if_pos hd] at h
  rw [← h]
  refine sum_congr rfl fun J hJ => ?_
  obtain ⟨m,_,rfl⟩ := (product_iff J).mp ((eligible_iff J).mp (mem_filter.mp hJ).1)
  rw [replaced_eq_xValue]

theorem replacedProfile_unit {z : I → ℝ}
    (hz : ∀ J ∈ eligible S X, |z J| ≤ (N J:ℝ) / Nat.card (𝓞 F ⧸ J)ˣ)
    (d : Divisor (Places S X)) : |replacedProfile S X z d| ≤ 1 := by
  have hp (q : Places S X) : 1 < normP q := one_lt_two.trans_le (normP_lower q)
  have hi : 0 < index normP d := prod_pos fun j _ => by split <;> linarith [hp j]
  have hf : 0 < phi normP d := prod_pos fun j _ => by split <;> linarith [hp j]
  have hm : |mob d| = 1 := by
    rw [mob,Finset.abs_prod]
    exact prod_eq_one fun j _ => by split <;> norm_num
  unfold replacedProfile
  by_cases h : index normP d ≤ X
  · have hb := hz (sf d) ((eligible_iff _).mpr ((product_iff _).mpr ⟨d,h,rfl⟩))
    rw [sf_norm,sf_totient] at hb
    rw [if_pos h,abs_div,abs_mul,abs_mul,hm,one_mul,abs_of_pos hf,abs_of_pos hi,
      div_le_one hi]
    have := mul_le_mul_of_nonneg_right hb hf.le
    rwa [div_mul_cancel₀ _ hf.ne'] at this
  · rw [if_neg h,abs_zero]
    exact zero_le_one

theorem replaced_mollifier (z : I → ℝ) (a : I → ℝ) :
    idealMollifier (replacedProfile S X z) a =
      ∑ m ∈ eligible S X, replacedIdealX S X z m * a m / √(N m:ℝ) := by
  unfold idealMollifier
  refine sum_congr rfl fun J hJ => ?_
  obtain ⟨m,_,rfl⟩ := (product_iff J).mp ((eligible_iff J).mp hJ)
  rw [replaced_eq_xValue]

end QuadraticTwists.Hilbert.Hecke
