import HilbertTraceDual

/-! §24. The inverse ideal of b m gives separation 1/(N(b)N(m)).
Clearing by an arbitrary scalar here would lose uniformity in m. -/
namespace QuadraticTwists.Hilbert.Oscillation
open NumberField InfinitePlace Finset
open scoped nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
local notation "J" => FractionalIdeal (𝓞 F)⁰ F

theorem inverse_min (hr : ∀ w : InfinitePlace F, IsReal w) (I : Ideal (𝓞 F))
    (hI : 0 < (Ideal.absNorm I : ℝ)) {x : F} (hx : x ≠ 0)
    (h : x ∈ (1:J)/(I:J)) :
    1/(Ideal.absNorm I:ℝ) ≤ ∏ w, |arch hr x w| := by
  have hi : (I:J) ≠ 0 := by
    intro he
    have hz := FractionalIdeal.coeIdeal_absNorm (K := F) I
    rw [he,map_zero] at hz
    exact hI.ne' (by exact_mod_cast hz.symm)
  have ht := (FractionalIdeal.le_div_iff_mul_le hi).mp
    (FractionalIdeal.spanSingleton_le_iff_mem.mpr h)
  obtain ⟨a,ha⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp ht
  have hn := congrArg (FractionalIdeal.absNorm : J →*₀ ℚ) ha
  simp only [map_mul,FractionalIdeal.coeIdeal_absNorm,FractionalIdeal.absNorm_span_singleton] at hn
  have hp : 0 < (Ideal.absNorm a:ℚ) := by
    rw [hn]
    have hq : 0 < (Ideal.absNorm I:ℚ) := by exact_mod_cast hI
    have hnz : Algebra.norm ℚ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
    positivity
  have h1 : (1:ℚ) ≤ Ideal.absNorm a := by
    exact_mod_cast (show 1 ≤ Ideal.absNorm a by exact_mod_cast hp)
  rw [arch_norm,div_le_iff₀ hI]
  rw [hn] at h1
  exact_mod_cast h1

theorem inverse_sep (hr : ∀ w : InfinitePlace F, IsReal w) (b m : Ideal (𝓞 F))
    (hb : 0 < (Ideal.absNorm b:ℝ)) (hm : 0 < (Ideal.absNorm m:ℝ))
    {x y : F} (hx : x ∈ (1:J)/((b*m:Ideal (𝓞 F)):J))
    (hy : y ∈ (1:J)/((b*m:Ideal (𝓞 F)):J)) (h : x ≠ y) :
    1/((Ideal.absNorm b:ℝ)*Ideal.absNorm m) ≤ ∏ w, |arch hr x w - arch hr y w| := by
  have hp : 0 < (Ideal.absNorm (b*m):ℝ) := by rw [map_mul,Nat.cast_mul]; positivity
  simpa only [arch,map_sub,map_mul,Nat.cast_mul] using
    inverse_min hr (b*m) hp (sub_ne_zero.mpr h) ((groupOf ((1:J)/((b*m:Ideal (𝓞 F)):J))).sub_mem hx hy)

end QuadraticTwists.Hilbert.Oscillation
