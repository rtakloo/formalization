import HilbertUpperSupport
import HilbertGlobalHaar

/-! §25. Any nonzero element of the upper modulus clears every finite
unipotent coordinate simultaneously. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset Oscillation
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "Af" => FiniteAdeleRing (𝓞 F) F
variable {S : Set (Ideal (𝓞 F))} {K : ℝ}

def upperDomain (a : 𝓞 F) : AddSubgroup U where
  carrier := {z | algebraMap F Af (a:F) * z.2 ∈ integralAdeles F}
  zero_mem' := by
    change algebraMap F Af (a:F) * 0 ∈ integralAdeles F
    rw [mul_zero]; exact fun _ => zero_mem _
  add_mem' := by
    intro x y hx hy
    change algebraMap F Af (a:F) * (x.2 + y.2) ∈ integralAdeles F
    rw [mul_add]
    exact fun v => add_mem (hx v) (hy v)
  neg_mem' := by
    intro x hx
    change algebraMap F Af (a:F) * (-x.2) ∈ integralAdeles F
    rw [mul_neg]
    exact fun v => neg_mem (hx v)

theorem upper_domain_open (a : 𝓞 F) : IsOpen (upperDomain a : Set U) :=
  (integral_open F).preimage (continuous_const.mul continuous_snd)

theorem upper_domain_compact (a : 𝓞 F) (ha : a ≠ 0) :
    IsCompact {y : Af | algebraMap F Af (a:F) * y ∈ integralAdeles F} := by
  have hn : (a:F) ≠ 0 := by simpa using ha
  have he : {y : Af | algebraMap F Af (a:F) * y ∈ integralAdeles F} =
      (fun y => algebraMap F Af (a:F)⁻¹ * y) '' integralAdeles F := by
    ext y
    constructor
    · intro h
      exact ⟨_,h,by dsimp only; rw [← mul_assoc,← map_mul,inv_mul_cancel₀ hn,map_one,one_mul]⟩
    rintro ⟨z,hz,rfl⟩
    change algebraMap F Af (a:F) * (algebraMap F Af (a:F)⁻¹ * z) ∈ integralAdeles F
    rwa [← mul_assoc,← map_mul,mul_inv_cancel₀ hn,map_one,one_mul]
  rw [he]
  exact (integral_compact F).image (continuous_const.mul continuous_id)

variable [IsTotallyReal F]
theorem upper_clear (n : V → ℕ) (r : Places S K → ℕ) (E : Finset P) (t : LocalTests F)
    (D : ℂ) (b : Fˣ) (z : U) (h : upperOrbital (eulerTest n r E t) D b z ≠ 0)
    (a : 𝓞 F) (ha : a ∈ upperIdeal t E * idealIndex r) :
    z ∈ upperDomain a := by
  intro v
  obtain ⟨i,hi,_,hy⟩ := (upper_euler_support n r E t D b z h).2.2 (FinitePlace.mk v)
  rw [FinitePlace.maximalIdeal_mk] at hi hy
  have hp := finite_power v i a (hi ha)
  have hq : 0 < (Ideal.absNorm v.asIdeal:ℝ) := by
    exact_mod_cast zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm v)
  rw [Real.rpow_neg hq.le,Real.rpow_natCast] at hp
  change FinitePlace.embedding v (a:F) * z.2 v ∈ v.adicCompletionIntegers F
  apply (completion_le _ _).mp
  rw [norm_mul]
  exact (mul_le_mul hp hy (norm_nonneg _) (by positivity)).trans_eq (inv_mul_cancel₀ (pow_pos hq _).ne')

end QuadraticTwists.Hilbert.Hecke
