import Manin.RelativeDegree
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ByContra

/-! Lemma 9.1, Step 2. The pole order drops upon cancellation of
the leading character. Record a signed pole order as p − n, so
homogeneity also handles a character which vanishes on the divisor. -/

namespace Manin
variable {U K R B L : Type*} [Field K] [CharZero K] [CommRing R] [CommRing B]
    [CommRing L] [Algebra K R] [Algebra K B]

theorem relative_signed_degree {m p n : ℕ} (half : U → U) (G H : U → K)
    (hne : ∃ u, G u ≠ 0) (hg : ∀ u, G (half u) = (2 : K)^m * G u)
    (hh : ∀ u, (2 : K)^n * H (half u) = (2 : K)^p * H u)
    {b : K} (he : ∀ u, G u = b * H u) : n + m = p := by
  obtain ⟨u,hu⟩ := hne
  have hpow : (2 : K)^(n+m) = (2 : K)^p := by
    apply mul_right_cancel₀ hu
    rw [pow_add,mul_assoc,← hg,he,he,mul_left_comm _ b,hh,mul_left_comm b]
  apply Nat.pow_right_injective (show 2 ≤ (2 : ℕ) from le_rfl)
  apply Nat.cast_injective (R := K)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using hpow

omit [CharZero K] in
theorem relative_order_drop {ι : R →ₐ[K] B} {ρ : R →+* L} {x : R}
    (hi : Function.Injective ι) (m : K → ℕ) (A : K → R) (f mon : B)
    (ha : ∀ c, ι (A c) = (ι x)^(m c) * (f - algebraMap K B c * mon))
    (hn : ∀ c, 0 < m c → ρ (A c) ≠ 0)
    {c b : K} (hm : 0 < m c) {P : R}
    (hp : ι P = (ι x)^(m c) * mon)
    (he : ρ (A c) = ρ (algebraMap K R b * P)) : m (c+b) < m c := by
  by_contra! h
  have hz : A (c+b) = x ^ (m (c+b) - m c) * (A c - algebraMap K R b * P) := by
    apply hi
    rw [map_mul,map_pow,map_sub,map_mul,ι.commutes,hp,ha,ha,map_add]
    calc
      _ = (ι x) ^ (m (c+b) - m c + m c) *
          (f - (algebraMap K B c + algebraMap K B b) * mon) := by rw [Nat.sub_add_cancel h]
      _ = _ := by rw [pow_add]; ring
  apply hn (c+b) (hm.trans_le h)
  rw [hz,map_mul,map_sub,he,sub_self,mul_zero]

end Manin
