import Manin.NarrowIdele

/-! Ray class comparison. At the primes of the modulus impose only
the prescribed positive depths. At all other finite primes the
valuation is unrestricted. -/
namespace Manin
open NumberField IsDedekindDomain InfinitePlace
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}

def RayAligned (q : (Ideal (𝓞 K))⁰) (x : NarrowIdele K) : Prop :=
  (∀ v, 0 < (InfiniteAdeleRing.ringEquiv_mixedSpace K x.val.1).1 v) ∧
  ∀ (v : HeightOneSpectrum (𝓞 K)) (n : ℕ), 0 < n → v.asIdeal ^ n ∣ q.val →
    Valued.v (x.val.2 v - 1) ≤ Multiplicative.ofAdd (-(n : ℤ))

variable {x y : NarrowIdele K}

theorem ray_aligned_unit (h : RayAligned q x) (v : HeightOneSpectrum (𝓞 K))
    (hv : v.asIdeal ∣ q.val) : Valued.v (x.val.2 v) = 1 := by
  have ht := h.2 v 1 Nat.one_pos (by rwa [pow_one])
  have he : Valued.v (x.val.2 v - 1) < Valued.v (1 : v.adicCompletion K) := by
    apply lt_of_le_of_lt ht
    rw [map_one, ← WithZero.coe_one, ← ofAdd_zero, WithZero.coe_lt_coe]
    change -(↑(1 : ℕ) : ℤ) < 0
    norm_num
  exact (Valued.v.map_eq_of_sub_lt he).trans (map_one _)

theorem ray_aligned_one (q : (Ideal (𝓞 K))⁰) : RayAligned q 1 := by
  constructor
  · intro v
    change 0 < (InfiniteAdeleRing.ringEquiv_mixedSpace K 1).1 v
    rw [map_one]
    exact zero_lt_one
  · intro v n _ _
    change Valued.v ((1 : v.adicCompletion K) - 1) ≤ _
    rw [sub_self,map_zero]
    exact WithZero.zero_le _

theorem ray_aligned_mul (hx : RayAligned q x) (hy : RayAligned q y) :
    RayAligned q (x * y) := by
  constructor
  · intro v
    change 0 < (InfiniteAdeleRing.ringEquiv_mixedSpace K (x.val.1 * y.val.1)).1 v
    rw [map_mul]
    exact mul_pos (hx.1 v) (hy.1 v)
  · intro v n hn hd
    have hu := ray_aligned_unit hx v ((dvd_pow_self _ hn.ne').trans hd)
    change Valued.v (x.val.2 v * y.val.2 v - 1) ≤ _
    rw [show x.val.2 v * y.val.2 v - 1 =
      x.val.2 v * (y.val.2 v - 1) + (x.val.2 v - 1) by ring]
    apply Valued.v.map_add_le _ (hx.2 v n hn hd)
    rw [map_mul,hu,one_mul]
    exact hy.2 v n hn hd

theorem ray_aligned_inv (hx : RayAligned q x) : RayAligned q x⁻¹ := by
  constructor
  · intro v
    let e := InfiniteAdeleRing.ringEquiv_mixedSpace K
    have h : x.val.1 * x.inv.1 = 1 := congrArg Prod.fst x.val_inv
    have he : (e x.val.1).1 v * (e x.inv.1).1 v = 1 := by
      change (e x.val.1 * e x.inv.1).1 v = 1
      rw [← map_mul,h,map_one]
      rfl
    exact (mul_pos_iff_of_pos_left (hx.1 v)).mp (he.symm ▸ zero_lt_one)
  · intro v n hn hd
    have he : x.val.2 v * x.inv.2 v = 1 :=
      congrArg (fun z : AdeleRing (𝓞 K) K => z.2 v) x.val_inv
    have hu := ray_aligned_unit hx v ((dvd_pow_self _ hn.ne').trans hd)
    change Valued.v (x.inv.2 v - 1) ≤ _
    rw [← one_mul (Valued.v _),← hu,← map_mul,mul_sub,he,mul_one,Valued.v.map_sub_swap]
    exact hx.2 v n hn hd

theorem ray_local_units_iff :
    NarrowLocalUnits q x ↔ RayAligned q x ∧ ∀ v : HeightOneSpectrum (𝓞 K), Valued.v (x.val.2 v) = 1 := by
  refine ⟨fun h => ⟨⟨h.1,fun v n _ => h.2.2 v n⟩,h.2.1⟩,?_⟩
  rintro ⟨ha,hu⟩
  refine ⟨ha.1,hu,fun v n hd => ?_⟩
  cases n with
  | zero =>
    simp only [Nat.cast_zero,neg_zero,ofAdd_zero,WithZero.coe_one]
    exact Valued.v.map_sub_le (hu v).le (map_one _).le
  | succ n => exact ha.2 v _ (Nat.succ_pos n) hd

end Manin
