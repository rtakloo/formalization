import Manin.RelativeDrop
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Module.Pi

/-! Lemma 9.1. A change of generic normal coordinate multiplies both
leading residues by the same unit once their degrees agree. -/

namespace Manin

variable {K R L B S W U : Type*} [Field K] [CharZero K] [CommRing R] [CommRing L]
    [Field B] [CommRing S] [Algebra K R] [Algebra K L] [Algebra K B] [Algebra K S]
    [AddCommGroup W] [Module K W]

omit [CharZero K] in
theorem relative_leading_residue (ρ : R →ₐ[K] L) (e : L →ₐ[K] S) (he : Function.Injective e)
    (incl : W →ₗ[K] S) (u : Sˣ) {A P : R} {H J : W}
    (ha : e (ρ A) = (u : S) * incl H) (hp : e (ρ P) = (u : S) * incl J)
    {b : K} (h : H = b • J) : ρ A = ρ (algebraMap K R b * P) := by
  apply he
  rw [ha,h,map_smul,Algebra.smul_def,map_mul,ρ.commutes,map_mul,e.commutes,hp,mul_left_comm]

theorem relative_drop_from_forms
    (ι : R →ₐ[K] B) (hi : Function.Injective ι) (ρ : R →ₐ[K] L) (x : R) (hx : ι x ≠ 0)
    (m : K → ℕ) (A : K → R) (f mon : B)
    (ha : ∀ c, ι (A c) = (ι x)^(m c) * (f - algebraMap K B c * mon))
    (hn : ∀ c, 0 < m c → ρ (A c) ≠ 0)
    (e : L →ₐ[K] S) (he : Function.Injective e)
    (incl : W →ₗ[K] S) (u : ℕ → Sˣ)
    (eval : W →ₗ[K] (U → K)) (hinj : Function.Injective eval)
    (half : U → U) (H : K → W)
    (ht : ∀ c, 0 < m c → e (ρ (A c)) = (u (m c) : S) * incl (H c))
    (hne : ∀ c, 0 < m c → ∃ v, eval (H c) v ≠ 0)
    (hdeg : ∀ c, 0 < m c → ∀ v, eval (H c) (half v) = (2 : K)^(m c) * eval (H c) v)
    (J : W) (n p : ℕ) (P : R)
    (hj : ∀ v, (2 : K)^n * eval J (half v) = (2 : K)^p * eval J v)
    (hp : (ι x)^n * ι P = (ι x)^p * mon)
    (hc : n < p → e (ρ P) = (u (p-n) : S) * incl J)
    (c : K) (hm : 0 < m c) (b : K) (hb : ∀ v, eval (H c) v = b * eval J v) :
    m (c+b) < m c := by
  have hd := relative_signed_degree half (eval (H c)) (eval J) (hne c hm) (hdeg c hm) hj hb
  have hp' : ι P = (ι x)^(m c) * mon := by
    apply mul_left_cancel₀ (pow_ne_zero n hx)
    rw [hp, ← mul_assoc, ← pow_add, hd]
  have hc' := hc (by rw [← hd]; exact Nat.lt_add_of_pos_right hm)
  rw [← hd, Nat.add_sub_cancel_left] at hc'
  have h : H c = b • J := by
    apply hinj
    rw [map_smul]
    exact funext hb
  exact relative_order_drop (ι := ι) (ρ := ρ.toRingHom) hi m A f mon ha hn hm hp'
    (relative_leading_residue ρ e he incl _ (ht c hm) hc' h)

end Manin
