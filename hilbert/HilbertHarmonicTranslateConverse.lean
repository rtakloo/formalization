import HilbertHarmonicObservableImage
import HilbertHarmonicGaussHecke

/-! §22, lines 5094–5097. Recover the classical Hecke laws on the
upper half plane directly from the observable Fourier series. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Complex Function.Periodic
set_option maxHeartbeats 2000000

theorem harmonic_translate_converse (f : ℂ → ℂ) (a : ℕ → ℂ) (h0 : a 0 = 0)
    (hs : ∀ z : ℂ, 0 < z.im → HasSum (fun n => a n * qParam 1 z ^ n) (f z))
    (p : ℕ) (hp : 0 < p) (d e : ℂ)
    : harmonicTranslateLaw f p d e ↔ ∀ m : ℕ, 0 < m →
      a (p*m) + d * (if p ∣ m then a (m/p) else 0) = e * a m := by
  constructor
  · intro law
    let b := fun m => a (p*m) + d * harmonicInsertDegrees p a m - e * a m
    have h : b = 0 := by
      apply harmonic_translate_unique b
      · simp [b,harmonicInsertDegrees,h0]
      intro w hw
      have pos : 0 < ((p:ℂ)*w).im := by
        simp only [mul_im, natCast_re, natCast_im, zero_mul, add_zero]
        positivity
      have u := harmonic_average_series p hp a f hs w hw
      have v := harmonic_dilate_sum p hp a w _ (hs _ pos)
      have diff := (u.add (v.mul_left d)).sub ((hs w hw).mul_left e)
      rw [law w hw,sub_self] at diff
      convert diff using 1
      funext m
      simp only [b,sub_mul,add_mul,mul_assoc]
    intro m _
    exact sub_eq_zero.mp (show b m = 0 from congrFun h m)
  intro recurrence w hw
  have pos : 0 < ((p:ℂ)*w).im := by
    simp only [mul_im, natCast_re, natCast_im, zero_mul, add_zero]
    positivity
  have u := harmonic_average_series p hp a f hs w hw
  have v := harmonic_dilate_sum p hp a w _ (hs _ pos)
  apply (u.add (v.mul_left d)).unique
  convert (hs w hw).mul_left e using 1
  funext m
  by_cases h : m = 0
  · simp [h,harmonicInsertDegrees,h0]
  rw [← mul_assoc, ← add_mul, harmonicInsertDegrees, recurrence m (Nat.pos_of_ne_zero h),mul_assoc]

local notation "Forms" => ({z : ℂ // 0 < Complex.im z} → ℂ)

/-- Any extension of the observable to the full plane gives the same laws. -/
theorem harmonic_observable_translate_iff {e d : ℕ → ℂ} {f : Forms}
    (h : harmonicObservable e d f) (g : ℂ → ℂ)
    (ext : ∀ z, g z.val = f z) (p : ℕ) (hp : p.Prime) (D E : ℂ) :
    harmonicTranslateLaw g p D E ↔ D = d p ∧ E = e p := by
  obtain ⟨b,row,series⟩ := h
  let a := fun n => if n = 0 then (0:ℂ) else b n
  have h0 : a 0 = 0 := by simp [a]
  have hs : ∀ z : ℂ, 0 < z.im → HasSum (fun n => a n * qParam 1 z ^ n) (g z) := by
    intro z hz
    let u := fun m : ℕ => a m * qParam 1 z ^ m
    have tail : HasSum (fun m => u (m+1)) (g z) := by
      rw [show g z = f ⟨z,hz⟩ from ext ⟨z,hz⟩]
      convert series ⟨z,hz⟩ using 1
      funext m
      simp only [u,a,Nat.succ_ne_zero,if_false]
      unfold qParam
      rw [← exp_nat_mul]
      congr 2
      push_cast
      ring
    rw [hasSum_nat_add_iff] at tail
    simpa only [u,Finset.sum_range_one,h0,zero_mul,add_zero,zero_add] using tail
  have standard : ∀ m : ℕ, 0 < m →
      a (p*m) + d p * (if p ∣ m then a (m/p) else 0) = e p * a m := by
    intro m hm
    have hh := sub_add_cancel (e p * b m) (d p * if p ∣ m then b (m/p) else 0)
    rw [← row.2 p hp m hm] at hh
    by_cases hd : p ∣ m
    · simpa only [a,if_pos hd,if_neg hm.ne',if_neg (Nat.mul_pos hp.pos hm).ne',
        if_neg (Nat.div_pos (Nat.le_of_dvd hm hd) hp.pos).ne'] using hh
    · simpa only [a,if_neg hd,if_neg hm.ne',if_neg (Nat.mul_pos hp.pos hm).ne'] using hh

  rw [harmonic_translate_converse g a h0 hs p hp.pos]
  constructor
  · intro recD
    have h1 : a 1 = 1 := by simp [a,row.1]
    have he : E = e p := by
      have eq₁ := recD 1 one_pos
      have eq₂ := standard 1 one_pos
      simp only [if_neg hp.not_dvd_one,h1,mul_zero,add_zero,mul_one] at eq₁ eq₂
      exact eq₁.symm.trans eq₂
    refine ⟨?_,he⟩
    have eq₀ := recD p hp.pos
    rw [he] at eq₀
    have eq := eq₀.trans (standard p hp.pos).symm
    simpa only [if_pos (dvd_refl p),Nat.div_self hp.pos,h1,mul_one,add_right_inj] using eq
  · rintro ⟨rfl,rfl⟩
    exact standard

theorem harmonic_observable_hecke {N n : ℕ} {l s : ℕ → ℂ} {f : Forms}
    (h : harmonicObservable (harmonicPrimeClassical N n l s) (harmonicSecondClassical N n) f)
    (p : ℕ) (hp : p.Prime) :
    let g := fun z : ℂ => if hz : 0 < z.im then f ⟨z,hz⟩ else 0
    (¬p ∣ N → harmonicTranslateLaw g p ((p:ℂ)^(2*n+1)) ((p:ℂ)^n * (Real.sqrt p:ℂ) * l p)) ∧
    (p ∣ N → harmonicTranslateLaw g p 0 (-s p * (p:ℂ)^n)) := by
  intro g
  have ext : ∀ z, g z.val = f z := fun z => dif_pos z.property
  have law := (harmonic_observable_translate_iff h g ext p hp _ _).mpr ⟨rfl,rfl⟩
  constructor <;> intro hd <;>
    simpa only [harmonicPrimeClassical,harmonicSecondClassical,if_pos,if_neg,hd,
      mul_comm (-s p)] using law

end QuadraticTwists.Hilbert.Hecke
