import QuadraticTwists.DetectorWalk

/-! # Constant-mass majorants of even powers in the detector windows -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.PrimeMoment
open Sieve TraceError Transfer ShortGaussian Finset Filter Topology Real Projection

variable {J : ℕ → Instance} {T : ℕ → Finset ℕ} {w : ℕ → ℕ → ℝ} {d : ℕ}

def corrected (J : ℕ → Instance) (T : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ)
    (d : ℕ) (C : ℝ) (k : ℕ) (i : Fin (J k).F.d) :=
  poly (T k) (w k) (J k).F i ^ d + (C - walk (T k) (w k) d 1)

variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

theorem corrected_trace (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop) (h : Short J T w d)
    (hlen : ∃ b : ℝ, 0 < b ∧ b*d ≤ 2-2*dl.pad ∧
      ∀ᶠ k in atTop, ∀ p ∈ T k, (p:ℝ) ≤ K (J k)^b)
    (hmin : ∀ᶠ k in atTop, ∀ p ∈ T k, K (J k)^(dl.pad:ℝ) ≤ p)
    {C : ℝ} (hc : ∀ᶠ k in atTop, |walk (T k) (w k) d 1| ≤ C) :
    TinyTrace J (corrected J T w d C) (fun _ => C) := by
  obtain ⟨b,hb,hd,ht⟩ := hlen
  let A : ℝ := 2*d+3
  obtain ⟨K₀,hg⟩ := detector_gram_range H hh dl.pad A dl.pad_pos (by unfold A; positivity)
  filter_upwards [h.cost,ht,hmin,hc,hw.eventually (eventually_ge_atTop K₀),
    hw.eventually (eventually_ge_atTop (1+2*C))] with k hcost ht' hmin' hc' hk hbig
  intro s hs hs'
  let I := J k
  have hl := weight_gt I
  have hp := zero_lt_one.trans hl
  have hy := Real.one_le_rpow hl.le hb.le
  have hcop (p : ℕ) (htp : p ∈ T k) : s.Coprime p :=
    ((h.prime k p htp).coprime_iff_not_dvd.mpr fun hdiv =>
      (not_le_of_gt (hs'.trans_le (hmin' p htp))) (by exact_mod_cast Nat.le_of_dvd hs hdiv)).symm
  have he (m : ℕ) (hm : 0 < m) (hcm : s.Coprime m) (hr : (m:ℝ) ≤ 1 * (K I^b)^d) :
      |mean I.F (fun i => eigen I.F i s * eigen I.F i m) -
        (if m = 1 then (if s = 1 then 1 else 0) else 0)| ≤ K I ^ (-A) := by
    rw [one_mul] at hr
    have hx : (s:ℝ)*1*m ≤ K I ^ (2-dl.pad:ℝ) := by
      rw [mul_one]
      refine (mul_le_mul hs'.le hr (by positivity) (by positivity)).trans ?_
      change K I ^ (dl.pad:ℝ) * (K I^b)^d ≤ _
      rw [← rpow_mul_natCast hp.le,← rpow_add hp]
      exact rpow_le_rpow_of_exponent_le hl.le (by linarith)
    have hg' := hg I hk s 1 m hs one_pos hm (by simpa using hx) (Nat.coprime_one_right _) hcm
    by_cases e : m = 1
    · subst m; simpa only [eigen_one,one_mul,if_true,and_true] using hg'
    · simpa [eigen_one,e,Ne.symm e] using hg'
  have hpow := propagation (T k) (w k) (h.prime k) hh I.F (fun i => eigen I.F i s)
    hcop hy ht' hcost (show 0 ≤ K I^(-A) by positivity) (if s=1 then 1 else 0)
    d 1 one_pos (Nat.coprime_one_right _) (by simpa only [Nat.cast_one] using he)
  have h₀ := he 1 one_pos (Nat.coprime_one_right _) (by simpa using one_le_pow₀ hy (n := d))
  simp only [eigen_one,mul_one,if_true] at h₀
  let W := walk (T k) (w k) d 1
  let z : ℝ := if s=1 then 1 else 0
  have ha : |C-W| ≤ 2*C := by
    change |W| ≤ C at hc'
    rw [abs_le] at hc' ⊢
    constructor <;> linarith
  have heq : mean I.F (fun i => eigen I.F i s * corrected J T w d C k i) -
      (if s = 1 then C else 0) =
      (moment (T k) (w k) I.F (fun i => eigen I.F i s) d 1 - z * W) +
        (mean I.F (fun i => eigen I.F i s) - z)*(C-W) := by
    simp only [corrected,moment,I,eigen_one,one_mul,mean,mul_add,sum_add_distrib,
      ← mul_assoc,← sum_mul,W,z]
    split <;> ring
  rw [heq]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  refine (add_le_add hpow (mul_le_mul h₀ ha (abs_nonneg _) (by positivity))).trans ?_
  have hle : K I^(-A) ≤ K I^(-(3:ℝ)) :=
    rpow_le_rpow_of_exponent_le hl.le (by unfold A; linarith [Nat.cast_nonneg (α := ℝ) d])
  have he' : (K I ^ 2)^d * K I^(-A) = K I^(-(3:ℝ)) := by
    rw [← pow_mul,← Real.rpow_natCast,← Real.rpow_add hp]
    unfold A
    push_cast
    ring_nf
  rw [he']
  have hC := (abs_nonneg _).trans hc'
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 2*C))).trans ?_
  calc
    _ = K I^(-(3:ℝ)) * (1+2*C) := by ring
    _ ≤ K I^(-(3:ℝ)) * K I := mul_le_mul_of_nonneg_left hbig (by positivity)
    _ = K I^(-(2:ℝ)) := by rw [show -(2:ℝ) = -3+1 by norm_num,rpow_add hp,rpow_one]

end QuadraticTwists.Arithmetic.Joint.PrimeMoment
