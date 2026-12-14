import QuadraticTwists.DetectorLength
import QuadraticTwists.Mono
import QuadraticTwists.Petersson

/-! # The Petersson diagonal for pairs of detector indices in (14.2)

The fixed Hecke test is coprime to each detector index. The two detector
indices themselves may have common factors, including the entire index.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint
open Sieve TraceError Filter

/-- The only Petersson diagonal is the untwisted test at two equal indices. -/
theorem detector_diagonal {s m n : ℕ} (hc : s.Coprime n) :
    n = s*m ↔ s = 1 ∧ m = n := by
  constructor
  · intro h
    have hd : s ∣ n := ⟨m,h⟩
    have he := Nat.eq_one_of_dvd_coprimes hc (dvd_refl s) hd
    exact ⟨he,by simpa [he] using h.symm⟩
  · rintro ⟨rfl,rfl⟩
    exact (one_mul _).symm

/-- Uniform in all three indices whenever their product is below the
Petersson transition by a fixed power. -/
theorem detector_gram_range (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (δ A : ℝ) (hδ : 0 < δ) (hA : 0 < A) :
    ∃ K₀ : ℝ, ∀ J : Instance, K₀ ≤ K J → ∀ s m n : ℕ,
      0 < s → 0 < m → 0 < n → (s:ℝ)*m*n ≤ K J ^ (2-δ) →
      s.Coprime m → s.Coprime n →
      |mean J.F (fun i => eigen J.F i s * (eigen J.F i m * eigen J.F i n)) -
        (if s = 1 ∧ m = n then 1 else 0)| ≤ K J ^ (-A) := by
  obtain ⟨C,K₁,_,ht⟩ := Petersson.estimates (2*δ) A (by positivity) hA H
  obtain ⟨K₂,h₂⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (show (0:ℝ) < 4 by norm_num)).eventually (eventually_ge_atTop C))
  refine ⟨max K₁ K₂,?_⟩
  intro J hk s m n hs hm hn hprod hc hd
  have hk' := zero_lt_one.trans (weight_gt J)
  obtain ⟨hk₁,hk₂⟩ := max_le_iff.mp hk
  have hsm : 1 ≤ ((s*m:ℕ):ℝ) := by exact_mod_cast (Nat.mul_pos hs hm)
  have he := (ht J hk₁).2 (s*m) n hsm hn
  rw [Nat.cast_mul,show 2-(2*δ)/2 = 2-δ by ring] at he
  have ht' := he hprod
  simp only [off,trace,eigen_coprime hh J.F _ hs hm hc,
    if_congr (detector_diagonal (m := m) hd) rfl rfl, mul_assoc] at ht'
  apply ht'.trans
  exact (mul_le_mul_of_nonneg_right (h₂ _ hk₂) (by positivity :
    0 ≤ K J ^ (-A-4))).trans_eq (by rw [← Real.rpow_add hk']; ring_nf)

/-- A fixed test allows detector length K^a with a below one half.
The threshold may depend on the test, the exponent and the saving. -/
theorem detector_gram_fixed (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (s : ℕ) (hs : 0 < s) (a A : ℝ) (ha : a < 1/2) (hA : 0 < A) :
    ∃ K₀ : ℝ, ∀ J : Instance, K₀ ≤ K J → ∀ m n : ℕ,
      0 < m → 0 < n → (m:ℝ) ≤ (K J ^ a)^2 → (n:ℝ) ≤ (K J ^ a)^2 →
      s.Coprime m → s.Coprime n →
      |mean J.F (fun i => eigen J.F i s * (eigen J.F i m * eigen J.F i n)) -
        (if s = 1 ∧ m = n then 1 else 0)| ≤ K J ^ (-A) := by
  have hδ : 0 < 1-2*a := by linarith
  obtain ⟨K₁,h₁⟩ := detector_gram_range H hh _ A hδ hA
  obtain ⟨K₂,h₂⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop (s:ℝ)))
  refine ⟨max K₁ K₂,?_⟩
  intro J hk m n hm hn hm' hn' hc hd
  obtain ⟨hk₁,hk₂⟩ := max_le_iff.mp hk
  have hk' := zero_lt_one.trans (weight_gt J)
  refine h₁ J hk₁ s m n hs hm hn ?_ hc hd
  calc
    (s:ℝ)*m*n ≤ K J ^ (1-2*a) * (K J ^ a)^2 * (K J ^ a)^2 :=
      mul_le_mul (mul_le_mul (h₂ _ hk₂) hm' (by positivity) (by positivity))
        hn' (by positivity) (by positivity)
    _ = K J ^ (2-(1-2*a)) := by
      rw [← Real.rpow_mul_natCast hk'.le,← Real.rpow_add hk',← Real.rpow_add hk']
      congr 1
      push_cast
      ring

variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

theorem detector_gram (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (s : ℕ) (hs : 0 < s) :
    ∃ K₀ : ℝ, ∀ J : Instance, K₀ ≤ K J → ∀ m n : ℕ,
      0 < m → 0 < n → (m:ℝ) ≤ (K J ^ dl.a)^2 → (n:ℝ) ≤ (K J ^ dl.a)^2 →
      s.Coprime m → s.Coprime n →
      |mean J.F (fun i => eigen J.F i s * (eigen J.F i m * eigen J.F i n)) -
        (if s = 1 ∧ m = n then 1 else 0)| ≤ K J ^ (-(12:ℝ)) :=
  detector_gram_fixed H hh s hs dl.a 12 (by norm_num; linarith only [dl.pos,dl.lt]) (by norm_num)

end QuadraticTwists.Arithmetic.Joint
