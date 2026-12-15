import QuadraticTwists.SimpleZeroDivisors

/-! §21.1. Local shifts of a mixed diagonal are harmless under the
unshifted coefficient limits (21.5), even when the test contains
ramified primes or the local character values have no limit. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve TraceError Filter Topology Finset Real Typical HarmonicBox DiffTrace
open scoped ContDiff

theorem translate_test (I : Instance) (u : ℕ × ℕ) (L : Kernel →ₗ[ℝ] ℝ) (m n : ℕ) :
    L (translate I u (power m n)) =
      transMoment (coordLog I u.1)
        (fun i => transMoment (coordLog I u.2) (fun j => L (power i j)) n) m := by
  have h : translate I u (power m n) =
      ∑ i ∈ range (m+1), ∑ j ∈ range (n+1),
        ((coordLog I u.1)^(m-i)*(m.choose i:ℝ) * ((coordLog I u.2)^(n-j)*(n.choose j:ℝ))) •
          power i j := by
    funext x y
    simp only [translate,power,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [add_pow,add_pow]
    simp only [sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [h]
  simp only [map_sum,map_smul,smul_eq_mul,transMoment,sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem translate_eval (I : Instance) (u : ℕ × ℕ) (L : Kernel →ₗ[ℝ] ℝ)
    (j k : ℕ) (c : Coeff) :
    L (translate I u (DiffTrace.eval j k c power)) =
      pairing j k c (fun m n => L (translate I u (power m n))) := by
  have h : translate I u (DiffTrace.eval j k c power) =
      ∑ b ∈ range (k+1), ∑ m ∈ range (j+b+2), ∑ n ∈ range (k-b+1),
        c b m n • translate I u (power m n) := by
    funext x y
    simp only [translate,DiffTrace.eval,pairing,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [h]
  simp only [pairing,map_sum,map_smul,smul_eq_mul]

variable (J : ℕ → Instance) (P : Finset ℕ) {a : ℝ} (hw : Tendsto (fun k => K (J k)) atTop atTop)

include hw in
theorem translate_limit (u : ℕ × ℕ) (L : ℕ → Kernel →ₗ[ℝ] ℝ) {W : ℕ → ℕ → ℝ}
    (h : ∀ i j, Tendsto (fun k => L k (power i j)) atTop (𝓝 (W i j))) (m n : ℕ) :
    Tendsto (fun k => L k (translate (J k) u (power m n))) atTop (𝓝 (W m n)) := by
  simp_rw [translate_test]
  have hh (i : ℕ) := trans_limit (coordLog_limit J hw u.2)
    (W := fun k j => L k (power i j)) (w := W i) (h i)
  exact trans_limit (coordLog_limit J hw u.1)
    (W := fun k i => transMoment (coordLog (J k) u.2) (fun j => L k (power i j)) n)
    (w := fun i => W i n) (fun i => hh i n) m

variable (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    {δ m : ℝ} (hd : 0 ≤ δ) (hm : 0 < m)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ m*K (J k)^δ)
    (ha : 0 < a) (ha' : a < Residue.length δ)
    (H : SecondStart.Hecke) (st : StirlingRatio)

include hw E hp hd hm hq ha ha' H st

theorem mixed_from_coefficients (j i : ℕ) {g f : ℝ → ℝ}
    (hg : Rank.Test a g) (hf : Rank.Test a f)
    (hE : TraceBound J (fun k r => tracePair (J k) (derivativeStat J j k) (derivativeStat J i k) r -
      mixedDiagonal (J k) j i r))
    (hW : ∀ m n, Tendsto (fun k =>
      pairFunctional (boxAt (J k) P a) (extension a g) (extension a f) (power m n))
        atTop (𝓝 (coeffTest a g f m n))) :
    Modes J P (fun k l => Y J P a j g k l * Y J P a i f k l) (Residue.action a j i g f) := by
  let c := Residue.action a j i g f
  let L := fun k => pairFunctional (boxAt (J k) P a) (extension a g) (extension a f)
  let D := fun k => DiffTrace.eval j i (actual (K (J k)) (T (J k)) (J k).D.q j i) power
  apply mixed_modes J P E hp hd hm hw hq H ha ha' (derivativeStat J j) (derivativeStat J i)
    (extension a g) (extension a f) (extension_test ha hg).1.continuous.continuousOn
    (extension_test ha hf).1.continuous.continuousOn (fun k => mixedDiagonal (J k) j i)
    hE (tendsto_const_nhds (x := c))
  intro s hs
  have ht (u : ℕ × ℕ) :
      Tendsto (fun k => L k (translate (J k) u (D k))) atTop (𝓝 c) := by
    have h := action_limit (T := fun k => T (J k)) (q := fun k => (J k).D.q) st hw
      (Eventually.of_forall fun k => ⟨(J k).D.positive,rfl⟩) j i a hg.1 hf.1
      (W := fun k m n => L k (translate (J k) u (power m n))) (translate_limit J hw u L hW)
    exact h.congr fun k => (translate_eval (J k) u (L k) j i _).symm
  have hl := tendsto_finset_sum s.divisorsAntidiagonal fun u _ => ht u
  simp only [sum_const,nsmul_eq_mul] at hl
  have hu := hl.sub_const (tau s * c)
  change Tendsto _ _ (𝓝 (tau s * c - tau s * c)) at hu
  rw [sub_self] at hu
  have hb : ∀ᶠ k in atTop, |cq (J k).D * alpha (J k).D s / factor (J k) P| ≤ 2^P.card := by
    filter_upwards [denominator J P E hp hd hm hw hq] with k hk
    have hc : 0 ≤ cq (J k).D := by unfold cq; positivity
    rw [abs_div,abs_mul,abs_of_nonneg hc,abs_of_pos hk.1,div_le_iff₀ hk.1]
    exact (mul_le_of_le_one_right hc (FirstMoment.character _ _)).trans (factor_ratio _ P hp)
  apply (bounded_mul_zero hb hu).congr
  intro k
  rw [diagonal_pair _ _ _ _ _ hs]
  unfold L D
  ring

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
