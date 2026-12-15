import QuadraticTwists.SmallProductWalk
import QuadraticTwists.VarySquareRemainder
import QuadraticTwists.VarySquareSix

/-! # Theorem 20.3. Moving local tests in the mixed walk comparison -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve.SmallProduct
open Finset Real Filter Topology TraceError Joint Joint.WalkTrace Joint.PrimeMoment
open MixedTransport HarmonicBox SharpDiagonal

variable (R : Pair) (P : Finset ℕ) {T : Finset ℕ} (x y : ℕ → ℝ) (i j : ℕ)

theorem shift (ht : T ⊆ ShortGaussian.supportSet P (K (first R)))
    {s : ℕ} (hs : LocalIndex P s) (n : ℕ) (hn : 0 < n) (hc : s.Coprime n) :
    insertPair T x y i j (mixedMain R) (s*n) =
      crossCoeff R.D₁ R.D₂ s * insertPair T x y i j (mixedMain R) n := by
  have hp : ∀ p ∈ T, Nat.Prime p ∧ p.Coprime s := by
    intro p h
    obtain ⟨ha,hb⟩ := mem_sdiff.mp (ht h)
    have hpr := (mem_filter.mp ha).2
    exact ⟨hpr,hpr.coprime_iff_not_dvd.mpr fun hd => hb (hs.2 p hpr hd)⟩
  have he (m : ℕ) (_ : 0 < m) (hm : s.Coprime m) : mixedMain R (s*m) =
      crossCoeff R.D₁ R.D₂ s * (mixedMain R m - 0 * mixedMain R m) := by
    rw [mixedMain_eq,mixedMain_eq,crossCoeff_coprime _ _ hm]
    ring
  simpa only [zero_mul,sub_zero] using act_shift hp x _ _ _ _ (act_shift hp y _ _ _ _ he j) i n hn hc

def untested (T : Finset ℕ) (x y : ℕ → ℝ) (i j : ℕ) (a : ℝ) :=
  let L := box (first R) P a
  let G := box (second R) P a
  paired L G (contract (insertPair T x y i j (mixedMain R)) 1) /
    (4*L.normalizer*G.normalizer)

theorem local_form (ht : T ⊆ ShortGaussian.supportSet P (K (first R)))
    (a : ℝ) (S : Finset ℕ) (γ : ℕ → ℝ) (hs : ∀ s ∈ S, LocalIndex P s) :
    let L := box (first R) P a
    let G := box (second R) P a
    WalkTrace.form L G S γ (insertPair T x y i j (mixedMain R)) /
      (4*L.normalizer*G.normalizer) =
      (∑ s ∈ S, γ s * crossCoeff R.D₁ R.D₂ s) * untested R P T x y i j a := by
  intro L G
  simp only [untested,WalkTrace.form,← mul_div_assoc,sum_mul]
  congr 1
  refine sum_congr rfl fun s h => ?_
  rw [mul_assoc]
  congr 1
  simp only [paired,contract,one_mul,mul_sum]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => sum_congr rfl fun b hb => ?_
  obtain ⟨_,_,hn,hc⟩ := SharpDiagonal.reduced (ix_pos L m) (ix_pos G n)
    (local_index_coprime L m (hs s h).2) (local_index_coprime G n (hs s h).2) hb
  rw [shift R P x y i j ht (hs s h) _ hn hc]
  ring

theorem untested_zero {A : Box} {a : ℝ}
    (h : Fits R A (box (first R) P a) (box (second R) P a)) :
    let L := box (first R) P a
    let G := box (second R) P a
    untested R P T x y 0 0 a =
      (4*Lproduct R * baseline R A L G)/(4*L.normalizer*G.normalizer) := by
  intro L G
  unfold untested
  dsimp only
  change paired L G (contract (mixedMain R) 1) / _ = _
  rw [pad_walk h (Cross.factors R A univ)]
  simp only [funext (masked_initial h)]
  rfl

theorem untested_comparison {a : ℝ} {A : Box}
    (h : Fits R A (box (first R) P a) (box (second R) P a))
    (ha : 0 < a) {Y : ℝ} (hy : 1 ≤ Y)
    (hs : T ⊆ (box (first R) P a).support) (hs' : T ⊆ (box (second R) P a).support)
    (ht : ∀ p ∈ T, (p:ℝ) ≤ Y)
    (hb : ∀ p, |x p| ≤ 1/√(p:ℝ) ∧ |y p| ≤ 1/√(p:ℝ)) :
    let L := box (first R) P a
    let G := box (second R) P a
    |untested R P T x y i j a - mixed T x y i j 1 * untested R P T x y 0 0 a| ≤
      Offset.cost T (i+j) ^ (i+j) * (|4*Lproduct R| * budget R A Y (i+j)) /
        (4*L.normalizer*G.normalizer) := by
  intro L G
  have hx : 1 ≤ A.X := h.lengthL ▸ valid (first R) P ha
  have hf := walk_estimate h hx hy hs hs' ht (fun p _ => (hb p).1) (fun p _ => (hb p).2) i j
  have hl := L.normalizer_pos (valid _ _ ha)
  have hg := G.normalizer_pos (valid _ _ ha)
  have he := untested_zero (T:=T) R P x y h
  dsimp only at he
  rw [he,untested]
  rw [← mul_div_assoc,← sub_div,abs_div,
    abs_of_pos (by positivity : 0 < 4*L.normalizer*G.normalizer)]
  refine div_le_div_of_nonneg_right ?_ (by positivity : 0 ≤ 4*L.normalizer*G.normalizer)
  refine le_trans (le_of_eq ?_) hf
  congr 2
  ring

theorem weighted_coefficients {S : Finset ℕ} {γ : ℕ → ℕ → ℝ} {G : ℝ}
    (hG : 0 ≤ G) (hs : ∀ s ∈ S, LocalIndex P s)
    (hγ : ∀ k, ∑ s ∈ S, |γ k s| * √(s:ℝ) ≤ G) :
    ∃ B : ℝ, 0 < B ∧ ∀ k, ∀ s ∈ S, |γ k s| ≤ B := by
  refine ⟨G+1,by positivity,?_⟩
  intro k s h
  have ht : 1 ≤ (s:ℝ) := by exact_mod_cast (hs s h).1
  exact (le_mul_of_one_le_right (abs_nonneg _) (one_le_sqrt.mpr ht)).trans
    ((single_le_sum (f:=fun t => |γ k t| * √(t:ℝ)) (fun _ _ => by positivity) h).trans
      ((hγ k).trans (le_add_of_nonneg_right zero_le_one)))

theorem local_factor_bound (r : ℕ) :
    |if r = 1 then ∏ p ∈ P, (1-alpha R.D₁ p*alpha R.D₂ p) else 0| ≤ (2:ℝ)^P.card := by
  split
  · rw [Finset.abs_prod,← prod_const]
    apply prod_le_prod (fun _ _ => abs_nonneg _)
    intro p h
    have h₁ := FirstMoment.character R.D₁ p
    have h₂ := FirstMoment.character R.D₂ p
    have hv : |alpha R.D₁ p * alpha R.D₂ p| ≤ 1 :=
      (abs_mul _ _).trans_le (mul_le_one₀ h₁ (abs_nonneg _) h₂)
    exact (abs_sub _ _).trans (by rw [abs_one]; linarith)
  simp

end QuadraticTwists.Arithmetic.Sieve.SmallProduct
