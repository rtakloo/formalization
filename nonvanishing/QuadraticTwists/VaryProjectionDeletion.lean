import QuadraticTwists.VaryProjectionCutoff
import QuadraticTwists.MovingGaussian

/-! The trimmed and one-twist short sums differ by o(1) in Petersson
mean square. Subtract their variances before applying the trace estimate.
The trimmed set need not contain any given fixed unramified prime. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VaryProjection.Trimmed
open Sieve TraceError Real Filter Topology Finset Gaussian LogTilt
open ShortGaussian PrimeMoment VaryRows
open Transfer hiding c
open scoped Classical

theorem deleted_square (J : ℕ → Instance) (P : Finset ℕ) {a : ℝ}
    (E : PrimeEstimates) (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hp : ∀ p ∈ P, Nat.Prime p) (ha : 0 < a) (ha' : a < 1/3)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hd : Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0))
    (S : ℕ → Finset ℕ) (hs : ∀ᶠ k in atTop, S k ⊆ shortSet J P a k)
    (hv : Tendsto (fun k => cov (S k) (movingRow J k) (movingRow J k)) atTop (𝓝 1)) :
    Tendsto (fun k => mean (J k).F fun i =>
      ((coord J P a).Z k i - poly (S k) (movingRow J k) (J k).F i)^2) atTop (𝓝 0) := by
  let U := shortSet J P a
  let T := fun k => U k \ S k
  let x := movingRow J
  obtain ⟨δ,hδ,hb,hq⟩ := subpower_range J ha' hd
  obtain ⟨y,h⟩ := moving_rows J P E hp hδ one_pos ha ha' hw hq
  have ht (k) : T k ⊆ U k := sdiff_subset
  have h0 : Tendsto (fun k => cov (T k) (x k) (x k)) atTop (𝓝 0) := by
    have hl := h.self₁.sub hv
    rw [sub_self] at hl
    exact hl.congr' (hs.mono fun k hk => (sum_sdiff_eq_sub hk).symm)
  have hf : Diffuse T x y := by
    obtain ⟨u,e,V,he,hh'⟩ := h.envelope
    refine ⟨fun k p hm => h.prime k p (ht k hm),u,e,V,he,?_⟩
    filter_upwards [hh'] with k hk
    exact ⟨hk.1,(sum_le_sum_of_subset_of_nonneg (ht k) (fun _ _ _ => sq_nonneg _)).trans hk.2.1,
      fun p hm => hk.2.2 p (ht k hm)⟩
  have hl : Tendsto (fun k => mixed (T k) (x k) (y k) 2 0 1) atTop (𝓝 0) := by
    have hc := contraction_limit hf (z := x) (.inl rfl) 1 0
    simpa only [mixed,contraction,walk,if_true,Nat.cast_one,Nat.cast_zero,one_mul,mul_one,
      zero_mul,add_zero,sub_add_cancel] using hc.add h0
  have cost (w : ℕ → ℕ → ℝ)
      (hc : ∀ᶠ k in atTop, 2 * (∑ p ∈ U k, |w k p|) ≤ K (J k)^2) :
      ∀ᶠ k in atTop, 2 * (∑ p ∈ T k, |w k p|) ≤ K (J k)^2 :=
    hc.mono fun k hk => (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (ht k) (fun _ _ _ => abs_nonneg _)) (by norm_num)).trans hk
  obtain ⟨b,hb,hb',hs'⟩ := h.short (2+0)
  have hm := pair_tested H hh hw 2 0 hf (cost x h.cost₁) (cost y h.cost₂)
    ⟨b,hb,hb',hs'.mono fun k hk p hn => hk p (ht k hn)⟩ 1 one_pos
    (Eventually.of_forall fun _ _ _ => Nat.coprime_one_left _)
  have hu := hm.add ((center_trace J H hw one_pos).mul hl)
  simp only [sub_add_cancel,mul_zero,add_zero,moment,pow_zero,eigen_one,one_mul,mul_one] at hu
  refine hu.congr' ?_
  filter_upwards [hs] with k hk
  apply congrArg (mean (J k).F)
  funext i
  rw [← short_coordinate,poly,poly,poly,sum_sdiff_eq_sub hk]

end QuadraticTwists.Arithmetic.Joint.VaryProjection.Trimmed
