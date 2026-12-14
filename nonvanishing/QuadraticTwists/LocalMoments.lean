import QuadraticTwists.LocalConditions
import QuadraticTwists.PairMoments

/-! # The individual moments in Proposition 12.1 for continuous tests

The limiting coefficient is the product Sato–Tate integral. No ordinary
trace or symmetric-square formula is needed. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Real Finset Filter Topology TraceError Instance Transfer MeasureTheory

theorem continuous_moments (J : ℕ → Instance) {a : ℝ} (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (D : Ramanujan) (hω : ∀ k i, 0 < weight (J k).F i)
    (E : PrimeEstimates) (H : SquareTrace.External) (F : Active.Fourier)
    (ha : 0 < a) (ha' : a < 1/3) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0))
    (G : Cube P → ℝ) (hg : Continuous G) :
    let f := fun k i => G (coords P hp D (J k).F i)
    let m := ∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)
    Tendsto (fun k => mean (J k).F fun i => f k i * (box (J k) P a).value i) atTop (𝓝 m) ∧
    Tendsto (fun k => mean (J k).F fun i => f k i * (box (J k) P a).value i ^ 2)
      atTop (𝓝 (m * (1 + 1/a))) := by
  intro f m
  obtain ⟨δ,hd,hδ,hc⟩ := subpower_range J ha' hq
  have h2 := local_second J P E H F hp hd zero_lt_one ha hδ hw hs hc
  obtain ⟨hsize,hlog⟩ := normalizers J P E hp hd zero_lt_one ha hw hc
  have hmain : Tendsto (fun k => expectationTwo (box (J k) P a)) atTop (𝓝 (1+1/a)) := by
    have ht := (hsize.mul (hq.const_add 1)).add hlog
    rw [add_zero,mul_one,add_comm] at ht
    apply ht.congr
    intro k
    have hk := zero_lt_one.trans (weight_gt (J k))
    have hq' := zero_lt_one.trans_le (conductor_ge (J k).D)
    simp only [expectationTwo,Box.C,box,Real.log_mul hk.ne' hq'.ne',add_div,
      div_self (Real.log_pos (weight_gt _)).ne']
  letI := satoTate_probability
  have hv : Tendsto (fun k => mean (J k).F (f k)) atTop (𝓝 m) := by
    simpa only [mul_one] using
      harmonic_vertical J P hp D H.hecke H.first.petersson hw hω satoTate satoTate_ortho G hg
  have he := approximate_cube P hp D H.hecke G hg
  obtain ⟨hl,hq'⟩ := center_bounds J P ha hd zero_lt_one H.first.petersson E hp hw hc hω h2
  constructor
  · have ht := (approx_centered J P hω _ he _ hl
      (center_linear J P H.first H.hecke hp zero_lt_one ha (by linarith) hw hs hc)).add hv
    rw [zero_add] at ht
    refine ht.congr fun k => ?_
    dsimp only [mean,f]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  · have ht := (approx_centered J P hω _ he _ hq'
      (center_square J P ha hd zero_lt_one H.first.petersson E hp hw hc h2)).add (hv.mul hmain)
    rw [zero_add] at ht
    refine ht.congr fun k => ?_
    dsimp only [mean,f]
    rw [Finset.sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring

end QuadraticTwists.Arithmetic.Sieve
