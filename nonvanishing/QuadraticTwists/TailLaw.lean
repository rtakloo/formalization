import QuadraticTwists.MovingTail

/-! # The upper tail in Theorem 18.1 for both normalized measures -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve Transfer TraceError Finset Filter Topology Real Gaussian ShortGaussian MeasureTheory
open scoped Classical
attribute [local instance] satoTate_probability


def upperTail (J : ℕ → Instance) (l : ℝ) (k : ℕ) :=
  univ.filter fun i => (J k).X.central i ≠ 0 ∧ l ≤ centralLog (J k) i

theorem tail_from_below (J : ℕ → Instance) (l : ℝ)
    (w : ∀ k, Fin (J k).F.d → ℝ) (hn : ∀ k i, 0 ≤ w k i) {m : ℝ}
    (ht : Tendsto (fun k => ∑ i, w k i) atTop (𝓝 m))
    (hb : Moments.Lower (fun k => ∑ i ∈ below J l k, w k i) (Φ l * m)) :
    limsup (fun k => ∑ i ∈ upperTail J l k, w k i) atTop ≤ m * (1 - Φ l) := by
  have hu : ∀ᶠ k in atTop, ∑ i ∈ upperTail J l k, w k i ≤ m+1 :=
    (ht.eventually_lt_const (lt_add_one m)).mono fun k hk =>
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hn k i)).trans hk.le
  have hl : ∀ᶠ k in atTop, 0 ≤ ∑ i ∈ upperTail J l k, w k i :=
    Eventually.of_forall fun k => sum_nonneg fun i _ => hn k i
  apply (limsup_le_iff (isCoboundedUnder_le_of_eventually_le _ hl)
    (isBoundedUnder_of_eventually_le hu)).mpr
  intro p hp
  obtain ⟨q,hq,hqp⟩ := exists_between hp
  filter_upwards [hb (m-q) (by nlinarith),ht.eventually_lt_const
    (show m < m+(p-q) by linarith)] with k hk hk'
  have he : (∑ i ∈ below J l k, w k i) + (∑ i ∈ upperTail J l k, w k i) = ∑ i, w k i := by
    simpa only [below,upperTail,not_or,not_lt,ne_eq] using sum_filter_add_sum_filter_not univ
      (fun i => (J k).X.central i = 0 ∨ centralLog (J k) i < l) (w k)
  linarith

open Intervals
variable (J : ℕ → Instance) (E : PrimeEstimates) (H : FirstMoment.External)
    (hh : SecondStart.Hecke) {δ M : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1/2) (hm : 0 < M)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (T : Inputs (fun k => (J k).F)) (D : Ramanujan) (hn : CentralNonnegative J)
    (L : MethodOfMoments) (l : ℝ)
include E H hh hd hd' hm hw hq hs T hn L

theorem counting_below (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (G : Cube P → ℝ) (hc : Continuous G) (hG : ∀ z, 0 ≤ G z) :
    let x := fun k => coords P hp D (J k).F
    Moments.Lower (fun k =>
      (∑ i ∈ below J l k, (1 / ((J k).F.d:ℝ)) * G (x k i)) -
      Φ l * (∑ i, (1 / ((J k).F.d:ℝ)) * G (x k i))) 0 := by
  have hq₀ := hq
  intro x
  obtain ⟨C,hC⟩ := (isCompact_range hc).bddAbove
  have hb (k i) : |G (x k i)| ≤ |C| := by
    rw [abs_of_nonneg (hG _)]
    exact (hC (Set.mem_range_self _)).trans (le_abs_self C)
  suffices hres : Moments.Lower (fun k =>
      (∑ i ∈ below J l k, G (x k i)) / (J k).F.d -
      Φ l * ((∑ i, G (x k i)) / (J k).F.d)) 0 by
    simpa only [← mul_sum,mul_one,div_eq_inv_mul] using hres
  refine natural_test T (fun k => below J l k) (fun k i => G (x k i))
    (abs_nonneg C) hb ?_
  intro N
  let Q := P ∪ places N
  have hq : ∀ p ∈ Q, Nat.Prime p :=
    fun p h => (mem_union.mp h).elim (hp p) (places_prime N p)
  let g : Cube Q → ℝ := fun z => G (fun p => z ⟨p.val,mem_union_left _ p.property⟩)
  have hg : Continuous g := hc.comp (continuous_pi fun _ => continuous_apply _)
  let B := fun z => g z * max (cubeObs Q N z) 0
  have ht := below_surplus J E H hh hd hd' hm hw hq₀ hs T D hn L l Q hq B
    (hg.mul ((cubeObs_cont Q N).max continuous_const))
    (fun _ => mul_nonneg (hG _) (le_max_right _ _))
  have eq (k i) : weight (J k).F i * B (coords Q hq D (J k).F i) = raw (J k).F N i * G (x k i) := by
    unfold B raw
    rw [cubeObs_eval Q hq D hh N subset_union_right]
    change weight (J k).F i * (G (x k i) * max (observable (J k).F N i) 0) = _
    ring
  simpa only [eq] using ht

theorem upper_tail (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (G : Cube P → ℝ) (hc : Continuous G) (hG : ∀ z, 0 ≤ G z) :
    let g := fun k i => G (coords P hp D (J k).F i)
    let ν := Measure.pi fun _ : ↥P => satoTate
    limsup (fun k => ∑ i ∈ upperTail J l k, (law J T.pos k).w i * g k i) atTop ≤
      (∫ z, G z ∂ν) * (1 - Φ l) ∧
    limsup (fun k => ∑ i ∈ upperTail J l k, (uniform (J k).F).w i * g k i) atTop ≤
      (∫ z, G z * cubeDensity P z ∂ν) * (1 - Φ l) := by
  intro g ν
  constructor
  · have ht : Tendsto (fun k => ∑ i, weight (J k).F i * g k i) atTop (𝓝 (∫ z, G z ∂ν)) := by
      simpa only [mul_one] using harmonic_vertical J P hp D hh H.petersson hw T.pos
        satoTate satoTate_ortho G hc
    have hb := lower_add_limit (below_surplus J E H hh hd hd' hm hw hq hs T D hn L l P hp G hc hG) ht
    have hm' := mass_limit J H.petersson hw
    refine tail_from_below J l _ (fun k i => mul_nonneg ((law J T.pos k).nonneg i) (hG _)) ?_ ?_
    · simp only [law,normalized_sum]
      simpa only [div_one] using ht.div hm' one_ne_zero
    · simp only [law,normalized_sum]
      exact Moments.lower_ratio (by rw [one_mul]; exact hb) hm' zero_lt_one
  · have ht := ordinary_vertical J P hp D hh H.petersson hw T satoTate satoTate_ortho G hc
    exact tail_from_below J l _ (fun k i => mul_nonneg ((uniform (J k).F).nonneg i) (hG _)) ht
      (lower_add_limit (counting_below J E H hh hd hd' hm hw hq hs T D hn L l P hp G hc hG) ht)

omit T in
theorem upper_tail_from_formulas (hω : ∀ k i, 0 < weight (J k).F i)
    {V : ∀ k, Fin (J k).F.d → ℝ} {A : ℤ → ℝ}
    (heich : EichlerSelberg (fun k => (J k).F) A)
    (hsym : SymmetricSquare (fun k => (J k).F) V)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (G : Cube P → ℝ) (hc : Continuous G) (hG : ∀ z, 0 ≤ G z) :
    let g := fun k i => G (coords P hp D (J k).F i)
    let ν := Measure.pi fun _ : ↥P => satoTate
    limsup (fun k => ∑ i ∈ upperTail J l k, (law J hω k).w i * g k i) atTop ≤
      (∫ z, G z ∂ν) * (1 - Φ l) ∧
    limsup (fun k => ∑ i ∈ upperTail J l k, (uniform (J k).F).w i * g k i) atTop ≤
      (∫ z, G z * cubeDensity P z ∂ν) * (1 - Φ l) :=
  upper_tail J E H hh hd hd' hm hw hq hs (from_formulas J H.petersson hw hω heich hsym)
    D hn L l P hp G hc hG

end QuadraticTwists.Arithmetic.Joint.LogTilt
