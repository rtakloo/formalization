import QuadraticTwists.MovingHarmonic
import QuadraticTwists.TailLaw

/-! # Both local laws in the interval lower bound of Theorem 18.1 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve Transfer TraceError Finset Filter Topology Gaussian MeasureTheory Intervals
open scoped Classical
attribute [local instance] satoTate_probability satoTate_openPos satoTate_noAtoms

variable (J : ℕ → Instance) (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) {δ M : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1/2) (hm : 0 < M)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (T : Inputs (fun k => (J k).F)) (D : Ramanujan) (hn : CentralNonnegative J)
    (L : MethodOfMoments) (I : Set ℝ) (hi : I.OrdConnected) (ho : IsOpen I)
include E H F hd hd' hm hw hq hs T hn L hi ho

theorem counting_interval (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (G : Cube P → ℝ) (hc : Continuous G) (hG : ∀ z, 0 ≤ G z) :
    let x := fun k => coords P hp D (J k).F
    Moments.Lower (fun k =>
      (∑ i ∈ logWindow J I k, (1 / ((J k).F.d:ℝ)) * G (x k i)) -
      (fraction δ * normalMass I) * (∑ i, (1 / ((J k).F.d:ℝ)) * G (x k i))) 0 := by
  have hq₀ := hq
  intro x
  obtain ⟨C,hC⟩ := (isCompact_range hc).bddAbove
  have hb (k i) : |G (x k i)| ≤ |C| := by
    rw [abs_of_nonneg (hG _)]
    exact (hC (Set.mem_range_self _)).trans (le_abs_self C)
  suffices hres : Moments.Lower (fun k =>
      (∑ i ∈ logWindow J I k, G (x k i)) / (J k).F.d -
      (fraction δ * normalMass I) * ((∑ i, G (x k i)) / (J k).F.d)) 0 by
    simpa only [← mul_sum,mul_one,div_eq_inv_mul] using hres
  refine natural_test T (fun k => logWindow J I k) (fun k i => G (x k i))
    (abs_nonneg C) hb ?_
  intro N
  let Q := P ∪ places N
  have hq : ∀ p ∈ Q, Nat.Prime p :=
    fun p h => (mem_union.mp h).elim (hp p) (places_prime N p)
  let g : Cube Q → ℝ := fun z => G (fun p => z ⟨p.val,mem_union_left _ p.property⟩)
  have hg : Continuous g := hc.comp (continuous_pi fun _ => continuous_apply _)
  let B := fun z => g z * max (cubeObs Q N z) 0
  have ht := interval_surplus J E H F hd hd' hm hw hq₀ hs T D hn L I hi ho Q hq B
    (hg.mul ((cubeObs_cont Q N).max continuous_const))
    (fun _ => mul_nonneg (hG _) (le_max_right _ _))
  have eq (k i) : weight (J k).F i * B (coords Q hq D (J k).F i) = raw (J k).F N i * G (x k i) := by
    unfold B raw
    rw [cubeObs_eval Q hq D H.hecke N subset_union_right]
    change weight (J k).F i * (G (x k i) * max (observable (J k).F N i) 0) = _
    ring
  simpa only [eq] using ht

omit T in
theorem interval_laws (hω : ∀ k i, 0 < weight (J k).F i)
    {V : ∀ k, Fin (J k).F.d → ℝ} {A : ℤ → ℝ}
    (heich : EichlerSelberg (fun k => (J k).F) A)
    (hsym : SymmetricSquare (fun k => (J k).F) V)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    let x := fun k => coords P hp D (J k).F
    let s := logWindow J I
    let ρ := fraction δ * normalMass I
    LocalResult satoTate P (fun _ => 1) x (fun k => (law J hω k).w) s ρ ∧
    LocalResult satoTate P (cubeDensity P) x (fun k => (uniform (J k).F).w) s ρ := by
  intro x s ρ
  have hr : 0 ≤ ρ := mul_nonneg (div_nonneg (by linarith) (by positivity))
    (div_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le) (Real.sqrt_nonneg _))
  let T := from_formulas J H.first.petersson hw hω heich hsym
  have hm' := mass_limit J H.first.petersson hw
  constructor
  · refine local_result satoTate P _ continuous_const (fun _ => zero_lt_one)
      x _ (fun k => (law J hω k).nonneg) s hr ?_ ?_
    · intro G hg
      have hl := (harmonic_vertical J P hp D H.hecke H.first.petersson hw hω
        satoTate satoTate_ortho G hg).div hm' one_ne_zero
      rw [div_one] at hl
      exact hl.congr fun k => (normalized_sum _ (hω k) _ (fun i => G (x k i))).symm
    · have hn₀ := hn
      intro G hg hn
      have hl := interval_surplus J E H F hd hd' hm hw hq hs T D hn₀ L I hi ho P hp G hg hn
      have hx := Moments.lower_ratio (b := 0) (by rw [one_mul]; exact hl) hm' zero_lt_one
      simp only [law,normalized_sum,← mul_div_assoc,← sub_div]
      exact hx
  · exact local_result satoTate P _ (density_continuous P hp) (density_pos P hp)
      x _ (fun k => (uniform (J k).F).nonneg) s hr
      (ordinary_vertical J P hp D H.hecke H.first.petersson hw T satoTate satoTate_ortho)
      (counting_interval J E H F hd hd' hm hw hq hs T D hn L I hi ho P hp)


end QuadraticTwists.Arithmetic.Joint.LogTilt
