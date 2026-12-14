import QuadraticTwists.MovingSize
import QuadraticTwists.LocalConditions

/-! # The sharper size conclusion of Theorem 18.1 for both normalized laws -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve TraceError Filter Topology Finset Transfer
attribute [local instance] satoTate_probability satoTate_openPos satoTate_noAtoms

theorem normalized_sum (X : Population) (hω : ∀ i, 0 < weight X i)
    (s : Finset (Fin X.d)) (g : Fin X.d → ℝ) :
    (∑ i ∈ s, (tilted X 1 hω).w i * g i) =
      (∑ i ∈ s, weight X i * g i) / total X 1 := by
  have ht : 0 < total X 1 := by
    simp only [total,raw_one]
    have h : Nonempty (Fin X.d) := ⟨⟨0,X.positive⟩⟩
    exact sum_pos (fun i _ => hω i) univ_nonempty
  rw [eq_div_iff ht.ne',mul_comm,mul_sum]
  exact sum_congr rfl fun i _ => by rw [← mul_assoc,Transfer.scaled,raw_one]

theorem sharper_size (J : ℕ → Instance) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (E : PrimeEstimates) (H : SquareTrace.External) (F : Active.Fourier)
    (D : Ramanujan) (hω : ∀ k i, 0 < weight (J k).F i)
    {L : ∀ k, Fin (J k).F.d → ℝ} {A : ℤ → ℝ}
    (heich : EichlerSelberg (fun k => (J k).F) A)
    (hsym : SymmetricSquare (fun k => (J k).F) L)
    {δ M : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1/2) (hm : 0 < M)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    (h : ℕ → ℝ) (hh : Tendsto h atTop atTop) :
    let x := fun k => coords P hp D (J k).F
    let s := fun k => thresholdSet (J k) (sizeCut J h k)
    let ρ := (1-2*δ)/(4+δ)
    LocalResult satoTate P (fun _ => 1) x (fun k => (law J hω k).w) s ρ ∧
    LocalResult satoTate P (cubeDensity P) x (fun k => (uniform (J k).F).w) s ρ := by
  intro x s ρ
  have hr : 0 ≤ ρ := div_nonneg (by linarith) (by positivity)
  let T := from_formulas J H.first.petersson hw hω heich hsym
  have ht := surplus_at J P hp E H F T D hd hd' hm (sizeCut J h) hw hs hq
    (fun Q hQ _ ha ha' => size_smoothing J Q E H hQ hd hm ha ha' hw hq T.pos D h hh F hs)
  have hm' := mass_limit J H.first.petersson hw
  constructor
  · refine local_result satoTate P _ continuous_const (fun _ => zero_lt_one)
      x _ (fun k => (law J hω k).nonneg) s hr ?_ ?_
    · intro G hg
      have hl := (harmonic_vertical J P hp D H.hecke H.first.petersson hw hω
        satoTate satoTate_ortho G hg).div hm' one_ne_zero
      rw [div_one] at hl
      exact hl.congr fun k => (normalized_sum _ (hω k) _ (fun i => G (x k i))).symm
    · intro G hg hn
      have hl := (ht G hg hn).1
      have hx := Moments.lower_ratio (b := 0) (by rw [one_mul]; exact hl) hm' zero_lt_one
      simp only [law,normalized_sum,← mul_div_assoc,← sub_div]
      exact hx
  · exact local_result satoTate P _ (density_continuous P hp) (density_pos P hp)
      x _ (fun k => (uniform (J k).F).nonneg) s hr
      (ordinary_vertical J P hp D H.hecke H.first.petersson hw T satoTate satoTate_ortho)
      (fun G hg hn => (ht G hg hn).2)


open MeasureTheory in
/-- Apply to either projection of sharper_size to recover the liminf in §18. -/
theorem size_liminf {P : Finset ℕ} {d : ℕ → ℕ} {x : ∀ k, Fin (d k) → Cube P}
    {μ : Gaussian.Laws d} {s : Gaussian.Event d} {ρ : ℝ} {g : Cube P → ℝ}
    (ht : LocalResult satoTate P g x (fun k => (μ k).w) s ρ)
    (G : Cube P → ℝ) (hc : Continuous G) (hn : ∀ z, 0 ≤ G z) :
    ρ * (∫ z, G z * g z ∂(Measure.pi fun _ : ↥P => satoTate)) ≤
      liminf (fun k => ∑ i ∈ s k, (μ k).w i * G (x k i)) atTop := by
  let m := ∫ z, G z * g z ∂(Measure.pi fun _ : ↥P => satoTate)
  let f := fun k i => (μ k).w i * G (x k i)
  have hf (k i) : 0 ≤ f k i := mul_nonneg ((μ k).nonneg _) (hn _)
  have hu : ∀ᶠ k in atTop, ∑ i ∈ s k, f k i ≤ m+1 :=
    ((ht.continuous_limit G hc).eventually_lt_const (lt_add_one m)).mono fun k hk =>
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf k i)).trans hk.le
  have hl : ∀ᶠ k in atTop, 0 ≤ ∑ i ∈ s k, f k i :=
    Eventually.of_forall fun k => sum_nonneg fun i _ => hf k i
  exact (le_liminf_iff (isBoundedUnder_of_eventually_le hu).isCoboundedUnder_ge
    (isBoundedUnder_of_eventually_ge hl)).mpr (ht.continuous_lower G hc hn)

end QuadraticTwists.Arithmetic.Joint.LogTilt
