import QuadraticTwists.VaryProjectionHigh
import QuadraticTwists.CombinedDetector

/-! Uniform cubic bound and numerical margin with moving discriminants. -/

noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VaryProjection
open Sieve Sieve.SmallProduct TraceError Projection Real Filter Topology Finset
open Transfer
variable [dl : DetectorLength]

theorem combined_cubic (R : ℕ → Pair) (E : PrimeEstimates)
    (H : Petersson.Inputs) (hh : SecondStart.Hecke) (D : Ramanujan)
    (hw : Tendsto (fun k => K (left R k)) atTop atTop)
    (hω : ∀ k i, 0 < weight (R k).F i)
    (h₁ : Tendsto (fun k => log ((R k).D₁.q:ℝ) / log (K (left R k))) atTop (𝓝 0))
    (h₂ : Tendsto (fun k => log ((R k).D₂.q:ℝ) / log (K (left R k))) atTop (𝓝 0))
    (P : Finset ℕ) :
    HighOn (left R) P (fun k i => |2 + LeftU R k i + RightU R k i|^3) 800 := by
  intro f hf hn η he
  have hη : 0 < η/100 := by positivity
  filter_upwards [prime_fourth (J := left R) E H hh hw hω h₁ P f hf hn _ hη,
    prime_fourth (J := right R) E H hh hw hω h₂ P f hf hn _ hη,
    combined (J := left R) E H hh D hw hω h₁ P f hf hn _ hη,
    combined (J := right R) E H hh D hw hω h₂ P f hf hn _ hη] with k hp hq hu hv
  let F := (R k).F
  let p := primesPart (first (R k))
  let q := primesPart (second (R k))
  let u := semi (first (R k))
  let v := semi (second (R k))
  have hm : 0 ≤ mean F (f F) := sum_nonneg fun i _ => mul_nonneg (hω k i).le (hn _ _)
  refine le_trans (b := 25 * (10 * mean F (f F) +
    mean F (fun i => f F i * |p i|^4) + mean F (fun i => f F i * |q i|^4) +
    mean F (fun i => f F i * |u i|^3) + mean F (fun i => f F i * |v i|^3))) ?_ ?_
  · simp only [mean,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have e : 2 + LeftU R k i + RightU R k i = 2+p i+q i+u i+v i := by
      change 2+(p i+u i)+(q i+v i) = _
      ring
    rw [e]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (cube_five _ _ _ _) (hn F i)) (hω k i).le).trans_eq (by dsimp [F,left,first]; ring)
  · dsimp only [p,q,u,v,F,left,right,first,second] at *
    linarith only [hm,hp,hq,hu,hv]

open MeasureTheory

/-- No high-moment hypothesis. The local test may be continuous. -/
theorem cubic_normalized (R : ℕ → Pair) (E : PrimeEstimates)
    (H : Petersson.Inputs) (hh : SecondStart.Hecke) (D : Ramanujan)
    (hw : Tendsto (fun k => K (left R k)) atTop atTop)
    (hω : ∀ k i, 0 < weight (R k).F i)
    (h₁ : Tendsto (fun k => log ((R k).D₁.q:ℝ) / log (K (left R k))) atTop (𝓝 0))
    (h₂ : Tendsto (fun k => log ((R k).D₂.q:ℝ) / log (K (left R k))) atTop (𝓝 0))
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (G : Cube P → ℝ)
    (hc : Continuous G) (hn : ∀ x, 0 ≤ G x)
    (hm : (∫ x, G x ∂(Measure.pi fun _ : ↥P => satoTate)) = 1) :
    ∀ᶠ k in atTop, mean (R k).F (fun i => G (coords P hp D (R k).F i) *
      |2 + LeftU R k i + RightU R k i|^3) ≤ 10^3 := by
  letI := satoTate_probability
  have ht := harmonic_vertical (left R) P hp D hh H hw hω satoTate satoTate_ortho
  have hG := ht G hc
  have h1 := ht (fun _ => 1) continuous_const
  simp only [mul_one,hm] at hG
  simp at h1
  obtain ⟨S,c,hS,hc'⟩ := approximate_cube P hp D hh G hc 0.01 (by norm_num)
  let g := fun (F : Population) (i : Fin F.d) => ∑ s ∈ S, c s * eigen F i s
  let f := fun (F : Population) (i : Fin F.d) => g F i + 0.01
  have hg : HeckeSpan P g := ⟨S,c,hS,fun _ _ => rfl⟩
  have hf : HeckeSpan P f := hg.add (HeckeSpan.constant _)
  have hb (F : Population) (i : Fin F.d) :
      G (coords P hp D F i) ≤ f F i ∧ f F i ≤ G (coords P hp D F i) + 0.02 := by
    obtain ⟨a,b⟩ := abs_le.mp (hc' F i)
    dsimp only [f,g]
    constructor <;> linarith only [a,b]
  have hf₀ : ∀ F i, 0 ≤ f F i := fun F i => (hn _).trans (hb F i).1
  have h := combined_cubic R E H hh D hw hω h₁ h₂ P
  filter_upwards [h f hf hf₀ 1 (by norm_num),hG.eventually_lt_const
    (by norm_num : (1:ℝ) < 1.1),h1.eventually_lt_const (by norm_num : (1:ℝ) < 2)] with k hk he ha
  let F := (R k).F
  have hu : mean F (f F) ≤ (∑ i, weight F i * G (coords P hp D F i)) +
      0.02 * ∑ i, weight F i := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    exact (mul_le_mul_of_nonneg_left (hb F i).2 (hω k i).le).trans_eq (by dsimp [F]; ring)
  refine le_trans ?_ (hk.trans ?_)
  · refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hb F i).1 (by positivity)) (hω k i).le
  · dsimp only [F,left,first] at hu he ha ⊢
    linarith only [hu,he,ha]


end QuadraticTwists.Arithmetic.Joint.VaryProjection
