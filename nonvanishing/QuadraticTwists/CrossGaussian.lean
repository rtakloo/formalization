import QuadraticTwists.CrossScale

/-! # The mixed insertion in Lemma 16.1 for polynomials and bounded open rectangles -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Cross
open Finset Real Filter Topology Sieve TraceError PrimeMoment ShortGaussian WalkTrace Gaussian
open Transfer MeasureTheory

variable (U : ℕ → Pair) (P : Finset ℕ) {a : ℝ}
    (E : PrimeEstimates) (H : SquareTrace.External) (F : Active.Fourier)
    (d : MixedInput.AdditiveDavenport)
    (hp : ∀ p ∈ P, Nat.Prime p) (ha : 0 < a) (ha' : a < 1/3)
    (hw : Tendsto (fun k => K (first (U k))) atTop atTop)
    (h₁ : ∀ k, (U k).D₁ = (U 0).D₁) (h₂ : ∀ k, (U k).D₂ = (U 0).D₂)
    (hf : ∀ k, forbidden (first (U k)) P = P) (hg : ∀ k, forbidden (second (U k)) P = P)
    (hω : ∀ k t, 0 < weight (U k).F t) (D : Ramanujan)
    (G : Cube P → ℝ) (hc : Continuous G)

include E d hp ha hw h₁ h₂ hf hg

theorem mixed_unit : mixedUnit (U 0).D₁ (U 0).D₂ P U a := by
  have hs (I : Instance) (h : forbidden I P = P) : I.D.q.primeFactors ⊆ P := by
    rw [forbidden_eq] at h
    exact fun p hm => h ▸ mem_union_right P hm
  have hr := rows (Joint.left U) (U 0) P E d hw hp (hs _ (hf 0)) (hs _ (hg 0))
  obtain ⟨L,hL⟩ := leading_converges U P E hp ha hw h₁ h₂ hf
  have ht (i j : ℕ) : Tendsto (fun k => main (U k) P a (U 0).D₁ (U 0).D₂ i j)
      atTop (𝓝 (wick i * wick j * L)) := by
    have hv := wick_limit hr.toDiffuse hr.self₁ hr.self₂ hr.cross i j
    have he := (main_error U P E d hp ha hw h₁ h₂ hf hg (U 0).D₁ (U 0).D₂ i j).add (hv.mul hL)
    rw [zero_add] at he
    exact he.congr (fun k => sub_add_cancel _ _)
  intro i j
  have he := (ht i j).sub ((ht 0 0).const_mul (wick i * wick j))
  rw [wick,one_mul,one_mul,sub_self] at he
  exact he

theorem all_comparisons : Comparisons U P a :=
  (Offset.comparisons_iff_mixed P E d hp ha U hw h₁ h₂ hf hg).mpr
    (mixed_unit U P E d hp ha hw h₁ h₂ hf hg)

include H F ha' hω D hc

theorem mixed_moments (i j : ℕ) :
    Tendsto (fun k => mean (U k).F (fun t => G (coords P hp D (U k).F t) *
      (X U P (a := a) k t * W U P (a := a) k t * powers U P i j k t))) atTop
      (𝓝 (wick i * wick j * (∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)))) :=
  mixed_continuous U P E H F d hp ha ha' hw h₁ h₂ hf hg hω D G hc
    (all_comparisons U P E d hp ha hw h₁ h₂ hf hg) i j

theorem mixed_polynomial (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ) :
    Tendsto (fun k => mean (U k).F (fun t => G (coords P hp D (U k).F t) *
      (X U P (a := a) k t * W U P (a := a) k t *
        ∑ r ∈ S, c r * powers U P r.1 r.2 k t))) atTop
        (𝓝 ((∑ r ∈ S, c r * (wick r.1 * wick r.2)) *
          (∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)))) := by
  have ht := tendsto_finset_sum S (fun r _ =>
    (mixed_moments U P E H F d hp ha ha' hw h₁ h₂ hf hg hω D G hc r.1 r.2).const_mul (c r))
  rw [sum_mul]
  simp only [mul_assoc] at ht ⊢
  apply ht.congr
  intro k
  simp only [mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem mixed_windows (M : MethodOfMoments) (hG : ∀ v, 0 ≤ G v)
    (I : Gaussian.Box) (ξ : ℝ) (hi : Valid I ξ) :
    Tendsto (fun k => ∑ t ∈ region (ShortGaussian.Z (Joint.left U) P (U 0).D₁)
      (ShortGaussian.Z (Joint.left U) P (U 0).D₂) I ξ k,
      weight (U k).F t * G (coords P hp D (U k).F t) *
        (X U P (a := a) k t * W U P (a := a) k t)) atTop
      (𝓝 ((∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)) * limitMass I ξ)) :=
  mixed_rectangles U P E H F d hp ha ha' hw h₁ h₂ hf hg hω D G hc
    (all_comparisons U P E d hp ha hw h₁ h₂ hf hg) M hG I ξ hi

end QuadraticTwists.Arithmetic.Joint.Cross
