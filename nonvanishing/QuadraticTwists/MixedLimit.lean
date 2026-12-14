import QuadraticTwists.MixedReplace
import QuadraticTwists.MixedFourier
import QuadraticTwists.MixedIdentity
import QuadraticTwists.MixedNorm
import QuadraticTwists.MixedCenter

/-! # The mixed harmonic moment for a fixed pair in Proposition 12.1

The fixed local set contains all primes of either conductor.
The test is allowed to be any continuous real function on the cube.
All limits are taken along arbitrary compatible weights. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open TraceError Real Finset Filter Topology Transfer MeasureTheory

theorem fixed_characters {R T : Pair} (h₁ : R.D₁ = T.D₁) (h₂ : R.D₂ = T.D₂) :
    Lproduct R = Lproduct T ∧ MixedDiagonal.ψ R = MixedDiagonal.ψ T := by
  have hp : partialL R = partialL T := by
    funext n
    simp only [partialL,h₁,h₂]
  exact ⟨by rw [Lproduct,Lproduct,hp],by funext n; simp only [MixedDiagonal.ψ,h₁,h₂]⟩

/-- The coefficient of the mixed main term, with the normalization of
both mollifiers and all local factors at the excluded primes. -/
theorem mixed_leading (R : ℕ → Pair) (E : PrimeEstimates) (d : MixedInput.AdditiveDavenport)
    (hw : Tendsto (fun k => K (Joint.left R k)) atTop atTop)
    (h₁ : ∀ k, (R k).D₁ = (R 0).D₁) (h₂ : ∀ k, (R k).D₂ = (R 0).D₂)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hf : ∀ k, forbidden (Joint.first (R k)) P = P)
    {a : ℝ} (ha : 0 < a) (r : ℕ) :
    Tendsto (fun k =>
      let A := box (Joint.first (R k)) P a
      4*Lproduct (R k)*(if r = 1 then ∏ p ∈ P, (1-alpha (R k).D₁ p*alpha (R k).D₂ p) else 0)*
        MixedSeries.squareSum (MixedDiagonal.ψ (R k)) (primes A.X \ P) A.X /
        (4*A.normalizer^2)) atTop (𝓝 (if r = 1 then 1 else 0)) := by
  let A := fun k => box (Joint.first (R k)) P a
  let X := fun k => (A k).X
  let Z := fun k => MixedSeries.squareSum (MixedDiagonal.ψ (R 0)) (primes (X k) \ P) (X k)
  have hx : Tendsto X atTop atTop := (tendsto_rpow_atTop ha).comp hw
  have hn := common_normalizer R P hp hf E ha hw h₁
  obtain ⟨C,hc⟩ := MixedSeries.square_main (R 0) (MixedInput.periodic_davenport d) P hp
  have ht := MixedSeries.normalized (X := X) (Z := Z) (A := C)
    (N := fun k => (A k).normalizer) (L := Lproduct (R 0)) (W := MixedSeries.W (R 0) P)
    (if r = 1 then 1 else 0) hx (MixedSeries.localMass_pos P hp) hn
    (Eventually.of_forall fun k => hc (X k) (valid _ _ ha))
  refine ht.congr fun k => ?_
  obtain ⟨hl,hψ⟩ := fixed_characters (h₁ k) (h₂ k)
  simp only [Z,A,X,MixedSeries.W,mixed_alpha_psi,hl,hψ]
  split <;> ring

/-- The full off-diagonal assertion for each Hecke basis element. -/
theorem mixed_means (R : ℕ → Pair) (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (d : MixedInput.AdditiveDavenport)
    (hw : Tendsto (fun k => K (Joint.left R k)) atTop atTop)
    (h₁ : ∀ k, (R k).D₁ = (R 0).D₁) (h₂ : ∀ k, (R k).D₂ = (R 0).D₂)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hf : ∀ k, forbidden (Joint.first (R k)) P = P)
    (hg : ∀ k, forbidden (Joint.second (R k)) P = P)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1/3) : MixedMeans R P a := by
  intro r hr
  obtain ⟨S,γ,L,hL,_,hid⟩ :=
    mixed_fixed_identity (R 0).D₁ (R 0).D₂ P hp hr H.hecke
  have hu := mixed_insertion_normalized R P ⟨H.first,H.hecke,H.poisson⟩ F
    ha ha' hw h₁ h₂ hL S γ
  have ht := (mixed_leading R E d hw h₁ h₂ P hp hf ha r).add hu
  rw [add_zero] at ht
  refine ht.congr fun k => ?_
  dsimp only
  rw [hid (R k) (h₁ k) (h₂ k) (hf k) (hg k) a ha, mixed_normalizer _ _ _ (hf k) (hg k),
    add_div, sq (box (Joint.first (R k)) P a).normalizer ]
  simp only [mul_assoc]

/-- Proposition 12.1 for each fixed continuous test. The five limits
include both first moments, both second moments and the cross moment. -/
theorem proposition_12_1 (R : ℕ → Pair) (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (d : MixedInput.AdditiveDavenport)
    (hw : Tendsto (fun k => K (Joint.left R k)) atTop atTop)
    (h₁ : ∀ k, (R k).D₁ = (R 0).D₁) (h₂ : ∀ k, (R k).D₂ = (R 0).D₂)
    (D : Ramanujan) (hω : ∀ k i, 0 < weight (R k).F i)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hf : ∀ k, forbidden (Joint.first (R k)) P = P)
    (hg : ∀ k, forbidden (Joint.second (R k)) P = P)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1/3) (G : Cube P → ℝ) (hc : Continuous G) :
    let M := ∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)
    let f := fun k i => G (coords P hp D (R k).F i)
    let v := fun k => (box (Joint.left R k) P a).value
    let w := fun k => (box (Joint.right R k) P a).value
    Tendsto (fun k => mean (R k).F fun i => f k i * v k i) atTop (𝓝 M) ∧
    Tendsto (fun k => mean (R k).F fun i => f k i * (v k i)^2) atTop (𝓝 (M*(1+1/a))) ∧
    Tendsto (fun k => mean (R k).F fun i => f k i * w k i) atTop (𝓝 M) ∧
    Tendsto (fun k => mean (R k).F fun i => f k i * (w k i)^2) atTop (𝓝 (M*(1+1/a))) ∧
    Tendsto (fun k => mean (R k).F fun i => f k i * (v k i * w k i)) atTop (𝓝 M) := by
  have hl := fixed_subpower (Joint.left R) hw h₁
  have hr := fixed_subpower (Joint.right R) hw h₂
  have hu := continuous_moments (Joint.left R) P hp D hω E H F ha ha' hw
    (Eventually.of_forall fun k => (R k).admissible₁) hl G hc
  have hv := continuous_moments (Joint.right R) P hp D hω E H F ha ha' hw
    (Eventually.of_forall fun k => (R k).admissible₂) hr G hc
  exact ⟨hu.1,hu.2,hv.1,hv.2,continuous_mixed R P hp D hω E H F ha ha' hw hl hr
    (mixed_means R E H F d hw h₁ h₂ P hp hf hg ha ha') G hc⟩

end QuadraticTwists.Arithmetic.Sieve
