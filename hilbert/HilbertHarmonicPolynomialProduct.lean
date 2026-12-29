import HilbertHarmonicPolynomialMean
import HilbertHarmonicLocalQuarter

/-! §30, lines 6988–6996 and 7008–7016. Polynomial tests at a finite set
of places outside S₀ are inserted into the product of local tests. At
those places the mean and the signed mean of the convolution tests tend
to the model integral of the normalized square, so the limits b_Ω and
2b_Ω of the products B and B₊ are both multiplied by the product of the
model integrals, for either twist sign at each place. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset Polynomial
open QuadraticTwists.Arithmetic.Transfer QuadraticTwists.Typical
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

theorem harmonic_polynomial_product_limits {F : Type} [Field F] [NumberField F]
    {τ : ∀ v : FinitePlace F, fieldAt v → ℂ} {d : FinitePlace F → ℕ}
    (L : ∀ v, TracePlace v (τ v) (d v)) (D : ∀ v, MixedFamily v (L v))
    (E : Finset (FinitePlace F)) (twist : ∀ v, (L v).D.Ω → (L v).D.Ω)
    (Q : FinitePlace F → JointLabel → Prop) (r c₀ : FinitePlace F → ℕ) (η : ℕ → ℝ)
    (ε : ℝ) (σ : FinitePlace F → ℝ)
    (hc₀ : ∀ v, BallConductor (F:=F) v (τ v) (d v))
    (he : ∀ n, 0 ≤ η n) (ht : Tendsto η atTop (𝓝 0))
    (tests : ∀ v n, localTestConclusion (L v).D (D v).label (L v).h
      (twist v) (r v) (c₀ v) (Q v) (η n))
    (norm : ∀ v ∉ E, (L v).D.μ ((D v).family.levels 0) = 1)
    (sph : ∀ v ∉ E, ∀ x, Q v (twistPair (D v).label (twist v) x) ↔ ((D v).label x).1 = 0)
    (hs : ∀ v ∈ E, ∀ x, Q v (twistPair (D v).label (twist v) x) →
      labelSign ((D v).label x).2 = σ v)
    (sign : ε * (∏ v ∈ E, σ v) = 1)
    (T : Finset (FinitePlace F)) (hdis : Disjoint E T)
    (kl : ∀ v ∈ T, ∀ k x, ∀ u ∈ invariantSpace (L v).D ((D v).family.levels 0) x,
      (∫ g, harmonicShell v (L v) k g • (L v).D.ρ x g u ∂(L v).D.μ) =
        (U k ((Real.sqrt (Ideal.absNorm v.maximalIdeal.asIdeal) +
          (Real.sqrt (Ideal.absNorm v.maximalIdeal.asIdeal))⁻¹) * (D v).x x):ℂ) • u)
    (χ : FinitePlace F → ℝ) (hχ : ∀ v, |χ v| = 1) (p : FinitePlace F → ℝ[X])
    (M : FinitePlace F → ℝ) (hM : ∀ v, 0 < M v)
    (bound : ∀ v, ∀ t : ℝ, |t| ≤ 2 → (p v).eval t ^ 2 ≤ M v) :
    let S := fun v => {x | Q v (twistPair (D v).label (twist v) x)}
    let μ := fun v => (L v).pl.real (S v)
    let g := fun v => (∫ t : Set.Icc (-2:ℝ) 2, ((p v).eval t.val)^2
        ∂harmonicModel (Ideal.absNorm v.maximalIdeal.asIdeal)) / M v
    ∃ B : ∀ v, ℕ → SpectralTest (L v).D (L v).h,
    let m := fun n v => ∫ x, (B v n).A x ∂(L v).pl
    let z := fun n v => ∫ x, (B v n).A x * labelSign ((D v).label x).2 ∂(L v).pl
    (∀ v ∉ T, ∀ n x, |(B v n).A x - (if x ∈ S v then 1 else 0)| ≤ η n) ∧
    (∀ v ∈ T, ∀ n x, (0 ≤ (B v n).A x ∧ (B v n).A x ≤ 1) ∧
      |(B v n).A x - (if ((D v).label x).1 = 0 then
        ((p v).eval (χ v * ((Real.sqrt (Ideal.absNorm v.maximalIdeal.asIdeal) +
          (Real.sqrt (Ideal.absNorm v.maximalIdeal.asIdeal))⁻¹) * (D v).x x)))^2 / M v else 0)| ≤
        satakeRadius (Ideal.absNorm v.maximalIdeal.asIdeal) ^ (2*(n+1))) ∧
    ∀ R : Finset (FinitePlace F), E ⊆ R → T ⊆ R →
      Tendsto (fun n => ∏ v ∈ R, m n v) atTop (𝓝 ((∏ v ∈ E, μ v) * ∏ v ∈ T, g v)) ∧
      Tendsto (fun n => (∏ v ∈ R, m n v) + ε * (∏ v ∈ R, z n v))
        atTop (𝓝 (2 * ((∏ v ∈ E, μ v) * ∏ v ∈ T, g v))) := by
  intro S μ g
  choose Bl hBl using fun v => harmonic_local_limits v (L v) (D v) (hc₀ v)
    (twist v) (r v) (c₀ v) (Q v) η he ht (tests v)
  have hnE : ∀ v ∈ T, v ∉ E := fun v hv hE => Finset.disjoint_left.mp hdis hE hv
  choose Bp hBp using fun (v : FinitePlace F) (hv : v ∈ T) =>
    harmonic_polynomial_mean v (L v) (D v) (hc₀ v) (norm v (hnE v hv)) (kl v hv)
      (χ v) (hχ v) (p v) (M v) (hM v) (bound v)
  let B : ∀ v, ℕ → SpectralTest (L v).D (L v).h :=
    fun v => if hv : v ∈ T then Bp v hv else Bl v
  obtain ⟨_,hp,sg⟩ := harmonic_spherical_enlarge E L D norm S sph
  obtain ⟨sgn,eq⟩ := sg σ hs
  let σ' := fun v => if v ∈ E then σ v else 1
  let lim := fun v => if v ∈ T then g v else μ v
  refine ⟨B,?_,?_,?_⟩
  · intro v hv n x
    simp only [B,dif_neg hv]
    exact ((hBl v).2.2.2.1 n x).2.2
  · intro v hv n x
    simp only [B,dif_pos hv]
    exact (hBp v hv).1 n x
  intro R hE hT
  have hm : ∀ v ∈ R, Tendsto (fun n => ∫ x, (B v n).A x ∂(L v).pl) atTop (𝓝 (lim v)) := by
    intro v _
    by_cases hv : v ∈ T
    · simp only [B,lim,dif_pos hv,if_pos hv]
      exact (hBp v hv).2.2.1
    · simp only [B,lim,dif_neg hv,if_neg hv]
      exact (hBl v).2.2.2.2.1
  have hz : ∀ v ∈ R, Tendsto (fun n => ∫ x, (B v n).A x * labelSign ((D v).label x).2
      ∂(L v).pl) atTop (𝓝 (σ' v * lim v)) := by
    intro v _
    by_cases hv : v ∈ T
    · simp only [B,lim,σ',dif_pos hv,if_pos hv,if_neg (hnE v hv),one_mul]
      exact (hBp v hv).2.2.2
    · simp only [B,lim,dif_neg hv,if_neg hv]
      exact (hBl v).2.2.2.2.2 (σ' v) (sgn v)
  have sub : E ⊆ R \ T := fun v hv => mem_sdiff.mpr ⟨hE hv,fun h => hnE v h hv⟩
  have hprod : (∏ v ∈ R, lim v) = (∏ v ∈ E, μ v) * ∏ v ∈ T, g v := by
    rw [← Finset.prod_sdiff hT]
    have e1 : (∏ v ∈ R \ T, lim v) = ∏ v ∈ R \ T, μ v :=
      prod_congr rfl fun v hv => by simp only [lim,if_neg (mem_sdiff.mp hv).2]
    have e2 : (∏ v ∈ T, lim v) = ∏ v ∈ T, g v :=
      prod_congr rfl fun v hv => by simp only [lim,if_pos hv]
    rw [e1,e2]
    exact congrArg (· * ∏ v ∈ T, g v) (hp (R \ T) sub)
  have hsign : ε * (∏ v ∈ R, σ' v) = 1 := by rw [(eq R hE).1]; exact sign
  have h1 := tendsto_finset_prod R hm
  have h2 := tendsto_finset_prod R hz
  have h := h1.add (h2.const_mul ε)
  rw [prod_mul_distrib,← mul_assoc,hsign,one_mul,hprod] at h
  rw [hprod] at h1
  exact ⟨h1,by simpa only [two_mul] using h⟩

end QuadraticTwists.Hilbert.Hecke
