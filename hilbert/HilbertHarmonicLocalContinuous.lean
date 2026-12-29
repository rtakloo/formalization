import HilbertHarmonicBoxTwist
import HilbertHarmonicBoxRiemann

/-! §30, lines 7019–7029 (statement at 5114–5123). The general clause
of the corollary for ordinary counts in the original family. For every
continuous test G of the normalized Hecke eigenvalues at finitely many
places outside S₀ the mean of G over the family tends to ν_P(G), and for
G ≥ 0 the mean with the full-value event inserted is eventually above
every number below ν_P(G)/4. The box statements for all boxes of
intervals are combined by the grid approximation. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset Polynomial QuadraticTwists.Moments
open QuadraticTwists.Arithmetic.Transfer QuadraticTwists.Typical
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

theorem harmonic_local_continuous {F ι : Type} [Field F] [NumberField F]
    {τ : ∀ v : FinitePlace F, fieldAt v → ℂ} {d : FinitePlace F → ℕ}
    (L : ∀ v, TracePlace v (τ v) (d v)) (D : ∀ v, MixedFamily v (L v))
    (component : ∀ v, ℕ → ι → (L v).D.Ω)
    (E : Finset (FinitePlace F)) (twist : ∀ v, (L v).D.Ω → (L v).D.Ω)
    (Q : FinitePlace F → JointLabel → Prop) (r₀ c₀ : FinitePlace F → ℕ) (η : ℕ → ℝ)
    (ε : ℝ) (σ : FinitePlace F → ℝ) (adm : ℕ → ι → Prop)
    (hc₀ : ∀ v, BallConductor (F:=F) v (τ v) (d v))
    (he : ∀ n, 0 ≤ η n) (ht : Tendsto η atTop (𝓝 0))
    (tests : ∀ v n, localTestConclusion (L v).D (D v).label (L v).h
      (twist v) (r₀ v) (c₀ v) (Q v) (η n))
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
    (χ : FinitePlace F → ℝ) (hχ : ∀ v, |χ v| = 1)
    (c H J₁ C A₁ M B₀ G : ℝ) (d₀ : ℕ)
    (hA : 0 ≤ A₁) (hm : 0 ≤ M) (hB : 0 ≤ B₀) (hG : 0 < G) (hc : 0 ≤ c) (hC : 0 ≤ C)
    {κ A δ : ℝ} (hκ : 0 < κ) (hd : 0 < δ) (hd' : δ ≤ 1) (ha : 0 ≤ A)
    (count : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ A * Y ^ (1 - δ))
    (K h : ℕ → ℝ) (hK : Tendsto K atTop atTop) (hh : Tendsto h atTop atTop)
    (k : ℕ → InfinitePlace F → ℕ) (Ω : ℕ → Finset ι)
    (b : ℕ → ι → Finset (FinitePlace F) → ℝ) (D₀ : ℕ → ℝ)
    (pos : ∀ v ∈ E, 0 < (L v).pl.real {x | Q v (twistPair (D v).label (twist v) x)})
    (localPacket : ∀ n i, i ∈ Ω n ↔ adm n i ∧ ∀ v,
      Q v (twistPair (D v).label (twist v) (component v n i)))
    (Z : ℕ → ι → ℂ)
    (rows : ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      adjointAnalyticRow E c C H J₁ A₁ M B₀ G R (K n) d₀ (k n) (Ω n) (b n) (D₀ n))
    (traces : ∀ᶠ R in atTop, ∃ s : ℕ → Finset ι,
      (∀ n i, i ∈ s n ↔ adm n i ∧ ∀ v ∉ adjointCutoff E R, ((D v).label (component v n i)).1 = 0) ∧
      harmonicLocalRows L D component (adjointCutoff E R) κ ε K s Ω
        (fun n i => adjointMass (b n i) (D₀ n) (adjointCutoff E R)) Z)
    (ρ : ℕ → Finset ι) (W : ℕ → ι → ℂ) (tw : ℕ → ι → ι)
    (htw : ∀ n, Function.Involutive (tw n))
    (packet : ∀ n i, i ∈ ρ n ↔ tw n i ∈ Ω n)
    (central : ∀ n, ∀ i ∈ ρ n, Z n (tw n i) = W n i)
    (yρ : ℕ → ι → T → Set.Icc (-2:ℝ) 2)
    (hecke : ∀ n, ∀ i ∈ ρ n, ∀ v : T, yρ n i v =
      Set.projIcc (-2:ℝ) 2 (by norm_num)
        (χ v.1 * ((Real.sqrt (Ideal.absNorm v.1.maximalIdeal.asIdeal) +
          (Real.sqrt (Ideal.absNorm v.1.maximalIdeal.asIdeal))⁻¹) *
            (D v.1).x (component v.1 n (tw n i))))) :
    let bΩ := ∏ v ∈ E, (L v).pl.real {x | Q v (twistPair (D v).label (twist v) x)}
    let ν : Measure (T → Set.Icc (-2:ℝ) 2) :=
      Measure.pi fun v : T => harmonicModel (Ideal.absNorm v.1.maximalIdeal.asIdeal)
    let r := fun n => c / (∏ v, ((k n v:ℝ)-1))
    let Uev := harmonicFullEvent K h ρ W
    (∀ f : C((T → Set.Icc (-2:ℝ) 2),ℝ),
      Tendsto (fun n => r n * ∑ i ∈ ρ n, f (yρ n i)) atTop (𝓝 (bΩ * ∫ x, f x ∂ν)) ∧
      Tendsto (fun n => (∑ i ∈ ρ n, f (yρ n i)) / (ρ n).card) atTop (𝓝 (∫ x, f x ∂ν))) ∧
    (∀ f : C((T → Set.Icc (-2:ℝ) 2),ℝ), (∀ x, 0 ≤ f x) →
      Lower (fun n => r n * ∑ i ∈ Uev n, f (yρ n i)) (bΩ/4 * ∫ x, f x ∂ν) ∧
      Lower (fun n => (∑ i ∈ Uev n, f (yρ n i)) / (ρ n).card) ((∫ x, f x ∂ν)/4)) := by
  intro bΩ ν r Uev
  have box := fun (lo hi : T → ℝ) (hlh : ∀ v, lo v < hi v) (hlo : ∀ v, -2 ≤ lo v)
      (hhi : ∀ v, hi v ≤ 2) (J : T → Set (Set.Icc (-2:ℝ) 2))
      (inner : ∀ v, ∀ x : Set.Icc (-2:ℝ) 2, lo v < x.val → x.val < hi v → x ∈ J v)
      (outer : ∀ v, ∀ x ∈ J v, lo v ≤ x.val ∧ x.val ≤ hi v) =>
    harmonic_local_box_twist L D component E twist Q r₀ c₀ η ε σ
      adm hc₀ he ht tests norm sph hs sign T hdis kl χ hχ c H J₁ C A₁ M B₀ G d₀ hA hm hB hG hc hC
      hκ hd hd' ha count K h hK hh k Ω b D₀ pos localPacket Z rows traces lo hi hlh hlo hhi J
      inner outer ρ W tw htw packet central yρ hecke
  haveI (v : T) : IsProbabilityMeasure (harmonicModel (Ideal.absNorm v.1.maximalIdeal.asIdeal)) :=
    harmonic_model_probability
      (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm v.1.maximalIdeal)
  have νbox (J : T → Set (Set.Icc (-2:ℝ) 2)) : ν.real (Set.pi Set.univ J) =
      ∏ v : T, (harmonicModel (Ideal.absNorm v.1.maximalIdeal.asIdeal)).real (J v) := by
    simp only [ν,Measure.real,Measure.pi_pi,ENNReal.toReal_prod]
  have hbΩ : 0 < bΩ := prod_pos pos
  have hE : ∀ n, Uev n ⊆ ρ n := fun n => filter_subset _ _
  have mean' : ∀ (lo hi : T → ℝ), (∀ v, lo v < hi v) → (∀ v, -2 ≤ lo v) → (∀ v, hi v ≤ 2) →
      ∀ J : T → Set (Set.Icc (-2:ℝ) 2),
      (∀ v, ∀ x : Set.Icc (-2:ℝ) 2, lo v < x.val → x.val < hi v → x ∈ J v) →
      (∀ v, ∀ x ∈ J v, lo v ≤ x.val ∧ x.val ≤ hi v) →
      Tendsto (fun n => ∑ i ∈ (ρ n).filter (fun i => yρ n i ∈ Set.pi Set.univ J), r n) atTop
        (𝓝 (bΩ * ν.real (Set.pi Set.univ J))) := by
    intro lo hi hlh hlo hhi J inner outer
    rw [νbox]
    exact (box lo hi hlh hlo hhi J inner outer).2.1.congr fun n => by
      rw [sum_const,nsmul_eq_mul,mul_comm]
  have event' : ∀ (lo hi : T → ℝ), (∀ v, lo v < hi v) → (∀ v, -2 ≤ lo v) → (∀ v, hi v ≤ 2) →
      ∀ J : T → Set (Set.Icc (-2:ℝ) 2),
      (∀ v, ∀ x : Set.Icc (-2:ℝ) 2, lo v < x.val → x.val < hi v → x ∈ J v) →
      (∀ v, ∀ x ∈ J v, lo v ≤ x.val ∧ x.val ≤ hi v) →
      Lower (fun n => ∑ i ∈ (Uev n).filter (fun i => yρ n i ∈ Set.pi Set.univ J), r n)
        (bΩ/4 * ν.real (Set.pi Set.univ J)) := by
    intro lo hi hlh hlo hhi J inner outer
    rw [νbox]
    intro t ht'
    filter_upwards [(box lo hi hlh hlo hhi J inner outer).2.2.1 t (by linarith)] with n hn
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact hn
  have total : Tendsto (fun n => r n * (ρ n).card) atTop (𝓝 bΩ) := by
    have h1 := mean' (fun _ => -2) (fun _ => 2) (fun _ => by norm_num) (fun _ => le_refl _)
      (fun _ => le_refl _) (fun _ => Set.univ) (fun _ _ _ _ => Set.mem_univ _)
      (fun v x _ => x.property)
    have e : Set.pi Set.univ (fun _ : T => (Set.univ : Set (Set.Icc (-2:ℝ) 2))) = Set.univ :=
      Set.pi_univ _
    rw [e] at h1
    have e2 : ν.real Set.univ = 1 := by simp [ν,Measure.real]
    rw [e2,mul_one] at h1
    refine h1.congr fun n => ?_
    simp only [Set.mem_univ,filter_True,sum_const,nsmul_eq_mul]
    exact mul_comm _ _
  have rpos : ∀ᶠ n in atTop, 0 < r n := by
    filter_upwards [total.eventually_const_lt hbΩ] with n hn
    by_contra hneg
    exact absurd hn (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg)
      (Nat.cast_nonneg _)))
  obtain ⟨hmean,hevent⟩ := harmonic_box_to_continuous ρ Uev hE (fun n _ => r n)
    (rpos.mono fun n hn _ _ => hn.le) yρ ν bΩ (bΩ/4) (by positivity) mean' event'
  constructor
  · intro f
    have h1 : Tendsto (fun n => r n * ∑ i ∈ ρ n, f (yρ n i)) atTop (𝓝 (bΩ * ∫ x, f x ∂ν)) :=
      (hmean f).congr fun n => by rw [mul_sum]
    refine ⟨h1,?_⟩
    have h2 := h1.div total hbΩ.ne'
    rw [mul_div_cancel_left₀ _ hbΩ.ne'] at h2
    refine h2.congr' ?_
    filter_upwards [rpos] with n hn
    exact mul_div_mul_left _ _ hn.ne'
  · intro f hf
    have h1 : Lower (fun n => r n * ∑ i ∈ Uev n, f (yρ n i)) (bΩ/4 * ∫ x, f x ∂ν) := by
      intro t ht'
      filter_upwards [hevent f hf t ht'] with n hn
      rwa [mul_sum]
    refine ⟨h1,?_⟩
    have h2 := lower_ratio (b:=(∫ x, f x ∂ν)/4)
      (by rwa [show bΩ * ((∫ x, f x ∂ν)/4) = bΩ/4 * ∫ x, f x ∂ν by ring]) total hbΩ
    intro t ht'
    filter_upwards [h2 t ht',rpos] with n hn hr
    rwa [mul_div_mul_left _ _ hr.ne'] at hn

end QuadraticTwists.Hilbert.Hecke
