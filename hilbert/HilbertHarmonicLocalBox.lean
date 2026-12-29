import HilbertHarmonicPolynomialTrace
import HilbertHarmonicBoxRescale

/-! §30, lines 6988–7029 (statement at 5114–5123). Corollary on local
Hecke eigenvalues in harmonic weights at a fixed cutoff. The normalized
twisted Hecke coordinates at finitely many places outside S₀ lie in
[−2,2] on the packet. The polynomial cases of (harm) for the actual
family give the limiting mean ν_P(G) and the quarter bound for every
nonnegative continuous test, the limiting mass of every box of
intervals, and the conditional quarter bound on the box. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset Polynomial QuadraticTwists.Moments
open QuadraticTwists.Arithmetic.Transfer QuadraticTwists.Typical
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

theorem harmonic_local_box {F ι : Type} [Field F] [NumberField F]
    {τ : ∀ v : FinitePlace F, fieldAt v → ℂ} {d : FinitePlace F → ℕ}
    (L : ∀ v, TracePlace v (τ v) (d v)) (D : ∀ v, MixedFamily v (L v))
    (component : ∀ v, ℕ → ι → (L v).D.Ω)
    (E : Finset (FinitePlace F)) (twist : ∀ v, (L v).D.Ω → (L v).D.Ω)
    (Q : FinitePlace F → JointLabel → Prop) (r c₀ : FinitePlace F → ℕ) (η : ℕ → ℝ)
    (ε : ℝ) (σ : FinitePlace F → ℝ) (adm : ℕ → ι → Prop)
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
    (χ : FinitePlace F → ℝ) (hχ : ∀ v, |χ v| = 1)
    {κ A₀ δ₀ N : ℝ} (hκ : 0 < κ) (hd : 0 < δ₀) (hd' : δ₀ ≤ 1) (ha : 0 ≤ A₀)
    (count : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ A₀ * Y ^ (1 - δ₀))
    (hp : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - Real.log Y| ≤ N)
    (K h : ℕ → ℝ) (hK : Tendsto K atTop atTop) (hh : Tendsto h atTop atTop)
    {R : Finset (FinitePlace F)} (hE : E ⊆ R) (hT : T ⊆ R)
    {s Ω : ℕ → Finset ι} {mass : ℕ → ι → ℝ} {Z : ℕ → ι → ℂ}
    (ambient : ∀ k i, i ∈ s k ↔ adm k i ∧ ∀ v ∉ R, ((D v).label (component v k i)).1 = 0)
    (packet : ∀ k i, i ∈ Ω k ↔ adm k i ∧ ∀ v,
      Q v (twistPair (D v).label (twist v) (component v k i)))
    (rows : harmonicLocalRows L D component R κ ε K s Ω mass Z) :
    let b := ∏ v ∈ E, (L v).pl.real {x | Q v (twistPair (D v).label (twist v) x)}
    let y : ℕ → ι → T → Set.Icc (-2:ℝ) 2 := fun k i v =>
      Set.projIcc (-2:ℝ) 2 (by norm_num)
        (χ v.1 * ((Real.sqrt (Ideal.absNorm v.1.maximalIdeal.asIdeal) +
          (Real.sqrt (Ideal.absNorm v.1.maximalIdeal.asIdeal))⁻¹) *
            (D v.1).x (component v.1 k i)))
    let ν : Measure (T → Set.Icc (-2:ℝ) 2) :=
      Measure.pi fun v : T => harmonicModel (Ideal.absNorm v.1.maximalIdeal.asIdeal)
    let Ev := harmonicFullEvent K h Ω Z
    (∀ k, ∀ i ∈ Ω k, ∀ v : T, ((y k i v : Set.Icc (-2:ℝ) 2) : ℝ) =
      χ v.1 * ((Real.sqrt (Ideal.absNorm v.1.maximalIdeal.asIdeal) +
        (Real.sqrt (Ideal.absNorm v.1.maximalIdeal.asIdeal))⁻¹) *
          (D v.1).x (component v.1 k i))) ∧
    (∀ f : C((T → Set.Icc (-2:ℝ) 2),ℝ),
      Tendsto (fun k => ∑ i ∈ Ω k, mass k i * f (y k i)) atTop (𝓝 (b * ∫ x, f x ∂ν))) ∧
    (∀ f : C((T → Set.Icc (-2:ℝ) 2),ℝ), (∀ x, 0 ≤ f x) →
      Lower (fun k => ∑ i ∈ Ev k, mass k i * f (y k i)) (b/4 * ∫ x, f x ∂ν)) ∧
    ∀ (lo hi : T → ℝ), (∀ v, lo v < hi v) → (∀ v, -2 ≤ lo v) → (∀ v, hi v ≤ 2) →
    ∀ J : T → Set (Set.Icc (-2:ℝ) 2),
    (∀ v, ∀ x : Set.Icc (-2:ℝ) 2, lo v < x.val → x.val < hi v → x ∈ J v) →
    (∀ v, ∀ x ∈ J v, lo v ≤ x.val ∧ x.val ≤ hi v) →
      Tendsto (fun k => ∑ i ∈ (Ω k).filter (fun i => y k i ∈ Set.pi Set.univ J), mass k i) atTop
        (𝓝 (b * ∏ v : T, (harmonicModel (Ideal.absNorm v.1.maximalIdeal.asIdeal)).real (J v))) ∧
      (0 < b → Lower (fun k =>
        (∑ i ∈ (Ev k).filter (fun i => y k i ∈ Set.pi Set.univ J), mass k i) /
          ∑ i ∈ (Ω k).filter (fun i => y k i ∈ Set.pi Set.univ J), mass k i) (1/4)) := by
  intro b y ν Ev
  have hnE : ∀ v ∈ T, v ∉ E := fun v hv hE' => Finset.disjoint_left.mp hdis hE' hv
  have hΩs : ∀ k, Ω k ⊆ s k := by
    intro k i hi
    obtain ⟨had,hq⟩ := (packet k i).mp hi
    exact (ambient k i).mpr ⟨had,fun v hv => (sph v (fun h' => hv (hE h')) _).mp (hq v)⟩
  have hmass : ∀ k, ∀ i ∈ Ω k, 0 ≤ mass k i := fun k i hi => rows.1 k i (hΩs k hi)
  have yval : ∀ k, ∀ i ∈ Ω k, ∀ v : T, ((y k i v : Set.Icc (-2:ℝ) 2) : ℝ) =
      χ v.1 * ((Real.sqrt (Ideal.absNorm v.1.maximalIdeal.asIdeal) +
        (Real.sqrt (Ideal.absNorm v.1.maximalIdeal.asIdeal))⁻¹) *
          (D v.1).x (component v.1 k i)) := by
    intro k i hi v
    obtain ⟨_,hq⟩ := (packet k i).mp hi
    have h0 := (sph v.1 (hnE v.1 v.2) _).mp (hq v.1)
    have hy : |χ v.1 * ((Real.sqrt (Ideal.absNorm v.1.maximalIdeal.asIdeal) +
        (Real.sqrt (Ideal.absNorm v.1.maximalIdeal.asIdeal))⁻¹) *
          (D v.1).x (component v.1 k i))| ≤ 2 := by
      rw [abs_mul,hχ v.1,one_mul]
      exact (harmonic_satake_coordinate v.1 (L v.1) (D v.1) _ h0).1
    simp only [y]
    rw [Set.projIcc_of_mem _ (abs_le.mp hy)]
  have hb : 0 ≤ b := prod_nonneg fun v _ => measureReal_nonneg
  have hq' : ∀ v : T, 2 ≤ Ideal.absNorm v.1.maximalIdeal.asIdeal := fun v =>
    NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm v.1.maximalIdeal
  refine ⟨yval,?_⟩
  refine harmonic_box_rescale Ω Ev (fun k => filter_subset _ _) mass hmass y
    (fun v : T => Ideal.absNorm v.1.maximalIdeal.asIdeal) hq' b hb ?_
  intro p M hM hbound
  let p' : FinitePlace F → ℝ[X] := fun v => if hv : v ∈ T then p ⟨v,hv⟩ else 0
  let M' : FinitePlace F → ℝ := fun v => if hv : v ∈ T then M ⟨v,hv⟩ else 1
  have hp' : ∀ v : T, p' v.1 = p v := fun v => by simp only [p',dif_pos v.2,Subtype.coe_eta]
  have hM' : ∀ v : T, M' v.1 = M v := fun v => by simp only [M',dif_pos v.2,Subtype.coe_eta]
  have hMpos : ∀ v, 0 < M' v := by
    intro v
    by_cases hv : v ∈ T
    · simp only [M',dif_pos hv]; exact hM _
    · simp only [M',dif_neg hv]; exact zero_lt_one
  have hbd : ∀ v, ∀ t : ℝ, |t| ≤ 2 → (p' v).eval t ^ 2 ≤ M' v := by
    intro v t ht
    by_cases hv : v ∈ T
    · simp only [p',M',dif_pos hv]; exact hbound _ t ht
    · simp only [p',M',dif_neg hv]; simp
  obtain ⟨h1,h2⟩ := harmonic_polynomial_trace_quarter L D component E twist Q r c₀ η ε σ adm
    hc₀ he ht tests norm sph hs sign T hdis kl χ hχ p' M' hMpos hbd hκ hd hd' ha count hp
    K h hK hh hE hT ambient packet rows
  have key (k : ℕ) (i : ι) (hi : i ∈ Ω k) :
      (∏ v ∈ T, ((p' v).eval (χ v * ((Real.sqrt (Ideal.absNorm v.maximalIdeal.asIdeal) +
        (Real.sqrt (Ideal.absNorm v.maximalIdeal.asIdeal))⁻¹) *
          (D v).x (component v k i))))^2 / M' v) =
        ∏ v : T, ((p v).eval (y k i v : ℝ))^2 / M v := by
    rw [← Finset.prod_coe_sort T]
    refine prod_congr rfl fun v _ => ?_
    rw [hp' v,hM' v,yval k i hi v]
  have lim_eq : (∏ v ∈ E, (L v).pl.real {x | Q v (twistPair (D v).label (twist v) x)}) *
      (∏ v ∈ T, (∫ t : Set.Icc (-2:ℝ) 2, ((p' v).eval t.val)^2
        ∂harmonicModel (Ideal.absNorm v.maximalIdeal.asIdeal)) / M' v) =
      b * ∏ v : T, (∫ t : Set.Icc (-2:ℝ) 2, ((p v).eval (t : ℝ))^2
        ∂harmonicModel (Ideal.absNorm v.1.maximalIdeal.asIdeal)) / M v := by
    rw [← Finset.prod_coe_sort T]
    refine congrArg (b * ·) (prod_congr rfl fun v _ => ?_)
    rw [hp' v,hM' v]
  constructor
  · rw [← lim_eq]
    exact h1.congr fun k => sum_congr rfl fun i hi => congrArg (mass k i * ·) (key k i hi)
  · rw [← lim_eq]
    intro t ht'
    filter_upwards [h2 t ht'] with k hk
    exact hk.trans_eq (sum_congr rfl fun i hi =>
      congrArg (mass k i * ·) (key k i (mem_of_mem_filter i hi)))

end QuadraticTwists.Hilbert.Hecke
