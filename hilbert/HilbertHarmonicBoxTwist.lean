import HilbertHarmonicBoxCount

/-! §30, lines 7019–7029 (statement at 5114–5123), with §29, lines
6978–6986. The conditional assertion for the original family. Twisting
is an involution matching the original family with the twisted packet.
It carries the normalized Hecke eigenvalue of ρ at a place of P to
χ_v(ϖ) times that of the twist and the central value to the central
value. Hence the box subfamilies and their full-value events have the
same cardinalities, and the conditional quarter bound holds for boxes
of Hecke eigenvalues of ρ. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset Polynomial QuadraticTwists.Moments
open QuadraticTwists.Arithmetic.Transfer QuadraticTwists.Typical
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

theorem harmonic_twist_box_cards {ι X : Type} (Ω ρ : Finset ι) (tw : ι → ι)
    (ht : Function.Involutive tw) (hm : ∀ i, i ∈ ρ ↔ tw i ∈ Ω)
    (Z W : ι → ℂ) (hv : ∀ i ∈ ρ, Z (tw i) = W i) (t : ℝ)
    (y yρ : ι → X) (hy : ∀ i ∈ ρ, yρ i = y (tw i)) (S : Set X) :
    (ρ.filter fun i => yρ i ∈ S).card = (Ω.filter fun i => y i ∈ S).card ∧
    ((ρ.filter fun i => t < ‖W i‖).filter fun i => yρ i ∈ S).card =
      ((Ω.filter fun i => t < ‖Z i‖).filter fun i => y i ∈ S).card := by
  refine ⟨card_bijective tw ht.bijective ?_,card_bijective tw ht.bijective ?_⟩
  · intro i
    rw [mem_filter,mem_filter,← hm]
    exact and_congr_right fun hi => by rw [hy i hi]
  · intro i
    rw [mem_filter,mem_filter,mem_filter,mem_filter,← hm]
    constructor
    · rintro ⟨⟨hi,hw⟩,hs⟩
      exact ⟨⟨hi,by rwa [hv i hi]⟩,by rwa [← hy i hi]⟩
    · rintro ⟨⟨hi,hw⟩,hs⟩
      exact ⟨⟨hi,by rwa [← hv i hi]⟩,by rwa [hy i hi]⟩

theorem harmonic_local_box_twist {F ι : Type} [Field F] [NumberField F]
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
    (lo hi : T → ℝ) (hlh : ∀ v, lo v < hi v) (hlo : ∀ v, -2 ≤ lo v) (hhi : ∀ v, hi v ≤ 2)
    (J : T → Set (Set.Icc (-2:ℝ) 2))
    (inner : ∀ v, ∀ x : Set.Icc (-2:ℝ) 2, lo v < x.val → x.val < hi v → x ∈ J v)
    (outer : ∀ v, ∀ x ∈ J v, lo v ≤ x.val ∧ x.val ≤ hi v)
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
    let b' := (∏ v ∈ E, (L v).pl.real {x | Q v (twistPair (D v).label (twist v) x)}) *
      ∏ v : T, (harmonicModel (Ideal.absNorm v.1.maximalIdeal.asIdeal)).real (J v)
    let r := fun n => c / (∏ v, ((k n v:ℝ)-1))
    let ρb := fun n => (ρ n).filter (fun i => yρ n i ∈ Set.pi Set.univ J)
    let Ub := fun n => (harmonicFullEvent K h ρ W n).filter (fun i => yρ n i ∈ Set.pi Set.univ J)
    0 < b' ∧
    Tendsto (fun n => r n * (ρb n).card) atTop (𝓝 b') ∧
    Lower (fun n => r n * (Ub n).card) (b'/4) ∧
    1/4 ≤ liminf (fun n => ((Ub n).card : ℝ) / (ρb n).card) atTop := by
  intro b' r ρb Ub
  obtain ⟨hb,total,event,quarter⟩ := harmonic_local_box_count L D component E twist Q r₀ c₀ η ε σ
    adm hc₀ he ht tests norm sph hs sign T hdis kl χ hχ c H J₁ C A₁ M B₀ G d₀ hA hm hB hG hc hC
    hκ hd hd' ha count K h hK hh k Ω b D₀ pos localPacket Z rows traces lo hi hlh hlo hhi J
    inner outer
  have cards (n : ℕ) := harmonic_twist_box_cards (Ω n) (ρ n) (tw n) (htw n) (packet n)
    (Z n) (W n) (central n) (centralThreshold (K n) (h n))
    (fun i (v : T) => Set.projIcc (-2:ℝ) 2 (by norm_num)
      (χ v.1 * ((Real.sqrt (Ideal.absNorm v.1.maximalIdeal.asIdeal) +
        (Real.sqrt (Ideal.absNorm v.1.maximalIdeal.asIdeal))⁻¹) *
          (D v.1).x (component v.1 n i))))
    (yρ n) (fun i hi => funext fun v => hecke n i hi v) (Set.pi Set.univ J)
  have e1 (n : ℕ) : (ρb n).card = ((Ω n).filter (fun i => (fun (v : T) =>
      Set.projIcc (-2:ℝ) 2 (by norm_num)
      (χ v.1 * ((Real.sqrt (Ideal.absNorm v.1.maximalIdeal.asIdeal) +
        (Real.sqrt (Ideal.absNorm v.1.maximalIdeal.asIdeal))⁻¹) *
          (D v.1).x (component v.1 n i)))) ∈ Set.pi Set.univ J)).card := (cards n).1
  have e2 (n : ℕ) : (Ub n).card = ((harmonicFullEvent K h Ω Z n).filter (fun i => (fun (v : T) =>
      Set.projIcc (-2:ℝ) 2 (by norm_num)
      (χ v.1 * ((Real.sqrt (Ideal.absNorm v.1.maximalIdeal.asIdeal) +
        (Real.sqrt (Ideal.absNorm v.1.maximalIdeal.asIdeal))⁻¹) *
          (D v.1).x (component v.1 n i)))) ∈ Set.pi Set.univ J)).card := (cards n).2
  simp_rw [e1,e2]
  exact ⟨hb,total,event,quarter⟩

end QuadraticTwists.Hilbert.Hecke
