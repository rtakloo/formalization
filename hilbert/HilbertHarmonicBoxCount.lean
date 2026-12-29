import HilbertHarmonicLocalBox
import HilbertIdealMertensTrace

/-! §30, lines 7019–7029 (statement at 5114–5123). Divide by the
unweighted count. The analytic rows of the adjoint weights restrict to
subfamilies. The subfamily of the packet with Hecke coordinates in a
box of intervals has harmonic mass tending to b_Ω ν_P(box) > 0 at every
large cutoff, and the full-value event carries at least a quarter of it
in the limit. The passage from harmonic weights to counts then gives
the conditional quarter bound for ordinary counts. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset Polynomial QuadraticTwists.Moments
open QuadraticTwists.Arithmetic.Transfer QuadraticTwists.Typical
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

/-- The analytic row of a family restricts to every subfamily. -/
theorem harmonic_row_subfamily {F ι : Type} [Field F] [NumberField F]
    (E : Finset (FinitePlace F)) (c C H J A₀ M B₀ B R K : ℝ) (d₀ : ℕ)
    (k : InfinitePlace F → ℕ) (Ω Ω' : Finset ι) (sub : Ω' ⊆ Ω)
    (b : ι → Finset (FinitePlace F) → ℝ) (Z : ℝ)
    (h : adjointAnalyticRow E c C H J A₀ M B₀ B R K d₀ k Ω b Z) :
    adjointAnalyticRow E c C H J A₀ M B₀ B R K d₀ k Ω' b Z := by
  obtain ⟨hmin,hprod,hZ,a,W,ha,hd,hw,sieve,analytic,loc⟩ := h
  obtain ⟨Λ,Χ,D,U,X,lift,tw,N,L,hD,hX,hu,htw,hzero,tz,hl⟩ := analytic
  obtain ⟨g,A,hg,hA,hloc⟩ := loc
  have sd : Ω' \ D ⊆ Ω \ D := sdiff_subset_sdiff sub (le_refl D)
  refine ⟨hmin,hprod,hZ,a,W,fun i hi => ha i (sub hi),fun i hi => hd i (sub hi),
    fun i hi => hw i (sub hi),?_,
    ⟨Λ,Χ,D,U,X,lift,tw,N,L,hD,hX,fun i hi => hu i (sd hi),
      fun i hi j hj => htw i (sd hi) j (sd hj),fun i hi => hzero i (sd hi),tz,
      fun i hi => hl i (sd hi)⟩,
    ⟨fun i hi => g i (sub hi),A,fun i hi w hw => hg i (sub hi) w hw,
      fun i hi => hA i (sub hi),fun i hi => hloc i (sub hi)⟩⟩
  intro U' hU' y
  exact (sum_le_sum_of_subset_of_nonneg sub
    (fun i hi _ => mul_nonneg (hd i hi) (by positivity))).trans (sieve U' hU' y)

theorem harmonic_lower_of_ratio {u d : ℕ → ℝ} {c D : ℝ} (h : Lower (fun n => u n / d n) c)
    (hd : Tendsto d atTop (𝓝 D)) (hD : 0 < D) : Lower u (c * D) := by
  intro t ht
  obtain ⟨c',h1,h2⟩ := exists_between ((div_lt_iff₀ hD).mpr ht)
  have hlim : Tendsto (fun n => c' * d n) atTop (𝓝 (c' * D)) := hd.const_mul c'
  filter_upwards [h c' h2,hd.eventually_const_lt hD,
    hlim.eventually_const_lt ((div_lt_iff₀ hD).mp h1)] with n hn hp hl
  exact hl.trans ((lt_div_iff₀ hp).mp hn)

theorem harmonic_local_box_count {F ι : Type} [Field F] [NumberField F]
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
    (outer : ∀ v, ∀ x ∈ J v, lo v ≤ x.val ∧ x.val ≤ hi v) :
    let y : ℕ → ι → T → Set.Icc (-2:ℝ) 2 := fun n i v =>
      Set.projIcc (-2:ℝ) 2 (by norm_num)
        (χ v.1 * ((Real.sqrt (Ideal.absNorm v.1.maximalIdeal.asIdeal) +
          (Real.sqrt (Ideal.absNorm v.1.maximalIdeal.asIdeal))⁻¹) *
            (D v.1).x (component v.1 n i)))
    let b' := (∏ v ∈ E, (L v).pl.real {x | Q v (twistPair (D v).label (twist v) x)}) *
      ∏ v : T, (harmonicModel (Ideal.absNorm v.1.maximalIdeal.asIdeal)).real (J v)
    let r := fun n => c / (∏ v, ((k n v:ℝ)-1))
    let Ωb := fun n => (Ω n).filter (fun i => y n i ∈ Set.pi Set.univ J)
    let Tb := fun n => (harmonicFullEvent K h Ω Z n).filter (fun i => y n i ∈ Set.pi Set.univ J)
    0 < b' ∧
    Tendsto (fun n => r n * (Ωb n).card) atTop (𝓝 b') ∧
    Lower (fun n => r n * (Tb n).card) (b'/4) ∧
    1/4 ≤ liminf (fun n => ((Tb n).card : ℝ) / (Ωb n).card) atTop := by
  intro y b' r Ωb Tb
  obtain ⟨N,hp⟩ := ideal_mertens_of_count hκ hd hd' ha count
  obtain ⟨q,hq,primes⟩ := adjoint_sieve_primes_of_prefix E hp
  have linearCount : ∀ Y : ℝ, 1 ≤ Y →
      ((awayIdeals (F:=F) ∅ Y).card : ℝ) ≤ (κ+A) * Y := by
    intro Y hY
    have hu := (le_abs_self _).trans (count Y hY)
    have hpow := Real.rpow_le_rpow_of_exponent_le hY (by linarith : 1-δ ≤ 1)
    rw [Real.rpow_one] at hpow
    linarith [mul_le_mul_of_nonneg_left hpow ha]
  have hbΩ : 0 < ∏ v ∈ E, (L v).pl.real {x | Q v (twistPair (D v).label (twist v) x)} :=
    prod_pos pos
  have hν : 0 < ∏ v : T, (harmonicModel (Ideal.absNorm v.1.maximalIdeal.asIdeal)).real (J v) := by
    refine prod_pos fun v _ => ?_
    have hq2 : 2 ≤ Ideal.absNorm v.1.maximalIdeal.asIdeal :=
      NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm v.1.maximalIdeal
    haveI := harmonic_model_probability hq2
    exact ENNReal.toReal_pos
      (harmonic_model_interval hq2 (hlh v) (hlo v) (hhi v) (J v) (inner v) (outer v)).2.ne'
      (measure_ne_top _ _)
  have hb' : 0 < b' := mul_pos hbΩ hν
  have hTR : ∀ᶠ R : ℝ in atTop, T ⊆ adjointCutoff E R := by
    have h1 : ∀ᶠ R : ℝ in atTop, ∀ v ∈ T, adjointQ v ≤ R :=
      (eventually_all_finset T).mpr fun v _ => eventually_ge_atTop (adjointQ v)
    filter_upwards [h1] with R hR
    intro v hv
    have hvE : v ∉ E := fun hE' => Finset.disjoint_left.mp hdis hE' hv
    exact (mem_sdiff.mp (((adjoint_cutoff_mem E R v).2).mpr ⟨hvE,hR v hv⟩)).1
  have harm : ∀ᶠ R in atTop,
      Tendsto (fun n => ∑ i ∈ Ωb n, adjointMass (b n i) (D₀ n) (adjointCutoff E R)) atTop (𝓝 b') ∧
      Lower (fun n => ∑ i ∈ Tb n, adjointMass (b n i) (D₀ n) (adjointCutoff E R)) (b'/4) := by
    filter_upwards [traces,hTR] with R hR hT
    obtain ⟨s,ambient,tr⟩ := hR
    obtain ⟨-,-,-,box⟩ := harmonic_local_box L D component E twist Q r₀ c₀ η ε σ adm hc₀ he ht
      tests norm sph hs sign T hdis kl χ hχ hκ hd hd' ha count hp K h hK hh
      (R:=adjointCutoff E R) subset_union_left hT ambient localPacket tr
    obtain ⟨lim,cond⟩ := box lo hi hlh hlo hhi J inner outer
    refine ⟨lim,?_⟩
    have hl := harmonic_lower_of_ratio (cond hbΩ) lim hb'
    rwa [show (1/4:ℝ) * b' = b'/4 by ring] at hl
  have sub : ∀ n, Tb n ⊆ Ωb n := fun n => filter_subset_filter _ (filter_subset _ _)
  have rows' : ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      adjointAnalyticRow E c C H J₁ A₁ M B₀ G R (K n) d₀ (k n) (Ωb n) (b n) (D₀ n) := by
    filter_upwards [rows] with R hR
    filter_upwards [hR] with n hn
    exact harmonic_row_subfamily E c C H J₁ A₁ M B₀ G R (K n) d₀ (k n) (Ω n) (Ωb n)
      (filter_subset _ _) (b n) (D₀ n) hn
  exact ⟨hb',adjoint_analytic_quarter E c H J₁ C (κ+A) q A₁ M B₀ G d₀ hA hm hB hG hc hC hq
    primes linearCount K hK k Ωb Tb sub b D₀ hb' rows' (harm.mono fun _ e => e.1)
    (harm.mono fun _ e => e.2)⟩

end QuadraticTwists.Hilbert.Hecke
