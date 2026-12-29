import HilbertHarmonicRelativeTests
import HilbertHarmonicLocalQuarter
import HilbertAdjointSignedEndpoints

/-! §28, 6687–6710. Use one fixed product at a time, including the exact
conductor majorant. The central event does not vary with the cutoff. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open QuadraticTwists.Hilbert.Density
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel
variable {F ι : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

def harmonicRelativeInput (w : FinitePlace F) (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (A : MixedFamily w L) (t : L.D.Ω → L.D.Ω) (r : ℕ) : Prop :=
  ∃ (χ : (fieldAt w)ˣ →* ℂ) (sq : ∀ x, χ x ^ 2 = 1),
    (∀ σ π, ∀ U : L.D.X σ ≃ₗᵢ[ℂ] L.D.X π,
      (∀ g v, L.D.ρ π g (U v) = U (L.D.ρ σ g v)) → σ = π) ∧
    Continuous χ ∧ harmonicExhaustiveTemperedDual w L ∧
    (∀ σ, harmonicFell L.D σ) ∧ (∀ σ, harmonicHilbertIrred L.D σ) ∧
    (∀ σ π, ∀ U : L.D.X σ ≃ₗᵢ[ℂ] L.D.X π,
      (∀ g z, L.D.ρ π (originalEquiv w L g) (U z) =
        harmonicLocalDet χ sq g • U (L.D.ρ σ (originalEquiv w L g) z)) →
      (A.label π).1 ≤ max (A.label σ).1 (2*r)) ∧
    ∀ σ, ∃ U : L.D.X σ ≃ₗᵢ[ℂ] L.D.X (t σ),
      ∀ g z, L.D.ρ (t σ) (originalEquiv w L g) (U z) =
        harmonicLocalDet χ sq g • U (L.D.ρ σ (originalEquiv w L g) z)

theorem harmonic_relative_sequence (w : FinitePlace F) (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (A : MixedFamily w L) (t : L.D.Ω → L.D.Ω) (r c : ℕ) (Q : JointLabel → Prop)
    (data : harmonicRelativeInput w L A t r)
    (fixed : ∀ p, Q p → p.1.1 = c ∨ p.2.1 = c) :
    let S := {x | Q (twistPair A.label t x)}
    let T := {x | (A.label x).1 ≤ max 2 (c+2*r)}
    ∃ (B : ℕ → SpectralTest L.D L.h) (C : SpectralTest L.D L.h),
      (S.Nonempty → 0 < L.pl.real S) ∧ S ⊆ T ∧
      (∀ x, C.A x = if x ∈ T then 1 else 0) ∧
      (∀ n x, (0 ≤ (B n).A x ∧ (B n).A x ≤ 1) ∧
        (x ∉ T → (B n).A x = 0) ∧
        |(B n).A x - (if x ∈ S then 1 else 0)| ≤ 1 / ((n:ℝ)+1)) ∧
      Tendsto (fun n => ∫ x, (B n).A x ∂L.pl) atTop (𝓝 (L.pl.real S)) ∧
      ∀ ε : ℝ, (∀ x ∈ S, labelSign (A.label x).2 = ε) →
        Tendsto (fun n => ∫ x, (B n).A x * labelSign (A.label x).2 ∂L.pl)
          atTop (𝓝 (ε * L.pl.real S)) := by
  intro S T
  obtain ⟨χ,sq,sep,hc,exh,fell,irr,bls,act⟩ := data
  obtain ⟨u,_,_,_,uniq,cap,_,tests⟩ :=
    harmonic_relative_tests w L A χ sq sep hc exh fell irr r bls
  have same : u = t := by
    funext σ
    obtain ⟨U,h⟩ := act σ
    exact uniq σ _ U h
  subst u
  obtain ⟨test,pos⟩ := tests c Q fixed
  obtain ⟨C,hC⟩ := cap (max 2 (c+2*r)) (le_max_left _ _)
  obtain ⟨B,_,sub,_,approx,lim,sign⟩ := harmonic_local_limits w L A (mixed_trace_exact w)
    t r c Q (fun n => 1 / ((n:ℝ)+1)) (fun n => by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat (fun n => test _ (by positivity))
  exact ⟨B,C,pos.mp,sub,hC,approx,lim,sign⟩

variable (L : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (D : ∀ w, MixedFamily w (L w)) (component : ∀ w, ℕ → ι → (L w).D.Ω)

def harmonicFixedProducts (R : Finset P) (ε : ℝ) (K h : ℕ → ℝ) (s : ℕ → Finset ι)
    (d : ℕ → ι → ℝ) (Z : ℕ → ι → ℝ) : Prop :=
  (∀ k, ∀ i ∈ s k, 0 ≤ d k i) ∧
  ∀ B : ∀ v, SpectralTest (L v).D (L v).h,
  (∀ v ∈ R, ∀ x, 0 ≤ (B v).A x ∧ (B v).A x ≤ 1) →
  let w := fun k i => d k i * ∏ v ∈ R, (B v).A (component v k i)
  let m := ∏ v ∈ R, ∫ x, (B v).A x ∂(L v).pl
  let z := ∏ v ∈ R, ∫ x, (B v).A x * labelSign ((D v).label x).2 ∂(L v).pl
  (∃ H : ℝ, ∀ᶠ k in atTop, ∃ a : ι → Ideal (𝓞 F) → ℝ,
    (∀ i ∈ s k, a i 1 = 1) ∧ WW (mixedPrimeSet R) (K k) m H (s k) (w k) a) ∧
  ∀ θ : ℝ, 0 < θ → θ < 1/3 →
    Lower (fun k => ∑ i ∈ s k, w k i *
      (if centralThreshold (K k) (h k/2) < |Z k i| then 1 else 0))
      ((m + ε * z) / 2 * θ / (1+θ))

theorem harmonic_signed_masses
    (E : Finset P) (t : ∀ v, (L v).D.Ω → (L v).D.Ω)
    (Q : P → JointLabel → Prop) (r c : P → ℕ)
    (data : ∀ v, harmonicRelativeInput v (L v) (D v) (t v) (r v))
    (fixed : ∀ v p, Q v p → p.1.1 = c v ∨ p.2.1 = c v)
    (compatible : ∀ v ∈ E, ∃ x, Q v (twistPair (D v).label (t v) x))
    (norm : ∀ v ∉ E, (L v).D.μ ((D v).family.levels 0) = 1)
    (sph : ∀ v ∉ E, ∀ x, Q v (twistPair (D v).label (t v) x) ↔ ((D v).label x).1 = 0)
    (ε : ℝ) (σ : P → ℝ) (sign : ε * (∏ v ∈ E, σ v) = 1)
    (hs : ∀ v ∈ E, ∀ x, Q v (twistPair (D v).label (t v) x) →
      labelSign ((D v).label x).2 = σ v)
    (K h : ℕ → ℝ) (hK : Tendsto K atTop atTop) (hh : Tendsto h atTop atTop) (Ω : ℕ → Finset ι)
    (Z : ℕ → ι → ℂ) (adm : ℕ → ι → Prop) (m : ℕ → ι → Finset P → ℝ)
    (packet : ∀ k i, i ∈ Ω k ↔ adm k i ∧ ∀ v,
      Q v (twistPair (D v).label (t v) (component v k i)))
    (products : ∀ᶠ R in atTop, ∃ (s : ℕ → Finset ι) (Y : ℕ → ι → ℝ),
      (∀ᶠ k in atTop, ∀ i ∈ Ω k, m k i (adjointCutoff E R) ≠ 0 → omittedEulerLaw (adjointCutoff E R) (Y k i) (Z k i)) ∧
      (∀ k i, i ∈ s k ↔ adm k i ∧
        ∀ v ∉ adjointCutoff E R, ((D v).label (component v k i)).1 = 0) ∧
      harmonicFixedProducts L D component (adjointCutoff E R) ε K h s
        (fun k i => m k i (adjointCutoff E R)) Y) :
    let b := ∏ v ∈ E, (L v).pl.real {x | Q v (twistPair (D v).label (t v) x)}
    0 < b ∧ ∀ᶠ R in atTop,
      Tendsto (fun k => ∑ i ∈ Ω k, m k i (adjointCutoff E R)) atTop (𝓝 b) ∧
      Lower (fun k => ∑ i ∈ harmonicFullEvent K h Ω Z k, m k i (adjointCutoff E R)) (b/4) := by
  intro b
  let S := fun v => {x | Q v (twistPair (D v).label (t v) x)}
  choose B C pos sub cap approx lim sg using fun v =>
    harmonic_relative_sequence v (L v) (D v) (t v) (r v) (c v) (Q v) (data v) (fixed v)
  refine ⟨prod_pos fun v hv => pos v (compatible v hv),?_⟩
  obtain ⟨_,hp,signs⟩ := harmonic_spherical_enlarge E L D norm S sph
  obtain ⟨sgn,eq⟩ := signs σ hs
  let σ' := fun v => if v ∈ E then σ v else 1
  filter_upwards [products] with R hR
  obtain ⟨s,Y,same,ambient,hd,tr⟩ := hR
  let U := adjointCutoff E R
  have inc : E ⊆ U := subset_union_left
  let d := fun k i => m k i U
  let I := fun k i => if i ∈ Ω k then (1:ℝ) else 0
  let A := fun n k i => ∏ v ∈ U, (B v n).A (component v k i)
  have selected (k : ℕ) : (s k).filter (fun i => ∀ v, ∀ _ : v ∈ U,
      component v k i ∈ S v) = Ω k :=
    harmonic_local_packet_eq E U inc (fun v i => component v k i ∈ S v)
      (fun v i => ((D v).label (component v k i)).1 = 0) (s k) (Ω k) (adm k)
      (fun v hv i => sph v hv _) (ambient k) (packet k)
  have prime := fun p hp => (adjoint_base_primes U p hp).2.ne_top
  have capUnit : ∀ v ∈ U, ∀ x, 0 ≤ (C v).A x ∧ (C v).A x ≤ 1 := by
    intro v _ x
    rw [cap]
    split <;> simp
  have tests (n : ℕ) := tr (fun v => B v n) (fun v _ x => (approx v n x).1)
  have bound := harmonic_ww_mass prime hK (tr C capUnit).1
  let M := ∏ v ∈ U, ∫ x, (C v).A x ∂(L v).pl
  have cut : Nonempty (Cutoff s d I A) := by
    refine ⟨⟨fun k i => ∏ v ∈ U, (C v).A (component v k i),
      fun n => (U.card:ℝ)*(1/((n:ℝ)+1)),M+1,hd,?_,fun n => by positivity,?_,
      (bound.eventually_lt_const (show M < M+1 by linarith)).mono fun _ h => h.le⟩⟩
    · intro n k i hi
      have idI := harmonic_packet_indicator U (s k)
        (fun v _ j => component v k j ∈ S v) i hi
      rw [selected k] at idI
      have hprod : (∏ v ∈ U, if component v k i ∈ S v then (1:ℝ) else 0) = I k i := by
        refine Eq.trans ?_ idI
        exact prod_congr rfl fun v hv => by simp only [dif_pos hv]
      rw [← hprod]
      refine harmonic_product_error U (fun v => (B v n).A (component v k i))
        (fun v => if component v k i ∈ S v then 1 else 0)
        (fun v => (C v).A (component v k i)) ?_ ?_ ?_ ?_ ?_
      · intro v _
        exact (abs_of_nonneg (approx v n _).1.1).trans_le (approx v n _).1.2
      · intro v _
        dsimp only
        split <;> simp
      · intro v _
        simp only [cap]
        split <;> simp
      · intro v _ hz
        simp only [cap] at hz
        split at hz
        · exact (one_ne_zero hz).elim
        next hx => exact ⟨(approx v n _).2.1 hx,if_neg (fun h => hx (sub v h))⟩
      · exact fun v _ => (approx v n _).2.2
    · simpa only [mul_zero] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (U.card:ℝ)
  have hm := tendsto_finset_prod U (fun v _ => lim v)
  have hz := tendsto_finset_prod U (fun v _ => sg v (σ' v) (sgn v))
  have main : (∏ v ∈ U, (L v).pl.real (S v)) = b := hp U inc
  have plus := hm.add (hz.const_mul ε)
  have hsign : ε * (∏ v ∈ U, σ' v) = 1 := by rw [(eq U inc).1]; exact sign
  rw [prod_mul_distrib,← mul_assoc,hsign,one_mul,← two_mul] at plus
  change Tendsto _ _ (𝓝 (2 * ∏ v ∈ U, (L v).pl.real (S v))) at plus
  change Tendsto _ _ (𝓝 (∏ v ∈ U, (L v).pl.real (S v))) at hm
  rw [main] at plus hm
  let hit := fun k i => centralThreshold (K k) (h k/2) < |Y k i|
  have event := cut.some.event hit (by norm_num : (0:ℝ) < 1/3) plus
    (fun θ hθ hu n => (tests n).2 θ hθ hu)
  rw [show b*(1/3)/(1+1/3) = b/4 by ring] at event
  have sel (k : ℕ) : (s k).filter (fun i => i ∈ Ω k) = Ω k := by
    ext i
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨by rw [← selected k] at h; exact (mem_filter.mp h).1,h⟩⟩
  constructor
  · have mass := cut.some.mass hm (fun n => harmonic_ww_mass prime hK (tests n).1)
    simpa only [I,mul_ite,mul_one,mul_zero,← sum_filter,sel] using mass
  have lower : Lower (fun k => ∑ i ∈ (Ω k).filter (hit k), d k i) (b/4) := by
    intro p h
    filter_upwards [event p h] with k hk
    rw [← sel k]
    refine hk.trans_eq ?_
    rw [sum_filter,sum_filter]
    exact sum_congr rfl fun i _ => by by_cases hi : i ∈ Ω k <;> simp [I,hi,hit]
  have tr' := full_event_transfer U hK hh Ω d Y Z
    (fun k i hi => hd k i (by rw [← selected k] at hi; exact (mem_filter.mp hi).1))
    same (r:=b/4)
  simp only [harmonicFullEvent,hit,mul_ite,mul_one,mul_zero,← sum_filter] at tr' lower ⊢
  exact tr' lower

theorem harmonic_signed_quarter [IsTotallyReal F] {Λ Χ : Type}
    (E : Finset P) (t : ∀ v, (L v).D.Ω → (L v).D.Ω)
    (Q : P → JointLabel → Prop) (r c : P → ℕ)
    (data : ∀ v, harmonicRelativeInput v (L v) (D v) (t v) (r v))
    (fixed : ∀ v p, Q v p → p.1.1 = c v ∨ p.2.1 = c v)
    (compatible : ∀ v ∈ E, ∃ x, Q v (twistPair (D v).label (t v) x))
    (norm : ∀ v ∉ E, (L v).D.μ ((D v).family.levels 0) = 1)
    (sph : ∀ v ∉ E, ∀ x, Q v (twistPair (D v).label (t v) x) ↔ ((D v).label x).1 = 0)
    (ε : ℝ) (σ : P → ℝ) (sign : ε * (∏ v ∈ E, σ v) = 1)
    (hs : ∀ v ∈ E, ∀ x, Q v (twistPair (D v).label (t v) x) →
      labelSign ((D v).label x).2 = σ v)
    (K h : ℕ → ℝ) (hK : Tendsto K atTop atTop) (hh : Tendsto h atTop atTop) (Ω : ℕ → Finset ι)
    (Z : ℕ → ι → ℂ) (adm : ℕ → ι → Prop) (m : ℕ → ι → Finset P → ℝ)
    (packet : ∀ k i, i ∈ Ω k ↔ adm k i ∧ ∀ v,
      Q v (twistPair (D v).label (t v) (component v k i)))
    (products : ∀ᶠ R in atTop, ∃ (s : ℕ → Finset ι) (Y : ℕ → ι → ℝ),
      (∀ᶠ k in atTop, ∀ i ∈ Ω k, m k i (adjointCutoff E R) ≠ 0 → omittedEulerLaw (adjointCutoff E R) (Y k i) (Z k i)) ∧
      (∀ k i, i ∈ s k ↔ adm k i ∧
        ∀ v ∉ adjointCutoff E R, ((D v).label (component v k i)).1 = 0) ∧
      harmonicFixedProducts L D component (adjointCutoff E R) ε K h s
        (fun k i => m k i (adjointCutoff E R)) Y)
    (C : ℝ) (M : ℕ) (hc : 0 ≤ C)
    (B L₀ c₁ HD HX HU : ℝ) (hc₀ : 0 ≤ c₁)
    (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ) (A : ℝ) (ha : 0 ≤ A)
    (analytic : ∀ Q u, u ∈ family Q → Differentiable ℂ (full u) ∧
      ∃ a : ℕ → ℂ, a 1 = 1 ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (full u s))
    (tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        A * (Q*T^(Module.finrank ℚ F))^(adjointTZPower * (1-σ)))
    (k : ℕ → InfinitePlace F → ℕ)
    (rows : ∀ᶠ cut in atTop, ∀ᶠ j in atTop,
      adjointSignedEndpointRow (Χ:=Χ) E C M B L₀ c₁ HD HX HU
        family full (K j) (k j) (Ω j) (m j) cut)
    (ρ : ℕ → Finset ι) (W : ℕ → ι → ℂ) (tw : ℕ → ι → ι)
    (htw : ∀ n, Function.Involutive (tw n))
    (matchRows : ∀ n i, i ∈ ρ n ↔ tw n i ∈ Ω n)
    (central : ∀ n, ∀ i ∈ ρ n, Z n (tw n i) = W n i) :
    let T := harmonicFullEvent K h Ω Z
    let U := harmonicFullEvent K h ρ W
    (∀ n i, i ∈ U n ↔ tw n i ∈ T n) ∧
    1/4 ≤ liminf (fun n => ((U n).card : ℝ) / (ρ n).card) atTop := by
  intro T U
  obtain ⟨hb,harm⟩ := harmonic_signed_masses L D component E t Q r c data fixed
    compatible norm sph ε σ sign hs K h hK hh Ω Z adm m packet products
  have transfer := (adjoint_signed_endpoints E C M hc B L₀ c₁ HD HX HU hc₀
    family full A ha analytic tz K hK k Ω m rows).2.2
  have result := (transfer T (fun n => filter_subset _ _) _ hb
    (harm.mono fun _ h => h.1) (harm.mono fun _ h => h.2)).2.2
  have cards (n : ℕ) : (ρ n).card = (Ω n).card ∧ (U n).card = (T n).card :=
    harmonic_twist_cards (Ω n) (ρ n) (tw n) (htw n) (matchRows n) (Z n) (W n) (central n)
      (centralThreshold (K n) (h n))
  constructor
  · intro n i
    unfold U T harmonicFullEvent
    rw [mem_filter,mem_filter,← matchRows n i]
    exact and_congr_right fun hi => by rw [central n i hi]
  simp_rw [fun n => (cards n).1,fun n => (cards n).2]
  exact result

end QuadraticTwists.Hilbert.Hecke
