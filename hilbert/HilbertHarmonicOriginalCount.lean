import HilbertHarmonicSignedProducts
import HilbertHarmonicFamilySize

/-! Main theorem, lines 5057–5069. Count and threshold event on the original packet
with the same twist and the same weight sequence, conditional on the signed rows. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open QuadraticTwists.Hilbert.Density
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel
variable {F ι : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

variable (L : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w)
  (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (D : ∀ w, MixedFamily w (L w)) (component : ∀ w, ℕ → ι → (L w).D.Ω)

theorem harmonic_original_count [IsTotallyReal F] {Λ Χ : Type}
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
    (traces : ∃ cap : ℕ → ℕ, Tendsto cap atTop atTop ∧ ∀ᶠ R in atTop, ∃ s : ℕ → Finset ι,
      (∀ k i, i ∈ s k ↔
        (adm k i ∧ ∀ v, ((D v).label (component v k i)).1 ≤ max (cap k) (max 2 (c v + 2*r v))) ∧
        ∀ v ∉ adjointCutoff E R, ((D v).label (component v k i)).1 = 0) ∧
      harmonicLocalRows L D component (adjointCutoff E R) (idealClassResidue F) ε K s Ω
        (fun k i => m k i (adjointCutoff E R)) Z)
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
    let b := ∏ v ∈ E, (L v).pl.real {x | Q v (twistPair (D v).label (t v) x)}
    let scal := fun n => c₁ / (∏ u, ((k n u:ℝ)-1))
    let lo := b * (3 / 4) ^ Fintype.card (InfinitePlace F) / (2 * c₁)
    let hi := 2 * b / c₁
    let T := harmonicFullEvent K h Ω Z
    let U := harmonicFullEvent K h ρ W
    0 < b ∧ 0 < c₁ ∧ 0 < lo ∧ 0 < hi ∧
    Tendsto (fun n => scal n * (ρ n).card) atTop (𝓝 b) ∧
    (∀ᶠ n in atTop, lo * K n ≤ ((ρ n).card:ℝ) ∧ ((ρ n).card:ℝ) ≤ hi * K n) ∧
    (∀ n i, i ∈ U n ↔ tw n i ∈ T n) ∧
    Lower (fun n => scal n * (U n).card) (b/4) ∧
    1/4 ≤ liminf (fun n => ((U n).card : ℝ) / (ρ n).card) atTop := by
  intro b scal lo hi T U
  obtain ⟨cap,_,traceRows⟩ := traces
  let bounded := fun (n : ℕ) (i : ι) => adm n i ∧
    ∀ v, ((D v).label (component v n i)).1 ≤ max (cap n) (max 2 (c v + 2*r v))
  have selected : ∀ n i, i ∈ Ω n ↔ bounded n i ∧ ∀ v,
      Q v (twistPair (D v).label (t v) (component v n i)) := by
    intro n i
    rw [packet n i]
    constructor
    · rintro ⟨had,all⟩
      refine ⟨⟨had,fun v => ?_⟩,all⟩
      obtain ⟨_,_,_,sub,_⟩ := harmonic_relative_sequence v (L v) (D v) (t v) (r v) (c v)
        (Q v) (data v) (fixed v)
      have hlevel : ((D v).label (component v n i)).1 ≤ max 2 (c v + 2*r v) := sub (all v)
      exact hlevel.trans (le_max_right _ _)
    · exact fun h => ⟨h.1.1,h.2⟩
  have products : ∀ᶠ R in atTop, ∃ (s : ℕ → Finset ι) (Y : ℕ → ι → ℝ),
      (∀ᶠ n in atTop, ∀ i ∈ Ω n, m n i (adjointCutoff E R) ≠ 0 →
        omittedEulerLaw (adjointCutoff E R) (Y n i) (Z n i)) ∧
      (∀ n i, i ∈ s n ↔ bounded n i ∧
        ∀ v ∉ adjointCutoff E R, ((D v).label (component v n i)).1 = 0) ∧
      harmonicFixedProducts L D component (adjointCutoff E R) ε K h s
        (fun n i => m n i (adjointCutoff E R)) Y := by
    filter_upwards [traceRows] with R hR
    obtain ⟨s,spec,localRows⟩ := hR
    obtain ⟨Y,law,products⟩ := harmonic_signed_products L D component _ ε K h hK hh s Ω _ Z localRows
    exact ⟨s,Y,law,spec,products⟩
  obtain ⟨hb,harm⟩ := harmonic_signed_masses L D component E t Q r c data fixed
    compatible norm sph ε σ sign hs K h hK hh Ω Z bounded m selected products
  have transfer := (adjoint_signed_endpoints E C M hc B L₀ c₁ HD HX HU hc₀
    family full A ha analytic tz K hK k Ω m rows).2.2
  obtain ⟨mass,event,quarter⟩ := transfer T (fun n => filter_subset _ _) b hb
    (harm.mono fun _ h => h.1) (harm.mono fun _ h => h.2)
  have weights : ∀ᶠ n in atTop, (∀ u, 4 ≤ k n u) ∧ (∏ u, (k n u:ℝ)) = K n := by
    obtain ⟨cut,hcut⟩ := rows.exists
    filter_upwards [hcut] with n row
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hk,weight,_⟩ := row
    exact ⟨hk,weight⟩
  obtain ⟨pos,bounds⟩ := family_size_of_scaled_limit hc₀ hb K k (fun n => (Ω n).card)
    weights mass
  have cards (n : ℕ) : (ρ n).card = (Ω n).card ∧ (U n).card = (T n).card :=
    harmonic_twist_cards (Ω n) (ρ n) (tw n) (htw n) (matchRows n) (Z n) (W n) (central n)
      (centralThreshold (K n) (h n))
  have bp : 0 < b := hb
  refine ⟨bp,pos,by unfold lo; positivity,by unfold hi; positivity,?_⟩
  simp_rw [fun n => (cards n).1,fun n => (cards n).2]
  refine ⟨mass,bounds,?_,event,quarter⟩
  intro n i
  unfold U T harmonicFullEvent
  rw [mem_filter,mem_filter,← matchRows n i]
  exact and_congr_right fun hi => by rw [central n i hi]

end QuadraticTwists.Hilbert.Hecke
