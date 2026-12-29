import HilbertHarmonicSignedQuarter
import HilbertHarmonicWeightedTrace
import HilbertIdealConeTiles

/-! §28, 6650–6686. The moment argument takes place on the finite
ambient family. Only the selected packet needs the omitted Euler law. -/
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

theorem harmonic_signed_products [IsTotallyReal F] (R : Finset P) (ε : ℝ)
    (K h : ℕ → ℝ) (hK : Tendsto K atTop atTop) (hh : Tendsto h atTop atTop)
    (s Ω : ℕ → Finset ι) (d : ℕ → ι → ℝ) (Z : ℕ → ι → ℂ)
    (rows : harmonicLocalRows L D component R (idealClassResidue F) ε K s Ω d Z) :
    ∃ Y : ℕ → ι → ℝ,
      (∀ᶠ k in atTop, ∀ i ∈ Ω k, d k i ≠ 0 → omittedEulerLaw R (Y k i) (Z k i)) ∧
      harmonicFixedProducts L D component R ε K h s d Y := by
  obtain ⟨hd,a,Y,unit,omitted,tr⟩ := rows
  refine ⟨Y,omitted,hd,?_⟩
  intro B hb w m z
  have hw : ∀ k, ∀ i ∈ s k, 0 ≤ w k i :=
    fun k i hi => mul_nonneg (hd k i hi) (prod_nonneg fun v hv => (hb v hv _).1)
  have ww := tr (fun v _ => B v)
  dsimp only at ww
  have weights (k : ℕ) : (fun i => d k i *
      ∏ v ∈ R, (if _ : v ∈ R then (B v).A (component v k i) else 1)) = w k := by
    funext i
    exact congrArg (d k i * ·) (prod_congr rfl fun v hv => by simp [hv])
  have main : (∏ v ∈ R, if _ : v ∈ R then ∫ x, (B v).A x ∂(L v).pl else 1) = m :=
    prod_congr rfl fun v hv => by simp [hv]
  have signed : (∏ v ∈ R, if _ : v ∈ R then
      ∫ x, (B v).A x * labelSign ((D v).label x).2 ∂(L v).pl else 1) = z :=
    prod_congr rfl fun v hv => by simp [hv]
  simp only [weights,main,signed] at ww
  refine ⟨?_,?_⟩
  · obtain ⟨H,trace⟩ := ww.1
    refine ⟨H,trace.mono fun k hk => ⟨fun i => harmonicTraceCoeff R (a k i),?_,hk⟩⟩
    intro i _
    simp only [harmonicTraceCoeff,wwEulerCoeff_one,Complex.one_re]
  intro θ hθ hu
  obtain ⟨δ,hδ,hκ,_,C,hC,count,_⟩ := ideal_class_count_normalized F
  unfold ttIdealCount at count
  obtain ⟨M,hM⟩ := ideal_mertens_of_count hκ δ hδ hC count
  obtain ⟨x,h₁,h₂,h₀⟩ := harmonic_fixed_test_limits R hκ δ hδ hC count hM
    K h hK hh s w Y hw a unit m (m + ε*z) ww.1 ww.2.1 ww.2.2 θ hθ hu
  exact fixed_test s w x (fun k i => centralThreshold (K k) (h k/2) < |Y k i|)
    hθ hw h₁ h₂ h₀

/-- At a fixed finite place set, every product supported in a fixed
conductor box is unchanged by the growing ambient restriction eventually. -/
theorem harmonic_signed_cap_cover (U : Finset P) (r c level : P → ℕ)
    (cap : ℕ → ℕ) (growth : Tendsto cap atTop atTop)
    (B : ∀ v, SpectralTest (L v).D (L v).h)
    (support : ∀ v ∈ U, ∀ x, (B v).A x ≠ 0 → ((D v).label x).1 ≤ level v) :
    ∀ᶠ k : ℕ in atTop, ∀ i : ι,
      (∀ v ∉ U, ((D v).label (component v k i)).1 = 0) →
      (∏ v ∈ U, (B v).A (component v k i)) ≠ 0 →
      ∀ v, ((D v).label (component v k i)).1 ≤ max (cap k) (max 2 (c v + 2*r v)) := by
  filter_upwards [growth.eventually (eventually_ge_atTop (U.sup level))] with k hk
  intro i sph h v
  by_cases hv : v ∈ U
  · have nz : (B v).A (component v k i) ≠ 0 := fun hz => h (prod_eq_zero hv hz)
    exact (support v hv _ nz).trans (((Finset.le_sup (f:=level) hv).trans hk).trans
      (le_max_left _ _))
  rw [sph v hv]
  exact Nat.zero_le _

theorem harmonic_signed_from_rows [IsTotallyReal F] {Λ Χ : Type}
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
    let T := harmonicFullEvent K h Ω Z
    let U := harmonicFullEvent K h ρ W
    (∀ n i, i ∈ U n ↔ tw n i ∈ T n) ∧
    1/4 ≤ liminf (fun n => ((U n).card : ℝ) / (ρ n).card) atTop := by
  obtain ⟨cap,_,traceRows⟩ := traces
  let bounded := fun (n : ℕ) (i : ι) => adm n i ∧
    ∀ v, ((D v).label (component v n i)).1 ≤ max (cap n) (max 2 (c v + 2*r v))
  refine harmonic_signed_quarter L D component E t Q r c data fixed compatible norm sph
    ε σ sign hs K h hK hh Ω Z bounded m ?_ ?_ C M hc B L₀ c₁ HD HX HU hc₀
    family full A ha analytic tz k rows ρ W tw htw matchRows central
  · intro n i
    rw [packet n i]
    constructor
    · rintro ⟨had,all⟩
      refine ⟨⟨had,fun v => ?_⟩,all⟩
      obtain ⟨_,_,_,sub,_⟩ := harmonic_relative_sequence v (L v) (D v) (t v) (r v) (c v)
        (Q v) (data v) (fixed v)
      have hlevel : ((D v).label (component v n i)).1 ≤ max 2 (c v + 2*r v) := sub (all v)
      exact hlevel.trans (le_max_right _ _)
    · exact fun h => ⟨h.1.1,h.2⟩
  filter_upwards [traceRows] with R hR
  obtain ⟨s,spec,localRows⟩ := hR
  obtain ⟨Y,law,products⟩ := harmonic_signed_products L D component _ ε K h hK hh s Ω _ Z localRows
  exact ⟨s,Y,law,spec,products⟩

end QuadraticTwists.Hilbert.Hecke
