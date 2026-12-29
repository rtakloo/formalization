import HilbertConductorVolumes
import HilbertMixedPlancherelFinite

/-! §§28, 30, lines 6687–6705 and 6988–6999. Apply Plancherel inversion
to the normalized compact projector at level zero. Only the group Haar
normalization is needed at added places. The spectral line there has
positive local sign, so neither product changes on enlargement. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
set_option maxHeartbeats 900000

theorem harmonic_spherical_mass (v : P) {τ : fieldAt v → ℂ} {d : ℕ}
    (L : TracePlace v τ d) (D : MixedFamily v L)
    (mass : L.D.μ (D.family.levels 0) = 1) :
    let K := D.family.levels 0
    let S := {x | (D.label x).1 = 0}
    (∀ x,
      let T := testAction L.D.μ (L.D.ρ x) (normalizedLevelTest L.D K)
        (smooth_integrable L.D (compact_level_smooth L.D K (D.family.opn 0) (D.family.compact 0)) x)
      Module.Finite ℂ (LinearMap.range T) ∧ imageTrace T = if x ∈ S then 1 else 0) ∧
    NullMeasurableSet S L.pl ∧ L.pl S = 1 ∧ L.pl.real S = 1 ∧
    ∀ x ∈ S, labelSign (D.label x).2 = 1 := by
  intro K S
  have e (x) : Module.finrank ℂ (invariantSpace L.D K x) =
      if x ∈ S then 1 else 0 := by
    rw [D.family.dim]
    simp only [S,Set.mem_setOf_eq]
    split <;> omega
  constructor
  · intro x
    have h := normalized_level_trace L.D K (D.family.opn 0) (D.family.compact 0)
      (D.family.positive 0) x (D.family.finite 0 x)
    refine ⟨h.1,h.2.trans ?_⟩
    rw [e]
    split <;> simp
  obtain ⟨hi,he⟩ := level_trace L.D L.pl L.hp K (D.family.opn 0) (D.family.compact 0)
    (D.family.positive 0) (fun x => (D.label x).1) 0 (D.family.finite 0) (D.family.dim 0)
  have eq : (fun x => ((0+1-(D.label x).1 : ℕ) : ℝ)) = S.indicator (1 : L.D.Ω → ℝ) := by
    funext x
    rw [← D.family.dim 0 x,e]
    by_cases hx : x ∈ S <;> simp [hx]
  rw [eq] at hi he
  obtain ⟨hm,hf,hv⟩ := integral_conductor_indicator L.pl S hi
  have hr : L.pl.real S = 1 := by
    rw [← hv,← he]
    simp [K,Measure.real,mass]
  refine ⟨hm,?_,hr,?_⟩
  · rw [← ENNReal.ofReal_toReal hf.ne,show (L.pl S).toReal = 1 from hr,ENNReal.ofReal_one]
  intro x hx
  have h := family_admissible v L.D L.ψ L.P L.h L.H D.label D.x D.family x
  simp [labelSign,h hx]

theorem harmonic_spherical_enlarge (E : Finset P)
    {τ : ∀ v : P, fieldAt v → ℂ} {d : P → ℕ}
    (L : ∀ v, TracePlace v (τ v) (d v)) (D : ∀ v, MixedFamily v (L v))
    (mass : ∀ v ∉ E, (L v).D.μ ((D v).family.levels 0) = 1)
    (S : ∀ v, Set (L v).D.Ω)
    (sph : ∀ v ∉ E, ∀ x, x ∈ S v ↔ ((D v).label x).1 = 0) :
    let μ := fun v => (L v).pl.real (S v)
    (∀ v ∉ E, μ v = 1) ∧
    (∀ R : Finset P, E ⊆ R → (∏ v ∈ R, μ v) = ∏ v ∈ E, μ v) ∧
    ∀ σ : P → ℝ, (∀ v ∈ E, ∀ x ∈ S v, labelSign ((D v).label x).2 = σ v) →
    let σ' := fun v => if v ∈ E then σ v else 1
    (∀ v, ∀ x ∈ S v, labelSign ((D v).label x).2 = σ' v) ∧
    ∀ R : Finset P, E ⊆ R →
      (∏ v ∈ R, σ' v) = (∏ v ∈ E, σ v) ∧
      (∏ v ∈ R, σ' v * μ v) = ∏ v ∈ E, σ v * μ v := by
  intro μ
  have localMass (v) (hv : v ∉ E) := harmonic_spherical_mass v (L v) (D v) (mass v hv)
  have hm (v) (hv : v ∉ E) : μ v = 1 := by
    have e : S v = {x | ((D v).label x).1 = 0} := Set.ext (sph v hv)
    unfold μ
    rw [e]
    exact (localMass v hv).2.2.2.1
  have hp (R : Finset P) (hs : E ⊆ R) : (∏ v ∈ R, μ v) = ∏ v ∈ E, μ v :=
    (prod_subset hs (fun v _ hv => hm v hv)).symm
  refine ⟨hm,hp,?_⟩
  intro σ hσ σ'
  constructor
  · intro v x hx
    by_cases hv : v ∈ E
    · simpa only [σ',if_pos hv] using hσ v hv x hx
    rw [show σ' v = 1 from if_neg hv]
    exact (localMass v hv).2.2.2.2 x ((sph v hv x).mp hx)
  intro R hs
  have eq : (∏ v ∈ R, σ' v) = ∏ v ∈ E, σ v := by
    rw [← prod_subset hs (f:=σ') (fun v _ hv => if_neg hv)]
    exact prod_congr rfl fun v hv => if_pos hv
  exact ⟨eq,by rw [prod_mul_distrib,prod_mul_distrib,eq,hp R hs]⟩

end QuadraticTwists.Hilbert.Hecke
