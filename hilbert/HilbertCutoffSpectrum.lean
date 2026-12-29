import HilbertSpectralTest
import HilbertCommonCutoffs

/-! §23. Identify the mass of a bounded-conductor set with the value
at the identity of a single cutoff. Measurability in the completed
Plancherel space follows from the trace formula itself. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
variable (D : TestDual) (h : ∀ σ, D.X σ) [MeasurableSpace D.Ω]
  (pl : Measure D.Ω) (hp : PlancherelLaw D pl)

include hp in
theorem cutoff_mass_identity (hh : ∀ σ, ‖h σ‖ = 1) (B : SpectralTest D h)
    (S : Set D.Ω) (he : B.A = S.indicator 1) :
    NullMeasurableSet S pl ∧ pl S < ⊤ ∧ B.f 1 = (pl.real S : ℂ) := by
  classical
  obtain ⟨hi,hf⟩ := spectral_real D h pl hh hp B
  have eq : {σ | 1 ≤ B.A σ} = S := by
    ext σ
    rw [Set.mem_setOf_eq,he]
    by_cases hx : σ ∈ S <;> simp [hx]
  have hm : NullMeasurableSet S pl := by
    rw [← eq]
    exact nullMeasurableSet_le aemeasurable_const hi.aemeasurable
  have hfin : pl S < ⊤ := by
    rw [← eq]
    exact hi.measure_ge_lt_top zero_lt_one
  refine ⟨hm,hfin,hf.trans ?_⟩
  congr 1
  rw [he,← integral_congr_ae (indicator_ae_eq_of_ae_eq_set hm.toMeasurable_ae_eq),
    integral_indicator_one (measurableSet_toMeasurable pl S),measureReal_def,
    measure_toMeasurable,measureReal_def]

variable (c : D.Ω → ℕ) (T : ∀ σ, NewvectorTable (D.X σ) (h σ) (c σ))
  (L : Subgroup D.G) (ho : IsOpen (L : Set D.G)) (hc : IsCompact (L : Set D.G))
  (U : FamilyOp D) (hu : twoSidedAverage D U)

include hp ho hu in
theorem cutoff_spectrum (r : ℕ) (hr : 1 ≤ r)
    (H : ∀ σ, UnitLevel (T σ) (U σ) (levelAverage D L hc σ) r)
    (low : r = 1 → ∃ (q : ℝ) (w : D.G) (x ε : D.Ω → ℂ) (J : FamilyOp D),
      1 < q ∧ (∀ σ, (T σ).q = q) ∧
      ∀ σ, LevelFricke (T σ) (J σ) (pointMass D w σ) (x σ) (ε σ)) :
    ∃ B : SpectralTest D h, B.A = {σ | c σ ≤ r}.indicator 1 ∧
      NullMeasurableSet {σ | c σ ≤ r} pl ∧ pl {σ | c σ ≤ r} < ⊤ ∧
      B.f 1 = (pl.real {σ | c σ ≤ r} : ℂ) := by
  classical
  have he : ∃ f : D.G → ℂ, SmoothTest D f ∧ ∀ σ v,
      (∫ g, f g • D.ρ σ g v ∂D.μ) =
        if c σ ≤ r then inner (𝕜:=ℂ) (h σ) v • h σ else 0 := by
    by_cases h1 : r = 1
    · obtain ⟨q,w,x,ε,J,hq,res,F⟩ := low h1
      subst r
      obtain ⟨f,_,hf,_,a⟩ := common_level_one_tests D L ho hc U hu h c T q hq w x ε J res H F
      exact ⟨f,hf,fun σ v => (a σ v).1⟩
    exact common_high_test D L ho hc U hu h c T r (by omega) H
  obtain ⟨f,hf,a⟩ := he
  let B : SpectralTest D h := ⟨f,hf,{σ | c σ ≤ r}.indicator 1,by
    intro σ v
    rw [a]
    by_cases hs : c σ ≤ r <;> simp [Set.indicator,hs]⟩
  exact ⟨B,rfl,cutoff_mass_identity D h pl hp (fun σ => (H σ).unit) B _ rfl⟩

end QuadraticTwists.Hilbert.Hecke
