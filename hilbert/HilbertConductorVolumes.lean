import HilbertLevelTrace
import HilbertLevelNorm

/-! §23. Recover the mass of every conductor sublevel, including the
spherical set, directly from the local dimensions. No choice of unit
mask or Fricke action enters this calculation. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory

theorem integral_conductor_indicator {Ω : Type} [MeasurableSpace Ω]
    (pl : Measure Ω) (S : Set Ω) (hi : Integrable (S.indicator (1 : Ω → ℝ)) pl) :
    NullMeasurableSet S pl ∧ pl S < ⊤ ∧
      (∫ σ, S.indicator (1 : Ω → ℝ) σ ∂pl) = pl.real S := by
  classical
  have eq : {σ | 1 ≤ S.indicator (1 : Ω → ℝ) σ} = S := by
    ext σ
    by_cases hx : σ ∈ S <;> simp [hx]
  have hm : NullMeasurableSet S pl := by
    rw [← eq]
    exact nullMeasurableSet_le aemeasurable_const hi.aemeasurable
  have hfin : pl S < ⊤ := by
    rw [← eq]
    exact hi.measure_ge_lt_top zero_lt_one
  refine ⟨hm,hfin,?_⟩
  rw [← integral_congr_ae (indicator_ae_eq_of_ae_eq_set hm.toMeasurable_ae_eq),
    integral_indicator_one (measurableSet_toMeasurable pl S),measureReal_def,
    measure_toMeasurable,measureReal_def]

theorem conductor_difference {Ω : Type} [MeasurableSpace Ω] (pl : Measure Ω)
    (c : Ω → ℕ) (a : ℕ → ℝ)
    (H : ∀ r : ℕ, Integrable (fun σ => ((r+1-c σ : ℕ):ℝ)) pl ∧
      a r = ∫ σ, ((r+1-c σ : ℕ):ℝ) ∂pl) (r : ℕ) :
    NullMeasurableSet {σ | c σ ≤ r} pl ∧ pl {σ | c σ ≤ r} < ⊤ ∧
    pl.real {σ | c σ ≤ r} = a r - (if r = 0 then 0 else a (r-1)) := by
  classical
  have prev : Integrable (fun σ => ((r-c σ : ℕ):ℝ)) pl ∧
      (if r = 0 then 0 else a (r-1)) = ∫ σ, ((r-c σ : ℕ):ℝ) ∂pl := by
    cases r with
    | zero => simp
    | succ r => simpa using H r
  have e : {σ | c σ ≤ r}.indicator (1 : Ω → ℝ) =
      fun σ => ((r+1-c σ : ℕ):ℝ) - ((r-c σ : ℕ):ℝ) := by
    funext σ
    by_cases h : c σ ≤ r
    · rw [Set.indicator_of_mem (show σ ∈ {σ | c σ ≤ r} from h),
        show r+1-c σ = (r-c σ)+1 by omega]
      simp
    rw [Set.indicator_of_not_mem (show σ ∉ {σ | c σ ≤ r} from h),
      show r+1-c σ = 0 by omega,show r-c σ = 0 by omega]
    simp
  obtain ⟨hm,hf,he⟩ := integral_conductor_indicator pl {σ | c σ ≤ r}
    (by rw [e]; exact (H r).1.sub prev.1)
  refine ⟨hm,hf,?_⟩
  rw [← he,e,integral_sub (H r).1 prev.1,← (H r).2,← prev.2]

variable (D : TestDual) [MeasurableSpace D.Ω] (pl : Measure D.Ω)
  (hp : PlancherelLaw D pl) [D.μ.IsOpenPosMeasure]
  (c : D.Ω → ℕ) (L : ℕ → Subgroup D.G)
  (ho : ∀ r, IsOpen (L r : Set D.G)) (hc : ∀ r, IsCompact (L r : Set D.G))
  (hf : ∀ r σ, FiniteDimensional ℂ (invariantSpace D (L r) σ))
  (hd : ∀ r σ, Module.finrank ℂ (invariantSpace D (L r) σ) = r+1-c σ)

def sublevelMass (r : ℕ) : ℝ :=
  (D.μ.real (L r))⁻¹ - (if r = 0 then 0 else (D.μ.real (L (r-1)))⁻¹)

include hp ho hc hf hd

theorem conductor_volumes (r : ℕ) :
    NullMeasurableSet {σ | c σ ≤ r} pl ∧ pl {σ | c σ ≤ r} < ⊤ ∧
    pl.real {σ | c σ ≤ r} = sublevelMass D L r :=
  conductor_difference pl c (fun k => (D.μ.real (L k))⁻¹)
    (fun k => level_trace D pl hp (L k) (ho k) (hc k)
      (level_volume D (L k) (hc k) (ho k)) c k (hf k) (hd k)) r

theorem exact_conductor_volume (r : ℕ) :
    NullMeasurableSet {σ | c σ = r} pl ∧ pl {σ | c σ = r} < ⊤ ∧
    pl.real {σ | c σ = r} = sublevelMass D L r -
      (if r = 0 then 0 else sublevelMass D L (r-1)) := by
  have h := conductor_volumes D pl hp c L ho hc hf hd
  cases r with
  | zero => simpa using h 0
  | succ r =>
    have e : {σ | c σ = r+1} = {σ | c σ ≤ r+1} \ {σ | c σ ≤ r} := by
      ext σ
      simp only [Set.mem_setOf_eq,Set.mem_diff]
      omega
    have sub : {σ | c σ ≤ r} ⊆ {σ | c σ ≤ r+1} :=
      fun _ hx => le_trans hx (Nat.le_succ r)
    obtain ⟨m,f,v⟩ := h (r+1)
    obtain ⟨m',f',v'⟩ := h r
    rw [e]
    refine ⟨m.diff m',measure_lt_top_mono Set.diff_subset f,?_⟩
    rw [if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel,← v,← v']
    simp only [measureReal_def,measure_diff sub m' f'.ne,
      ENNReal.toReal_sub_of_le (measure_mono sub) f.ne]

end QuadraticTwists.Hilbert.Hecke
