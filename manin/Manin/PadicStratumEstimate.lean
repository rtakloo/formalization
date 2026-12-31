import Manin.PadicStratum
import Manin.TubeDensity
import Manin.PadicApplication
import Manin.PadicCompactTube
import Manin.PadicPuncture

/-! Lemma 6.3. Apply the split-place character estimate on the
actual inverse image of the scheme contact locus. -/
namespace Manin
open AlgebraicGeometry CategoryTheory Set MeasureTheory ProbabilityTheory

variable {p d m : ℕ} [Fact p.Prime] {X U D : Scheme.{0}}
    {s : X ⟶ Spec (.of ℤ_[p])} [IsProper s] {u : U ⟶ X} [Mono u] {i : D ⟶ X}
    [Fintype (StratumPoint s u)]
    {T : Type} [TopologicalSpace T] [T2Space T] [MeasurableSpace T] [BorelSpace T]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] {ω : Measure T} [ω.IsOpenPosMeasure]
    (η : T → ScalarPoint s (algebraMap ℤ_[p] ℚ_[p]))
    {k : StratumPoint s u → PadicTangents p d × ℤ_[p] → T}
    {l : StratumPoint s u → T → PadicTangents p d × ℤ_[p]}
    {θ : AddChar ℚ_[p] ℂ} {f : T → ℚ_[p]} {A C : ℝ}

set_option maxHeartbeats 1000000 in
theorem padic_stratum_estimates (E : Finset (StratumPoint s u))
    (hd : 1 ≤ d) (hm : 0 < m) (hlt : m < p)
    (hlarge : 2 * (2*C + 2) ≤ p) (ha : (2*A)^2 ≤ p)
    (hn : |(Fintype.card (StratumPoint s u) : ℝ) - (p : ℝ) ^ (d - 1)| ≤
      A * (p : ℝ) ^ (d - 1) * Real.sqrt (p : ℝ)⁻¹)
    (hC : 0 ≤ C) (hb : (E.card : ℝ) ≤ C * (p : ℝ) ^ (d - 1) / p)
    (hθ : ∀ x, θ x = 1 ↔ ‖x‖ ≤ 1) (hf : Continuous f)
    (ho : ∀ a, IsOpen (η ⁻¹' stratumFiber ℚ_[p] s u a))
    (h : ∀ a, PadicDisk ω (η ⁻¹' stratumFiber ℚ_[p] s u a)
      (padicTangentMeasure (padicHaar p) d) (padicHaar p) (k a) (l a) (padicPunctured p))
    (hk : ∀ a, ContinuousOn (k a) (univ ×ˢ padicOrderOne p))
    (hl : ∀ a, ContinuousOn (l a) (η ⁻¹' stratumFiber ℚ_[p] s u a))
    (hz : ∀ a t, η t ∈ stratumFiber ℚ_[p] s u a →
      (η t ∈ schemeContact ℚ_[p] s u i ↔ (l a t).2 ∈ padicOrderOne p))
    (hnum : ∀ a ∉ E, ∃ (B : PadicTangents p d → ℤ_[p] → ℤ_[p]) (z : ZMod p), z ≠ 0 ∧
      (∀ y, PadicNumerator (B y)) ∧ (∀ y, PadicInt.toZMod (B y 0) = z) ∧
      ∀ t ∈ padicContact (η ⁻¹' stratumFiber ℚ_[p] s u a) (l a), f t =
        (B (l a t).1 (l a t).2 : ℚ_[p]) / ((l a t).2 : ℚ_[p]) ^ m) :
    let V := η ⁻¹' schemeContact ℚ_[p] s u i
    (IsCompact V ∧ IsOpen V) ∧
    ω.real V = (Fintype.card (StratumPoint s u) : ℝ) * ((p : ℝ) - 1) / (p : ℝ) ^ (d + 1) ∧
    ∀ (dg : Measure T) (H : T → ℝ), ω = dg.withDensity (fun t => ENNReal.ofReal (Real.exp (-H t))) →
      (∀ t ∈ V, ∀ r ∈ V, H t = H r) →
      IsProbabilityMeasure (cond dg V) ∧
      (∀ b, (cond dg V).real {t | ‖f t - b‖ ≤ 1} ≤ (2*C + 2*m)/p) ∧
      ‖∫ t, θ (f t) ∂cond dg V‖ ≤ 1/2 := by
  haveI := padic_haar_addHaar p
  haveI := padic_haar_probability p
  have hV := padic_stratum_contacts s u η i l hz
  have hdis := padic_stratum_disjoint s u η
  have htop := padic_compact_open_tube hV ho (fun a => (hl a).snd) hk h
  obtain ⟨hmass,hbox,hosc⟩ := padic_tube_estimates (σ := padicHaar p) E hm hlt hlarge ha hn hC hb hθ
    (padic_phase_norm hθ) hV (fun _ _ hab => (hdis hab).mono (fun _ hx => hx.1) (fun _ hx => hx.1))
    (padic_phase_integrable hθ hf ω _).aestronglyMeasurable
    (fun a => padic_raw_of_disk hd (h a) (hnum a))
  refine ⟨htop,hmass,?_⟩
  intro dg H hω hH
  rw [← cond_tube_inverse_height (κ := id) (w := H) hω htop.2.measurableSet hH]
  refine ⟨?_,hbox,hosc⟩
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp₀ := zero_lt_one.trans hp
  have hN := pow_pos hp₀ (d - 1)
  have hpos : 0 < ω.real (η ⁻¹' schemeContact ℚ_[p] s u i) := by
    rw [hmass]
    exact div_pos (mul_pos ((half_pos hN).trans_le (shell_point_lower hp₀ hN A ha hn))
      (sub_pos.mpr hp)) (pow_pos hp₀ _)
  obtain ⟨h₀,hfin⟩ := ENNReal.toReal_pos_iff.mp hpos
  exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite h₀.ne' hfin.ne

end Manin
