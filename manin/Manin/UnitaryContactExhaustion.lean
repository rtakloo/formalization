import Manin.UnitaryContactBox
import Mathlib.Analysis.Normed.Group.Tannery

/-! §35, v1 lines 7910–7923 and 7947. For a fixed cutoff and test, take
the limits of the two finite evaluations along the same exhaustion. The
resulting bound is uniform in the test and tends to zero with the cutoff.
Identification of the finite evaluations and convergence to the full
integrals are separate inputs. -/

namespace Manin

open Filter Topology

/-- The rational prime sum in the replacement bound vanishes as the cutoff grows. -/
theorem unitary_contact_tail_tendsto :
    Tendsto (fun R : ℕ ↦ ∑' p : {p : ℕ // p.Prime ∧ R < p}, unitaryContactPower p)
      atTop (𝓝 0) := by
  let s (R : ℕ) : Set ℕ := {p | p.Prime ∧ R < p}
  have hpoint (p : ℕ) :
      Tendsto (fun R ↦ (s R).indicator unitaryContactPower p) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop p] with R hR
    exact (Set.indicator_of_not_mem (show p ∉ s R from fun h ↦ not_lt_of_ge hR h.2) _).symm
  have h := tendsto_tsum_of_dominated_convergence
    (f := fun R ↦ (s R).indicator unitaryContactPower) (g := fun _ ↦ 0)
    unitary_contact_power_summable.norm hpoint
    (Eventually.of_forall fun _ p ↦ norm_indicator_le_norm_self unitaryContactPower p)
  rw [tsum_zero] at h
  exact h.congr' (Eventually.of_forall fun R ↦ (_root_.tsum_subtype (s R) unitaryContactPower).symm)

/-- The local types and masses are fixed across stages. The test may vary
with the stage and the external parameter, but both laws use the same test
at each stage. To apply this to integrals, identify the two finite evaluations
with the displayed sums and supply their pointwise limits separately. -/
theorem unitary_contact_replacement_of_exhaustion {ι : Type*} {T : ℕ → Type*}
    [∀ p, Fintype (T p)] {R d : ℕ} (F : ℕ → Finset ℕ)
    (hF : ∀ n, ∀ p ∈ F n, p.Prime ∧ R < p)
    (k o : ℕ → ℝ) (m : ∀ p, T p → ℝ)
    (f : ∀ _i : ι, ∀ n, (∀ p : ↥(F n), Option (Option (T p.val))) → ℂ)
    {M C D E : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hd : ∀ p, p.Prime → R < p → Fintype.card (T p) ≤ d)
    (hk : ∀ p, p.Prime → R < p → |k p - 1| ≤ D * ((p : ℝ)⁻¹) ^ 2)
    (ho : ∀ p, p.Prime → R < p → |o p| ≤ E * ((p : ℝ)⁻¹) ^ 2)
    (ht : ∀ p, p.Prime → R < p → ∀ t, |m p t - (p : ℝ)⁻¹| ≤
      C * ((p : ℝ)⁻¹ * Real.sqrt (p : ℝ)⁻¹))
    (hm : ∀ p, p.Prime → R < p → ∀ a, 0 ≤ unitaryContactMass (k p) (o p) (m p) a)
    (hb : ∀ i n, UnitaryContactBox
      (fun p : ↥(F n) ↦ unitaryContactMass (k p.val) (o p.val) (m p.val)) (f i n) M)
    {original replaced : ι → ℂ}
    (horig : ∀ i, Tendsto (fun n ↦ unitaryContactTest
      (fun p : ↥(F n) ↦ unitaryContactMass (k p.val) (o p.val) (m p.val)) (f i n))
      atTop (𝓝 (original i)))
    (hrepl : ∀ i, Tendsto (fun n ↦ unitaryContactTest
      (fun p : ↥(F n) ↦ unitaryReplacementMass p.val (k p.val)) (f i n))
      atTop (𝓝 (replaced i))) :
    let c := E + (d : ℝ) * (C + D)
    ∀ i, ‖replaced i - original i‖ ≤ M * (Real.exp (c * ∑' p, unitaryContactPower p) *
      (c * ∑' p : {p : ℕ // p.Prime ∧ R < p}, unitaryContactPower p)) := by
  intro c i
  apply le_of_tendsto ((hrepl i).sub (horig i)).norm
  refine Eventually.of_forall fun n ↦ ?_
  have hp (p : ↥(F n)) := hF n p.val p.property
  exact unitary_contact_replacement (T := fun p ↦ T p.val) (hF n)
    (fun p ↦ k p.val) (fun p ↦ o p.val) (fun p ↦ m p.val) (f i n)
    hM hC hD hE (fun p ↦ hd _ (hp p).1 (hp p).2) (fun p ↦ hk _ (hp p).1 (hp p).2)
    (fun p ↦ ho _ (hp p).1 (hp p).2) (fun p ↦ ht _ (hp p).1 (hp p).2)
    (fun p ↦ hm _ (hp p).1 (hp p).2) (hb i n)

/-- A single cutoff suffices for all external parameters when the constants
in the replacement estimate are independent of the cutoff. -/
theorem unitary_contact_replacement_uniform {ι : Type*} {original replaced : ℕ → ι → ℂ}
    {M c : ℝ} (h : ∀ R i, ‖replaced R i - original R i‖ ≤
      M * (Real.exp (c * ∑' p, unitaryContactPower p) *
        (c * ∑' p : {p : ℕ // p.Prime ∧ R < p}, unitaryContactPower p)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ i, ‖replaced R i - original R i‖ < ε := by
  have ht := ((unitary_contact_tail_tendsto.const_mul c).const_mul
    (Real.exp (c * ∑' p, unitaryContactPower p))).const_mul M
  rw [mul_zero, mul_zero, mul_zero] at ht
  exact (ht.eventually (gt_mem_nhds hε)).mono fun R hR i ↦ (h R i).trans_lt hR

end Manin
