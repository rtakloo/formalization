import Manin.BigHeightProduct
import Manin.BigHaarPrefix
import Manin.BigDensityMap
import Manin.BigLogAngular

/-! Proposition 11.1. Replace the tilted pushforward by the raw
Haar decomposition, translation invariance in each finite block, and
a single normalization on the product of the integral subgroups. -/
namespace Manin
open MeasureTheory Set Filter

variable {J : Type*} [Fintype J] [Nonempty J] (ℓ κ : J → ℝ)
    {X : ℕ → Type*} [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)]
    [∀ i, IsTopologicalGroup (X i)] [∀ i, SecondCountableTopology (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {R : ∀ i, Set (X i)} {m : Measure ↥(restrictedSpace R)}
    {A : Type*} [Fintype A] {Z : A → Type*} [∀ j, MeasurableSpace (Z j)]
    {Y : Type*} [MeasurableSpace Y]

theorem big_local_power_meas : Measurable (bigLocalPower ℓ κ) := by
  simp_rw [show bigLocalPower ℓ κ = fun x => Real.exp (-bigA ℓ κ * ∑ j, ℓ j * x j)
    from funext (big_local_power_exp ℓ κ)]
  exact (measurable_const.mul (Finset.measurable_sum _ fun j _ =>
    measurable_const.mul (measurable_pi_apply j))).exp

theorem big_raw_tilt (dg : ∀ i, Measure (X i)) [∀ i, (dg i).IsMulLeftInvariant]
    (ho : ∀ i, IsOpen (R i)) (hm : ∀ i, dg i (R i) = 1)
    (hi : ∀ n g, m.map (bigInitialMul R n g) = m) (hbox : m (bigStage R 0) = 1)
    {u : ∀ i, X i → J → ℝ} (hu : ∀ i, Measurable (u i))
    (h0 : ∀ i, ∀ x ∈ R i, u i x = 0)
    (hw : ∀ i, Integrable (fun x => bigLocalPower ℓ κ (u i x)) (dg i))
    {μ : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasure (μ i)]
    (he : ∀ i, μ i = bumpMeasure (dg i) (fun x => bigLocalPower ℓ κ (u i x)))
    (hp : ∀ i, μ i (R i) ≠ 0) (hs : Summable fun i => ‖(μ i).real (R i) - 1‖)
    (dz : ∀ j, Measure (Z j)) [∀ j, SigmaFinite (dz j)]
    {v : ∀ j, Z j → J → ℝ} (hv : ∀ j, Measurable (v j))
    (hvi : ∀ j, Integrable (fun x => bigLocalPower ℓ κ (v j x)) (dz j))
    {ν : ∀ j, Measure (Z j)}
    (hν : ∀ j, ν j = bumpMeasure (dz j) (fun x => bigLocalPower ℓ κ (v j x)))
    {p : ↥(restrictedSpace R) × (∀ j, Z j) → Y} {dy : Measure Y} {H : Y → ℝ}
    (hπ : Measurable p) (hy : dy = (m.prod (Measure.pi dz)).map p) (hH : Measurable H)
    {w : Y → J → ℝ} (hh : ∀ y, Real.log (H y) = ∑ j, ℓ j * w y j)
    (hprod : ∀ x, w (p x) = (∑' i, u i (x.1.val i)) + ∑ j, v j (x.2 j)) :
    bigTilt dy H (bigA ℓ κ) =
      ((restrictedMeasure hp (fun i => (ho i).measurableSet) hs).prod (Measure.pi ν)).map p := by
  letI : ∀ i, SigmaFinite (dg i) := fun i => big_haar_box_sigmaFinite (dg i) (ho i)
    ((hm i).trans_ne one_ne_zero) ((hm i).trans_ne ENNReal.one_ne_top)
  have hn (x : J → ℝ) : 0 ≤ bigLocalPower ℓ κ x :=
    by rw [big_local_power_exp]; exact (Real.exp_pos _).le
  have hone (i) (x) (hx : x ∈ R i) : bigLocalPower ℓ κ (u i x) = 1 := by
    simp [big_local_power_exp,h0 i x hx]
  have hunit (i) : μ i (R i) = 1 := by
    rw [he,bumpMeasure,withDensity_apply _ (ho i).measurableSet]
    have ha : ∀ᵐ x ∂(dg i).restrict (R i), ENNReal.ofReal (bigLocalPower ℓ κ (u i x)) = 1 :=
      (ae_restrict_mem (ho i).measurableSet).mono fun x hx => by rw [hone i x hx,ENNReal.ofReal_one]
    rw [lintegral_congr_ae ha,setLIntegral_const,hm,one_mul]
  refine big_density_map dg (fun i x => bigLocalPower ℓ κ (u i x))
    (fun i => (big_local_power_meas ℓ κ).comp (hu i)) (fun _ _ => hn _) hw
    (fun i => (ho i).measurableSet) hone (big_haar_prefix dg ho hm hi hbox) he hunit hp hs
    dz (fun j x => bigLocalPower ℓ κ (v j x)) (fun j => (big_local_power_meas ℓ κ).comp (hv j))
    (fun _ _ => hn _) hvi hν hπ hy (measurable_const.mul hH.log).exp (fun x => ?_)
  dsimp only
  rw [hh,← big_local_power_exp,hprod,big_power_product ℓ κ v h0]

end Manin
