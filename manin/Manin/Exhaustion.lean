import Manin.FiniteCancel
import Manin.LowerSets
import Manin.PrimeContacts

/-! §3, Lemma 3.3. Once the geometric sums stabilize below each fixed
center, the restricted product limit agrees with the action on the full
ideal sum. Include the masses of the reference sets outside the truncation. -/

namespace Manin

open Filter Topology
open scoped BoundedContinuousFunction

variable {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
    [PartialOrder W] [IsOrderedAddMonoid W] [MeasurableAdd₂ W]

omit [MeasurableSpace W] [BorelSpace W] [IsOrderedAddMonoid W] [MeasurableAdd₂ W] in
theorem tendsto_regular_action {T : ℕ → ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))} {R : ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))}
    (ht : Tendsto T atTop (𝓝 R)) (hl : ∀ n, RespectsLowerSets (T n))
    {F : ℕ → W →ᵇ ℂ} {D : W →ᵇ ℂ} {t : W}
    (h : ∀ᶠ n in atTop, ∀ s ≤ t, F n s = D s) :
    Tendsto (fun n => T n (F n) t) atTop (𝓝 (R D t)) := by
  have hc : Continuous (fun A : ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ)) => A D t) :=
    BoundedContinuousFunction.continuous_eval_const.comp
      (continuous_id.clm_apply continuous_const)
  refine (hc.continuousAt.tendsto.comp ht).congr' ?_
  filter_upwards [h] with n hn
  exact (hl n _ _ _ hn).symm

theorem tendsto_corrected_action {A : ℕ → ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))} {m : ℕ → ℕ}
    {w : ℕ → ℕ → W} {z : ℕ → ℕ → ℂ} {R : ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))} {c : ℕ → ℂ}
    (ha : ∀ v, HasKernel (A v)) (hl : ∀ v, RespectsLowerSets (A v))
    (hw : ∀ v, ∀ i < m v, 0 ≤ w v i) (hz : ∀ v, ∀ i < m v, ‖z v i‖ < 1)
    (ht : Tendsto (regularProduct (fun v => A v * localTheta
      (fun i => atomShift (w v i) (z v i)) (m v))) atTop (𝓝 R))
    (hc : Tendsto c atTop (𝓝 1)) {F D : W →ᵇ ℂ} {t : W}
    (h : ∀ᶠ n in atTop, ∀ s ≤ t, regularProduct
      (fun v => localInverse (w v) (z v) (m v)) n F s = D s) :
    Tendsto (fun n => c n * regularProduct A n F t) atTop (𝓝 (R D t)) := by
  have hs := tendsto_regular_action ht
    (respectsLowerSets_regularProduct (fun v =>
      respectsLowerSets_comp (hl v) (respectsLowerSets_theta_atoms (z v) (hw v))))
    (F := fun n => regularProduct (fun v => localInverse (w v) (z v) (m v)) n F) h
  have hp := hc.mul hs
  rw [one_mul] at hp
  refine hp.congr' (Eventually.of_forall fun n => ?_)
  exact congrArg (fun T : ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ)) => c n * T F t) (regularProduct_cancel_localInverse w ha hz n)

/-- The grouped mass product and translated limit use the very same
regularization. The cylinder exhaustion here is a separate, pointwise input. -/
theorem translated_limit_of_exhaustion [(atTop : Filter W).IsCountablyGenerated]
    {A : ℕ → ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))} {m : ℕ → ℕ} {w : ℕ → ℕ → W} {z : ℕ → ℕ → ℂ} {c : ℕ → ℂ}
    (ha : ∀ v, HasKernel (A v)) (hl : ∀ v, RespectsLowerSets (A v))
    (hw : ∀ v, ∀ i < m v, 0 ≤ w v i) (hz : ∀ v, ∀ i < m v, ‖z v i‖ < 1)
    (hr : RegularizedLimit (fun v => A v * localTheta
      (fun i => atomShift (w v i) (z v i)) (m v)))
    (hc : Tendsto c atTop (𝓝 1)) {F D : W →ᵇ ℂ} {J : W → ℂ} {a : ℂ}
    (hs : ∀ t, ∀ᶠ n in atTop, ∀ s ≤ t, regularProduct
      (fun v => localInverse (w v) (z v) (m v)) n F s = D s)
    (hj : ∀ t, Tendsto (fun n => c n * regularProduct A n F t) atTop (𝓝 (J t)))
    (hd : Tendsto D atTop (𝓝 a)) :
    ∃ (R : ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))) (b : ℂ), (∀ t, J t = R D t) ∧
      Tendsto (fun n => ∏ v ∈ Finset.range n,
        (A v 1 0 * ∏ i ∈ Finset.range (m v), (1 - z v i))) atTop (𝓝 b) ∧
      Tendsto J atTop (𝓝 (b * a)) := by
  obtain ⟨R,M,μ,_,ht,hp,_,_,he,hb⟩ := hr
  have hJ (t : W) : J t = R D t :=
    tendsto_nhds_unique (hj t) (tendsto_corrected_action ha hl hw hz ht hc (hs t))
  refine ⟨R,R 1 0,hJ,?_,?_⟩
  · simpa only [corrected_mass,he] using hb
  · exact (hp.2 D a hd).congr' (Eventually.of_forall fun t => (hJ t).symm)

end Manin
