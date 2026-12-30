import Manin.AtomicShift
import Manin.LocalCancel
import Manin.RegularProduct

/-! Lemma 3.3, Step 2. Nonnegative shifts at a center t only use
values below t. This dependence persists in operator norm limits. -/

namespace Manin

open Filter Topology MeasureTheory
open scoped BoundedContinuousFunction

variable {W : Type*} [NormedAddCommGroup W]

section
variable [Preorder W]

/-- Equality of tests on the lower set of a center suffices for equality
of the operator values at that center. -/
def RespectsLowerSets (A : ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))) : Prop :=
  ∀ (F G : W →ᵇ ℂ) (t : W), (∀ s, s ≤ t → F s = G s) → A F t = A G t

theorem respectsLowerSets_id (W : Type*) [NormedAddCommGroup W] [Preorder W] :
    RespectsLowerSets (ContinuousLinearMap.id ℂ (W →ᵇ ℂ)) :=
  fun _ _ t h => h t le_rfl

theorem respectsLowerSets_sub {A B : ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))} (hA : RespectsLowerSets A) (hB : RespectsLowerSets B) :
    RespectsLowerSets (A - B) :=
  fun F G t h => congrArg₂ (· - ·) (hA F G t h) (hB F G t h)

theorem respectsLowerSets_comp {A B : ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))} (hA : RespectsLowerSets A) (hB : RespectsLowerSets B) :
    RespectsLowerSets (A.comp B) := by
  intro F G t h
  exact hA (B F) (B G) t fun s hs => hB F G s fun r hr => h r (hr.trans hs)

theorem respectsLowerSets_theta {T : ℕ → ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))} {m : ℕ}
    (hT : ∀ i < m, RespectsLowerSets (T i)) : RespectsLowerSets (localTheta T m) := by
  induction m with
  | zero => exact respectsLowerSets_id W
  | succ m ih =>
    rw [localTheta]
    exact respectsLowerSets_comp
      (respectsLowerSets_sub (respectsLowerSets_id W) (hT m m.lt_succ_self))
      (ih fun i hi => hT i (Nat.lt_succ_of_lt hi))

theorem respectsLowerSets_regularProduct {A : ℕ → ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))} (hA : ∀ i, RespectsLowerSets (A i))
    (n : ℕ) : RespectsLowerSets (regularProduct A n) := by
  induction n with
  | zero => exact respectsLowerSets_id W
  | succ n ih => exact respectsLowerSets_comp ih (hA n)

/-- The defining equalities are closed in the operator norm topology. -/
theorem isClosed_respectsLowerSets (W : Type*) [NormedAddCommGroup W] [Preorder W] :
    IsClosed {A : (W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ) | RespectsLowerSets A} := by
  apply closure_subset_iff_isClosed.mp
  intro A hA F G t h
  have hc (f : W →ᵇ ℂ) : Continuous (fun B : (W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ) => B f t) :=
    BoundedContinuousFunction.continuous_eval_const.comp
      (show Continuous (fun B : (W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ) => B f) from
        continuous_id.clm_apply continuous_const)
  refine closure_minimal ?_ (isClosed_eq (hc F) (hc G)) hA
  exact fun B hB => hB F G t h

theorem respectsLowerSets_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {A : ι → ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))} {B : ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))} (hA : ∀ i, RespectsLowerSets (A i))
    (hlim : Tendsto A l (𝓝 B)) : RespectsLowerSets B :=
  (isClosed_respectsLowerSets W).mem_of_tendsto hlim (Eventually.of_forall hA)

end

variable [PartialOrder W] [IsOrderedAddMonoid W] [MeasurableSpace W] [BorelSpace W]

/-- No sign restriction on the complex weights is needed. -/
theorem respectsLowerSets_boxOperator {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {u : Y → W} {χ : Y → ℂ} (hu : Measurable u) (hχ : Integrable χ μ)
    (hn : ∀ᵐ y ∂μ, 0 ≤ u y) : RespectsLowerSets (boxOperator hu hχ) := by
  intro F G t h
  rw [boxOperator_apply, boxOperator_apply]
  apply integral_congr_ae
  filter_upwards [hn] with y hy
  rw [h _ (sub_le_self t hy)]

theorem respectsLowerSets_atomShift {w : W} (hw : 0 ≤ w) (z : ℂ) :
    RespectsLowerSets (atomShift w z) := by
  intro F G t h
  rw [atomShift_apply, atomShift_apply, h _ (sub_le_self t hw)]

theorem respectsLowerSets_theta_atoms {w : ℕ → W} {m : ℕ} (z : ℕ → ℂ)
    (hw : ∀ i < m, 0 ≤ w i) :
    RespectsLowerSets (localTheta (fun i => atomShift (w i) (z i)) m) :=
  respectsLowerSets_theta fun i hi => respectsLowerSets_atomShift (hw i hi) (z i)

end Manin
