import Manin.StageBase

/-! Proposition 6.1, Step 1. The induction runs from a transitive action
to the trivial action. The approximation by invariant functions and
nontrivial central characters is an explicit closed-span hypothesis. -/

namespace Manin

open MeasureTheory Filter Topology

variable {ι J D X : Type*} {Y : ι → Type*}
    [∀ v, TopologicalSpace (Y v)] [∀ v, MeasurableSpace (Y v)]
    [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace D]
    (m : ∀ v, Measure (Y v)) [∀ v, IsProbabilityMeasure (m v)]
    {π : Measure X} [IsProbabilityMeasure π] {x : D → X} {y : D → (∀ v, Y v)}
    {ν : J → Measure D} [∀ i, IsFiniteMeasure (ν i)] {l : Filter J} {c : ℝ}

/-- The continuous quotient tests fixed at a given stage. -/
noncomputable def stageInvariant {G : Type*} (R : G → X → X) : Set C(X, ℂ) :=
  {K | ∀ g w, K (R g w) = K w}

variable [CompactSpace X] [OpensMeasurableSpace X] [∀ v, CompactSpace (Y v)]
    [OpensMeasurableSpace (∀ v, Y v)]

/-- The places in the test remain fixed during the approximation on X. -/
theorem lower_stage_succ {G G' : Type*} {R : G → X → X} {R' : G' → X → X}
    {T : Set C(X, ℂ)} (hx : Measurable x) (hy : Measurable y)
    (ht : LowerStageTests m π x y ν l c R)
    (hspan : stageInvariant R' ⊆ closure (Submodule.span ℂ (stageInvariant R ∪ T) : Set C(X, ℂ)))
    (htests : ∀ K ∈ T, ∀ (h : (∀ v, Y v) → ℂ) (B : Finset ι),
      Continuous h → DependsOn h (↑B : Set ι) →
      Tendsto (fun i => ∫ d, K (x d) * h (y d) ∂ν i) l
        (𝓝 ((c : ℂ) * (∫ w, K w ∂π) * (∫ a, h a ∂Measure.infinitePi m)))) :
    LowerStageTests m π x y ν l c R' := by
  intro K h B hK hinv hh hdep
  have hmem : (⟨K,hK⟩ : C(X, ℂ)) ∈ stageInvariant R' := hinv
  refine stage_quotient_closure m hx hy (tendsto_mass_of_lower_stage m ht) hh ?_ (hspan hmem)
  intro F hF
  rcases hF with hF | hF
  · exact ht F h B F.continuous hF hh hdep
  · exact htests F hF h B hh hdep

variable {H : ℕ → Type*} (R : ∀ n, H n → X → X) (T : ℕ → Set C(X, ℂ)) {d : ℕ}
    (hx : Measurable x) (hy : Measurable y) (hs : ScalarStageTests m y ν l c)
    (htrans : ∀ w z, ∃ g, R 0 g w = z)
    (hspan : ∀ n < d, stageInvariant (R (n + 1)) ⊆
      closure (Submodule.span ℂ (stageInvariant (R n) ∪ T n) : Set C(X, ℂ)))
    (hstep : ∀ n < d, LowerStageTests m π x y ν l c (R n) →
      ∀ K ∈ T n, ∀ (h : (∀ v, Y v) → ℂ) (B : Finset ι), Continuous h →
      DependsOn h (↑B : Set ι) →
      Tendsto (fun i => ∫ u, K (x u) * h (y u) ∂ν i) l
        (𝓝 ((c : ℂ) * (∫ w, K w ∂π) * (∫ a, h a ∂Measure.infinitePi m))))

include hx hy hs htrans hspan hstep

/-- The lower-stage result is passed to the remaining tests at that stage,
before their span is used to prove the next stage. -/
theorem lower_stage_induction : LowerStageTests m π x y ν l c (R d) := by
  induction d with
  | zero => exact lower_stage_of_scalar m htrans hs
  | succ n ih =>
    have ht := ih (fun k hk => hspan k (Nat.lt_succ_of_lt hk))
      (fun k hk => hstep k (Nat.lt_succ_of_lt hk))
    exact lower_stage_succ m hx hy ht (hspan n (Nat.lt_succ_self n))
      (hstep n (Nat.lt_succ_self n) ht)

/-- At the last stage all continuous quotient tests are invariant. Density
in the second argument then removes the finite-coordinate restriction. -/
theorem averaging_of_stage_induction [∀ v, T2Space (Y v)]
    (hlast : ∀ g w, R d g w = w) {K : X → ℂ} {h : (∀ v, Y v) → ℂ}
    (hK : Continuous K) (hh : Continuous h) :
    Tendsto (fun i => ∫ u, K (x u) * h (y u) ∂ν i) l
      (𝓝 ((c : ℂ) * (∫ w, K w ∂π) * (∫ a, h a ∂Measure.infinitePi m))) := by
  have ht := lower_stage_induction m R T hx hy hs htrans hspan hstep
  exact lower_stage_all_continuous m hx hy ht hK (fun g w => congrArg K (hlast g w)) hh

end Manin
