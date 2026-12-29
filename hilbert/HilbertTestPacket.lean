import HilbertProjectiveMatrix
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Real Finset
open scoped Classical ENNReal
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
attribute [local instance] adelicMeas adelicBorel localMeas localBorel localProper hHaar pairSigma pairInv
variable {S : Set (Ideal (𝓞 F))} {K : ℝ}

omit [IsTotallyReal F] in
theorem phased_shell (w : P) (x : Fˣ) (i : ℕ) (χ : pairAt w → ℂ)
    (hχ : Continuous χ) (hn : ∀ z, ‖χ z‖ = 1) :
    matrixTest w x i (fun z => χ z * shellTest w x i z) := by
  have ho : Continuous (orbitMatrix w x) := by
    apply continuous_matrix
    intro j k
    fin_cases j <;> fin_cases k <;> simp [orbitMatrix,cell] <;> fun_prop
  refine ⟨hχ.aestronglyMeasurable.mul (aestronglyMeasurable_const.indicator
    ((matrix_locus_open w i).preimage ho).measurableSet),?_,?_⟩
  · intro z
    rw [norm_mul,hn,one_mul,shellTest]
    unfold Set.indicator; split_ifs <;> simp [abs_of_pos (shell_positive w i),(shell_positive w i).le]
  intro z hz
  by_contra h
  exact hz (by simp [shellTest,h])

structure LocalTests (F : Type) [Field F] [NumberField F] where
  test : ∀ w : FinitePlace F, ProjectiveAt w → ℂ
  cont : ∀ w, Continuous (test w)
  compact : ∀ w, HasCompactSupport (test w)

def LocalTests.fixed (t : LocalTests F) (w : P) :=
  (projective_orbit w (t.test w) (t.cont w) (t.compact w)).choose

def testPacket (μ : Measure A) (n : V → ℕ) (r : Places S K → ℕ)
    (E : Finset P) (t : LocalTests F) (x : Fˣ) (u : A × A → ℂ) : Prop :=
  ∃ (T : Finset P) (χ a : ∀ w, pairAt w → ℂ),
    E ⊆ T ∧
    u =ᵐ[μ.prod μ] Set.indicator (↑((cylinder T).prod (cylinder T)) : Set (A × A))
      (fun z => finPacket pairAt T a (adeleProj T z).1 * archPacket n (coords x) (adeleProj T z).2) ∧
    (∀ w : P, w ∉ T → w (x:F) = 1) ∧ (∀ q : Places S K, goodPlace q ∈ T) ∧
    (∀ w ∈ T, Continuous (χ w) ∧ ∀ z, ‖χ w z‖ = 1) ∧
    (∀ q, a (goodPlace q) = fun z => χ (goodPlace q) z * shellTest (goodPlace q) x (r q) z) ∧
    (∀ w ∈ T \ univ.image (goodPlace (S:=S) (K:=K)),
      a w = if w ∈ E then fun z => χ w z * t.test w (projAt w (openRep w x z))
        else fun z => χ w z * shellTest w x 0 z)

theorem test_packet {μ : Measure A} {n : V → ℕ} {r : Places S K → ℕ}
    {E : Finset P} {t : LocalTests F} {x : Fˣ} {u : A × A → ℂ}
    (h : testPacket μ n r E t x u) : matrixData μ n r E t.fixed x u := by
  obtain ⟨T,χ,a,he,hu,ht,hq,hχ,hg,hb⟩ := h
  refine ⟨T,a,he,hu,ht,hq,?_,?_⟩
  · intro q
    rw [hg q]
    exact phased_shell _ _ _ _ (hχ _ (hq q)).1 (hχ _ (hq q)).2
  intro w hw
  obtain ⟨hc,hn⟩ := hχ w (mem_sdiff.mp hw).1
  rw [hb w hw]
  by_cases e : w ∈ E
  · rw [if_pos e,if_pos e]
    exact (projective_orbit w (t.test w) (t.cont w) (t.compact w)).choose_spec x _ hc hn
  rw [if_neg e,if_neg e]
  exact phased_shell _ _ _ _ hc hn

end QuadraticTwists.Hilbert.Hecke
