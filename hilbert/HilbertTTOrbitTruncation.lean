import HilbertTTOrbitSupport
import HilbertTTInactiveSum

/-! §27, v1 lines 6014–6030, 6124–6146 and 6196–6216.
Fix one system of balanced generators before the blocks. The phase
uses the entire orbital sum, before either truncation. The retained
sum is written without a lattice indicator. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Oscillation FractionalIdeal MeasureTheory
open scoped Classical nonZeroDivisors ENNReal
attribute [local instance] localMeas localBorel localProper
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "a₀" => arch IsTotallyReal.isReal
local notation "d" => Fintype.card (InfinitePlace F)
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
local notation "D" => (Ideal (𝓞 F))⁰
local notation "R" => 𝓞 F
local notation "Reg" => {t : F // t ≠ 0 ∧ t ≠ 1}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 150000

variable (E : Finset (FinitePlace F)) (S : Set (Ideal (𝓞 F))) (μ : Measure ℝˣ)
    (f : LocalTests F) (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ)

def ttRegularE (X : ℝ) (h : V → ℕ) (m : D) : ℂ :=
  ∑' t : Reg, ttOrbitGood X S ν m t * ttOrbitBad E f ν t * ttRegularReal μ h t.val

theorem tt_orbit_phase_sum (X : ℝ) (h : V → ℕ) (m : D) :
    let U := ttRegularE E S μ f ν X h
    (∑' t : Reg, ttOrbitWeighted E X S μ f ν h U m t) =
      Complex.ofReal (‖U m‖ / Real.sqrt (Ideal.absNorm m.val:ℝ)) := by
  intro U
  unfold ttOrbitWeighted
  rw [tsum_mul_left]
  let N := (Ideal.absNorm m.val:ℝ)
  change (↑‖U m‖ / U m) * Complex.ofReal (N^(-(1:ℝ)/2)) * U m = _
  rw [mul_right_comm,neg_div,Real.rpow_neg (by unfold N; positivity),← Real.sqrt_eq_rpow,
    Complex.ofReal_inv,Complex.ofReal_div]
  by_cases hz : U m = 0
  · simp [hz]
  rw [div_mul_cancel₀ _ hz,div_eq_mul_inv]

theorem tt_orbit_trim {ι : Type} (p : ι → Prop) (s : Finset ι) (g : ι → ℂ)
    (z : ℂ) (M N : ℝ) (ht : ‖z - ∑ x ∈ s, g x‖ ≤ M)
    (hi : (∑ x ∈ s.filter p, ‖g x‖) ≤ N) :
    ‖z - ∑ x ∈ s.filter (fun x => ¬p x), g x‖ ≤ M + N := by
  rw [← sum_filter_add_sum_filter_not s p g] at ht
  have he := (norm_sum_le _ _).trans hi
  exact (show z - ∑ x ∈ s.filter (fun x => ¬p x), g x =
    (z - ((∑ x ∈ s.filter p, g x) + ∑ x ∈ s.filter (fun x => ¬p x), g x)) +
      ∑ x ∈ s.filter p, g x by abel) ▸ (norm_add_le _ _).trans (add_le_add ht he)

variable [∀ w, (ν w).IsHaarMeasure] (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    [μ.IsHaarMeasure] (hm : μ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
include mass hm

theorem tt_orbit_truncation (hS : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∈ S ↔ w ∈ E) :
    ∃ (H : Finset (Ideal R)) (B : ℝ) (C : D → Ideal R) (α : D → F) (L : Ideal R),
      1 ≤ B ∧ L ≠ 0 ∧ (∀ c ∈ H, c ≠ 0) ∧ (∀ m, C m ∈ H) ∧
      (∀ m, spanSingleton R⁰ (α m) = (↑(C m * m.val):J)) ∧
      ∀ c ∈ H, ∃ M : ℝ, 0 < M ∧ ∀ b : ℝ, ∃ N : ℝ, 0 < N ∧
      ∀ (T X : ℝ) (h : V → ℕ), 1 ≤ T → (∀ v, 2 ≤ h v) →
      let K := ∏ v, 2*(h v:ℝ)
      let Y := T^(1/(d:ℝ))
      let I := (1:J)/(L:J)
      let Q := {m : D // ttInBlock C c E T X m}
      let U := ttRegularE E S μ f ν X h
      let Z := ∑' m : Q, Complex.ofReal (‖U m.val‖ / Real.sqrt (Ideal.absNorm m.val.val:ℝ))
      T ≤ K^(2/3:ℝ) →
      (∀ m : Q, ∀ v, Y/B ≤ a₀ (α m.val) v ∧ a₀ (α m.val) v ≤ B*Y) ∧
      Summable (fun p : Q × Reg => ‖ttOrbitWeighted E X S μ f ν h (fun _ => 1) p.1.val p.2‖) ∧
      ∃ (r : Finset (F × F)) (A : F → ℂ), (∀ x, ‖A x‖ ≤ 1) ∧
      (∀ m : Q, A (α m.val) = ttDualWeight T m.val (U m.val)) ∧
      (∀ x, x ∈ r ↔ ttOrbitSupport C α c E T X I x ∧ 2^(ttPartitionKey T x).1 ≤ K^6) ∧
      let u := fun x : F × F => A (x.1+x.2) * ttStrataValue E f (fun w => ν w.val) x.1 x.2
      let G := ttRegularWeighted S c μ h T u
      ‖Z - ∑ x ∈ r, G x‖ ≤ M/K ∧
      (∑ x ∈ r.filter (ttBadInactive h K), ‖G x‖) ≤ N*K^(-b) ∧
      ‖Z - ∑ x ∈ r.filter (fun x => ¬ttBadInactive h K x), G x‖ ≤ M/K + N*K^(-b) := by
  obtain ⟨H,B,C,α,L,hB,hL,hH,hC,hg,hdata⟩ := tt_orbit_lattice E f
  refine ⟨H,B,C,α,L,hB,hL,hH,hC,hg,?_⟩
  intro c hc
  have hex (w : FinitePlace F) := (hS w).mp
  obtain ⟨M,hM,hreg⟩ := tt_regular_orbit_block C α c E S μ f ν mass hm L B
    (hH c hc) hL hB hg hex
  refine ⟨M,hM,?_⟩
  intro b
  obtain ⟨N,hN,hbad⟩ := tt_inactive_sum μ hm E f (fun w => ν w.val)
    (fun w => mass w.val) S c L (hH c hc) hL B b hB
  refine ⟨N,hN,?_⟩
  intro T X h ht hh K Y I Q U Z htk
  obtain ⟨ha,hs⟩ := hdata c T X ht
  obtain ⟨r,hr,hu⟩ := hreg T X h ht hh htk ha (hs S ν mass hex)
  obtain ⟨_,_,_,habs,_⟩ := hu (fun _ => 1)
  obtain ⟨A,hA,hd,_,_,_,_,_,htail⟩ := hu U
  refine ⟨fun m => ha m.val m.property,habs,r,A,hA,fun m => hd m.val m.property,hr,?_⟩
  intro u G
  let P := ttOrbitSupport C α c E T X I
  let g := (setOf P).indicator G
  have he (x) (hx : x ∈ r) : g x = G x :=
    Set.indicator_of_mem (show x ∈ setOf P from ((hr x).mp hx).1) G
  have heq : (∑' m : Q, ∑' t : Reg, ttOrbitWeighted E X S μ f ν h U m.val t) = Z :=
    tsum_congr fun m => tt_orbit_phase_sum E S μ f ν X h m.val
  have ht' : ‖Z - ∑ x ∈ r, G x‖ ≤ M/K := by
    rw [← heq,← sum_congr (s₁:=r) (s₂:=r) rfl he]
    exact htail
  have hi : (∑ x ∈ r.filter (ttBadInactive h K), ‖G x‖) ≤ N*K^(-b) := by
    have he' : (∑ x ∈ r.filter (ttBadInactive h K), ‖G x‖) =
        ∑ x ∈ r.filter (ttBadInactive h K), ‖g x‖ :=
      sum_congr rfl fun x hx => congrArg norm (he x (mem_filter.mp hx).1).symm
    rw [he']
    refine hbad T h ht hh htk P ?_ r hr A hA
    rintro x ⟨hz,hy,hz0,hy0,m,hb,hx⟩
    refine ⟨hz,hy,hz0,hy0,?_⟩
    rw [← hx]
    exact ha m hb
  exact ⟨ht',hi,tt_orbit_trim _ r G Z _ _ ht' hi⟩

end QuadraticTwists.Hilbert.Hecke
