import HilbertSphericalCover
import HilbertAdelicPacket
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

structure FixedTest (w : P) where
  C : Set (Matrix (Fin 2) (Fin 2) (fieldAt w))
  compact : IsCompact C
  invertible : ∀ M ∈ C, M.det ≠ 0
  B : ℝ
  pos : 0 ≤ B

def FixedTest.indices {w : P} (t : FixedTest w) :=
  (spherical_cover w t.C t.compact t.invertible t.B t.pos).choose

def coverIdeal (E : Finset P) (t : ∀ w : P, FixedTest w) :=
  ∏ w ∈ E, ∏ i ∈ (t w).indices, w.maximalIdeal.asIdeal ^ i

omit [IsTotallyReal F] in
theorem cover_positive (E : Finset P) (t : ∀ w : P, FixedTest w) :
    0 < (Ideal.absNorm (coverIdeal E t):ℝ) := by
  have hh : coverIdeal E t ≠ 0 := prod_ne_zero_iff.mpr fun w _ =>
    prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ w.maximalIdeal.ne_bot
  exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hh)

def matrixTest (w : P) (x : Fˣ) (i : ℕ) (a : pairAt w → ℂ) : Prop :=
  AEStronglyMeasurable a (pairHaar w) ∧ (∀ z, ‖a z‖ ≤ shellWeight w i) ∧
  (∀ z, a z ≠ 0 → integralMatrix w (orbitMatrix w x z) i)

def matrixData (μ : Measure A) (n : V → ℕ) (r : Places S K → ℕ)
    (E : Finset P) (t : ∀ w : P, FixedTest w) (x : Fˣ) (u : A × A → ℂ) : Prop :=
  ∃ (T : Finset P) (a : ∀ w, pairAt w → ℂ),
    E ⊆ T ∧
    u =ᵐ[μ.prod μ] Set.indicator (↑((cylinder T).prod (cylinder T)) : Set (A × A))
      (fun z => finPacket pairAt T a (adeleProj T z).1 * archPacket n (coords x) (adeleProj T z).2) ∧
    (∀ w : P, w ∉ T → w (x:F) = 1) ∧ (∀ q : Places S K, goodPlace q ∈ T) ∧
    (∀ q, matrixTest (goodPlace q) x (r q) (a (goodPlace q))) ∧
    (∀ w ∈ T \ univ.image (goodPlace (S:=S) (K:=K)),
      if w ∈ E then AEStronglyMeasurable (a w) (pairHaar w) ∧
        (∀ z, ‖a w z‖ ≤ (t w).B) ∧
        (∀ z, a w z ≠ 0 → ∃ s : fieldAt w, s • orbitMatrix w x z ∈ (t w).C)
      else matrixTest w x 0 (a w))

set_option maxHeartbeats 1800000 in
theorem matrix_packet {μ : Measure A} {n : V → ℕ} {r : Places S K → ℕ}
    {E : Finset P} {t : ∀ w : P, FixedTest w} {x : Fˣ} {u : A × A → ℂ}
    (c : P → ℝ≥0∞) (hz : ¬ (u =ᵐ[μ.prod μ] fun _ => 0))
    (h : matrixData μ n r E t x u) :
    adelicData μ n r (coverIdeal E t) c E
      (fun w => coverCost w (t w).indices (t w).B) x u := by
  obtain ⟨T,a,he,ha,ht,hq,good,bad⟩ := h
  have hn (w : P) (hw : w ∈ T) : a w ≠ 0 := by
    intro h0
    apply hz
    filter_upwards [ha] with z ez
    rw [ez]
    by_cases hs : z ∈ ((cylinder T).prod (cylinder T) : Set (A × A))
    · rw [Set.indicator_of_mem hs,finPacket,prod_eq_zero (mem_univ (⟨w,hw⟩ : T))
        (by dsimp; rw [h0]; rfl),zero_mul]
    rw [Set.indicator_of_not_mem hs]
  refine ⟨T,a,he,ha,ht,hq,fun j => scalar_lift _ _ _ _ (good j).1 (hn _ (hq j))
    (good j).2.1 (good j).2.2,?_⟩
  intro w hw
  have hb := bad w hw
  by_cases ew : w ∈ E
  · rw [if_pos ew] at hb
    refine ⟨hb.1.smul_measure (c w * c w), (t w).indices, fun i => (t w).B / shellWeight w i,
      shellTest w x, fun i _ => div_nonneg (t w).pos (shell_positive w i).le,?_,
      (spherical_cover w _ (t w).compact (t w).invertible _ (t w).pos).choose_spec x _ hb.2.1 hb.2.2,?_⟩
    · intro i hi
      refine (shell_lift w x i).imp_right fun h' => ⟨Ideal.dvd_iff_le.mp ?_,h'⟩
      exact dvd_trans (dvd_prod_of_mem (fun j => w.maximalIdeal.asIdeal ^ j) hi)
        (dvd_prod_of_mem (fun v : P => ∏ j ∈ (t v).indices, v.maximalIdeal.asIdeal ^ j) ew)
    · rw [if_pos ew]; exact le_rfl
  rw [if_neg ew] at hb
  refine ⟨hb.1.smul_measure (c w * c w),{0},fun _ => 1,fun _ => a w,fun _ _ => zero_le_one,?_,
    fun z => by simp,by simp [ew]⟩
  intro i hi
  obtain rfl := mem_singleton.mp hi
  exact Or.inr ⟨by simp, scalar_lift _ _ _ _ hb.1 (hn w (mem_sdiff.mp hw).1) hb.2.1 hb.2.2⟩

end QuadraticTwists.Hilbert.Hecke
