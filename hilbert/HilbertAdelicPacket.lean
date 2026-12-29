import HilbertAdelicTest

/-! §25 WW09–10. Derive the two local inputs of local_ww_trace from
pointwise test data, a fixed exceptional modulus and one Haar normalization.
Terms identically zero may occur in the spherical cover. -/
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

def adelicData (μ : Measure A) (n : V → ℕ) (r : Places S K → ℕ)
    (L : Ideal (𝓞 F)) (c : P → ℝ≥0∞) (E : Finset P) (d : P → ℝ)
    (x : Fˣ) (u : A × A → ℂ) : Prop :=
  ∃ (T : Finset P) (a : ∀ w, pairAt w → ℂ),
    E ⊆ T ∧
    u =ᵐ[μ.prod μ] Set.indicator (↑((cylinder T).prod (cylinder T)) : Set (A × A))
      (fun z => finPacket pairAt T a (adeleProj T z).1 * archPacket n (coords x) (adeleProj T z).2) ∧
    (∀ w : P, w ∉ T → w (x:F) = 1) ∧ (∀ q : Places S K, goodPlace q ∈ T) ∧
    (∀ q, sphericalLift (goodPlace q) x (r q) (a (goodPlace q))) ∧
    (∀ w ∈ T \ univ.image (goodPlace (S:=S) (K:=K)),
      AEStronglyMeasurable (a w) (scaledPlane c w) ∧
      ∃ (l : Finset ℕ) (b : ℕ → ℝ) (g : ℕ → pairAt w → ℂ),
        (∀ i ∈ l, 0 ≤ b i) ∧
        (∀ i ∈ l, g i = 0 ∨ (L ≤ w.maximalIdeal.asIdeal ^ i ∧ sphericalLift w x i (g i))) ∧
        (∀ z, ‖a w z‖ ≤ ∑ i ∈ l, b i * ‖g i z‖) ∧
        (∑ i ∈ l, b i * ((i:ℝ)+1)) ≤ if w ∈ E then d w else 1)

set_option maxHeartbeats 2200000 in
theorem adelic_packet {μ : Measure A} [μ.IsAddLeftInvariant] [SFinite μ]
    {n : V → ℕ} {r : Places S K → ℕ} {L : Ideal (𝓞 F)} {c : P → ℝ≥0∞}
    {E : Finset P} {d : P → ℝ} {x : Fˣ} {u : A × A → ℂ}
    (hu : ∀ w ∉ E, c w = 1) (hc : ∀ w, c w ≤ 1) (hp : ∀ w, c w ≠ 0)
    (hm : μ (stdBox F) = ∏ w ∈ E, c w) (hz : ¬ (u =ᵐ[μ.prod μ] fun _ => 0))
    (h : adelicData μ n r L c E d x u) :
    letI : ∀ w : P, MeasureSpace (pairAt w) := planeSpace c
    detSupport L r x ∧ localPacket pairAt (μ.prod μ) n r E d x u := by
  obtain ⟨T,a,he,ha,ht,hq,good,bad⟩ := h
  have hf (w) := ((hc w).trans_lt ENNReal.one_lt_top).ne
  have hn (w : T) : a w.val ≠ 0 := by
    intro hw
    apply hz
    filter_upwards [ha] with z ez
    rw [ez]
    by_cases hs : z ∈ ((cylinder T).prod (cylinder T) : Set (A × A))
    · rw [Set.indicator_of_mem hs,finPacket,prod_eq_zero (mem_univ w) (by rw [hw]; rfl),zero_mul]
    rw [Set.indicator_of_not_mem hs]
  constructor
  · constructor
    · intro q
      have hh := lift_det _ _ _ _ (good q)
      unfold goodPlace at hh
      rw [FinitePlace.maximalIdeal_mk] at hh
      exact hh
    intro v hv
    by_cases hw : FinitePlace.mk v ∈ T
    · have hh : FinitePlace.mk v ∈ T \ univ.image (goodPlace (S:=S) (K:=K)) := by
        refine mem_sdiff.mpr ⟨hw,?_⟩
        rintro h'
        obtain ⟨q,_,eq⟩ := mem_image.mp h'
        exact hv q (FinitePlace.mk_eq_iff.mp eq)
      obtain ⟨_,l,b,g,_,hg,hb,_⟩ := bad _ hh
      have hh' : ∃ i ∈ l, g i ≠ 0 := by
        apply Classical.byContradiction
        intro h0
        push_neg at h0
        apply hn ⟨_,hw⟩
        funext z
        have e := hb z
        rw [sum_eq_zero (fun i hi => by rw [h0 i hi]; simp)] at e
        exact norm_le_zero_iff.mp e
      obtain ⟨i,hi,hi'⟩ := hh'
      obtain ⟨hl,hs⟩ := (hg i hi).resolve_left hi'
      obtain ⟨t,ht',ht1,eq⟩ := lift_det _ _ _ _ hs
      rw [FinitePlace.maximalIdeal_mk] at hl eq
      exact ⟨i,hl,eq ▸ (mul_le_of_le_one_left ((FinitePlace.mk v).val.nonneg (x:F))
        (pow_le_one₀ ht' ht1))⟩
    exact ⟨0,by simp,by rw [ht _ hw]; simp⟩
  · letI : ∀ w : P, MeasureSpace (pairAt w) := planeSpace c
    refine ⟨T,a,_,adeleProj T,(cylinder_open T).measurableSet.prod (cylinder_open T).measurableSet,
      weighted_factor μ c E T he hu hf hp hm,ha,ht,hq,
      fun q => lift_mass _ _ _ _ (good q) c (hc _),?_⟩
    intro w hw
    obtain ⟨hw',l,b,g,hb,hg,hm',hd⟩ := bad w hw
    refine ⟨hw',l,b,g,hb,?_,Filter.Eventually.of_forall hm',hd⟩
    intro i hi
    rcases hg i hi with h0|⟨_,hs⟩
    · rw [h0]
      exact ⟨integrable_zero _ _ _,by simp [massIntegral]; positivity⟩
    exact lift_mass _ _ _ _ hs c (hc _)

end QuadraticTwists.Hilbert.Hecke
