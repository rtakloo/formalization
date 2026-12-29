import HilbertMixedTraceExact
import HilbertDifferentDiscriminant
import HilbertMaskBalls
import HilbertMellinNorm

/-! §§24–25, v1 lines 5405–5414 and 5669–5694. Construct a finite
inverse-different idèle before choosing local representation data.
The idèle used in the mixed integral satisfies the same normalization. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "A" => AdeleRing (𝓞 F) F
local notation "𝔇" => differentIdeal ℤ (𝓞 F)
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

theorem mixed_inverse_power_unit (w : P) (n : ℕ) :
    ∃ u : (fieldAt w)ˣ, ‖u.val‖ = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)^n := by
  obtain ⟨a,ha⟩ := w.maximalIdeal.intValuation_exists_uniformizer
  have hn : w (a:F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := by
    rw [← FinitePlace.norm_embedding_eq,FinitePlace.norm_def_int,ha]
    simp [WithZeroMulInt.toNNReal_neg_apply]
  let z := (FinitePlace.embedding w.maximalIdeal (a:F))⁻¹ ^ n
  have hz : ‖z‖ = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)^n := by
    unfold z
    rw [norm_pow,norm_inv,FinitePlace.norm_embedding_eq,hn,inv_inv]
  have hq : 1 < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  exact ⟨Units.mk0 z (norm_pos_iff.mp (hz.symm ▸ pow_pos (zero_lt_one.trans hq) n)),hz⟩

variable [IsTotallyReal F]

theorem mixed_different_normalization (Δ : Aˣ)
    (ha : ∀ j : V, realAxisCoord j Δ.val = 1)
    (hn : ∀ w : P, ‖finiteAxisCoord w Δ.val‖ =
      (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)^localExponent 𝔇 w) :
    mellinNorm Δ = absDiscWW F ∧
      ∀ w : P, BallConductor (F:=F) w (fun x => mixedTraceChar w (finiteAxisCoord w Δ.val * x)) 0 := by
  refine ⟨?_,fun w => normalized_conductor w (mixed_trace_exact w) _ (hn w)⟩
  obtain ⟨E,hE,_⟩ := ideal_places (trace_different_nonzero F)
  have hs : Function.mulSupport (fun w : P => ‖finiteAxisCoord w Δ.val‖) ⊆ (E : Set P) := by
    intro w hw
    by_contra h
    exact hw (by change ‖finiteAxisCoord w Δ.val‖ = 1; rw [hn,hE w h,pow_zero])
  rw [mellinNorm,finprod_eq_prod_of_mulSupport_subset _ hs]
  simp only [ha,norm_one,prod_const_one,one_mul,hn]
  exact exceptional_norm E hE (different_norm_discriminant F)

theorem mixed_different_idele (F : Type) [Field F] [NumberField F] [IsTotallyReal F] :
    ∃ Δ : (AdeleRing (𝓞 F) F)ˣ,
      (∀ j : InfinitePlace F, realAxisCoord j Δ.val = 1) ∧
      (∀ w : FinitePlace F, localExponent (differentIdeal ℤ (𝓞 F)) w = 0 →
        finiteAxisCoord w Δ.val = 1) ∧
      (∀ w : FinitePlace F, ‖finiteAxisCoord w Δ.val‖ =
        (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)^localExponent (differentIdeal ℤ (𝓞 F)) w) ∧
      mellinNorm Δ = absDiscWW F ∧
      ∀ w : FinitePlace F, BallConductor (F:=F) w
        (fun x => mixedTraceChar w (finiteAxisCoord w Δ.val * x)) 0 := by
  let d := localExponent (differentIdeal ℤ (𝓞 F))
  obtain ⟨E,hE,_⟩ := ideal_places (trace_different_nonzero F)
  let T := E.filter (fun w => d w ≠ 0)
  choose y hy using fun w : T => mixed_inverse_power_unit w.val (d w.val)
  obtain ⟨a,ha,ea⟩ := mixed_finite_lift T y
  let z : AdeleRing (𝓞 F) F := (1,a.val)
  let u : AdeleRing (𝓞 F) F := (1,(a⁻¹).val)
  have hz : z*u = 1 := Prod.ext (one_mul _) a.val_inv
  let Δ : (AdeleRing (𝓞 F) F)ˣ := ⟨z,u,hz,by rw [mul_comm,hz]⟩
  have hi (j : InfinitePlace F) : realAxisCoord j Δ.val = 1 := map_one (archCoord j)
  have ho (w : FinitePlace F) (hw : d w = 0) : finiteAxisCoord w Δ.val = 1 := by
    apply ha w.maximalIdeal
    simp [T,hw]
  have hn (w : FinitePlace F) : ‖finiteAxisCoord w Δ.val‖ =
      (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)^d w := by
    by_cases hw : d w = 0
    · rw [ho w hw,norm_one,hw,pow_zero]
    have ht : w ∈ T := mem_filter.mpr ⟨Classical.byContradiction fun h => hw (hE w h),hw⟩
    exact (congrArg norm (ea ⟨w,ht⟩)).trans (hy ⟨w,ht⟩)
  exact ⟨Δ,hi,ho,hn,mixed_different_normalization Δ hi hn⟩

theorem mixed_domain_delta_normalized (E : Finset P)
    (L : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent 𝔇 w))
    (cover : ∀ w : P, w.maximalIdeal.asIdeal ∣ 𝔇 → w ∈ E) :
    let Δ := mixedDomainDelta E mixedTraceChar L
    mellinNorm Δ = absDiscWW F ∧
    (∀ w : P, BallConductor (F:=F) w (fun x => mixedTraceChar w (finiteAxisCoord w Δ.val * x)) 0) ∧
    ∀ w (hw : w ∈ E) x, (L w hw).ψ x = mixedTraceChar w (finiteAxisCoord w Δ.val * x) := by
  intro Δ
  have h := (mixed_delta_exists E mixedTraceChar L).choose_spec
  have hf (w : P) : finiteAxisCoord w Δ.val = finiteDelta E mixedTraceChar L w := h.1 w
  have hn := mixed_different_normalization Δ h.2 (fun w =>
    (congrArg norm (hf w)).trans (finiteDelta_norm E mixedTraceChar L (different_cover E cover) w))
  refine ⟨hn.1,hn.2,?_⟩
  intro w hw x
  rw [hf,finiteDelta,dif_pos hw]
  exact (L w hw).hψ x

end QuadraticTwists.Hilbert.Hecke
