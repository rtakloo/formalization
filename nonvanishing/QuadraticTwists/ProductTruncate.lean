import QuadraticTwists.ProductBoxes
import QuadraticTwists.ProductReduction

/-! # Arbitrary power saving for the two separate dyadic cutoffs -/
noncomputable section
namespace QuadraticTwists.Arithmetic.ProductTail
open Sieve Real Finset DoublePoisson Poisson TraceError
open scoped Classical

variable (P : Pair) (u v : ℕ) (ξ : ℝ)

def modes (k : ℕ) (b : ℤ × ℤ) :=
  ProductPeriod.wave (Gauss.data P.D₁) (Gauss.data P.D₂) v (k+1)
    (cut Dyadic.partition (Kernel.F (left P) (Joint.second P) u v (k+1)) b)

def finite :=
  ∑ k ∈ levels (left P) (Joint.second P) v ξ,
    ∑ b ∈ grid (left P) (Joint.second P) v ξ k, ∑' z, modes P u v k b z

theorem mode_sum (A : Formula) (hlt : P.D₂.q < P.D₁.q)
    (hu : 0 < u) (hv : 0 < v) (k : ℕ) (b : ℤ × ℤ) :
    HasSum (modes P u v k b) (∑' z, MixedTrace.wave P Dyadic.partition u v k b z) := by
  have h := packet_sum (c := k+1) Dyadic.partition (left P) (Joint.second P) A
    (MixedTrace.firstPeriod P) (MixedTrace.secondPeriod P) hu hv b
  rw [mixed_zero additive _ _ _ hlt,zero_mul,sub_zero] at h
  exact h.tsum_eq.symm ▸ ProductPeriod.wave_sum (c := k+1) (MixedTrace.firstPeriod P)
    (MixedTrace.secondPeriod P) Dyadic.partition (left P) (Joint.second P) A hu hv b hlt

theorem reduction (A : Formula) (hlt : P.D₂.q < P.D₁.q) (hu : 0 < u)
    (h : Range (left P) (Joint.second P) v ξ)
    (hs : Summable (lost (left P) (Joint.second P) (MixedTrace.firstPeriod P)
      (MixedTrace.secondPeriod P) u v (grid (left P) (Joint.second P) v ξ))) :
    ‖MixedTrace.separate P Dyadic.partition u v - finite P u v ξ‖ ≤
      ∑' k, ‖lost (left P) (Joint.second P) (MixedTrace.firstPeriod P)
        (MixedTrace.secondPeriod P) u v (grid (left P) (Joint.second P) v ξ) k‖ := by
  let f := fun k => ∑ b ∈ grid (left P) (Joint.second P) v ξ k, ∑' z, modes P u v k b z
  have hf : HasSum f (finite P u v ξ) := by
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    simp [f,empty_outside h hk]
  rw [MixedTrace.separate_eq P Dyadic.partition A hlt hu h.hv]
  have heq : MixedTrace.waves P Dyadic.partition u v =
      (∑' k, lost (left P) (Joint.second P) (MixedTrace.firstPeriod P)
        (MixedTrace.secondPeriod P) u v (grid (left P) (Joint.second P) v ξ) k) + finite P u v ξ := by
    refine (hs.hasSum.add hf).congr_fun ?_ |>.tsum_eq
    intro k
    simp only [f,(mode_sum P u v A hlt hu h.hv k _).tsum_eq,
      MixedTrace.wave,MixedTrace.packetSum,lost,sub_add_cancel]
  rw [heq,add_sub_cancel_right]
  exact norm_tsum_le_tsum_norm hs.norm

theorem truncate (A : Formula) (H : MellinBounds.Inputs) {ξ R : ℝ}
    (hξ : 0 < ξ) (hx : ξ ≤ 1/20) (hr : 0 < R) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ P : Pair, K₀ ≤ K (left P) → P.D₂.q < P.D₁.q →
      ∀ u v : ℕ, 0 < u → 0 < v → (P.D₁.q:ℝ)*P.D₂.q*v ≤ K (left P) →
      ‖MixedTrace.separate P Dyadic.partition u v - finite P u v ξ‖ ≤ C * K (left P)^(-R) := by
  obtain ⟨C,K₀,hC,h⟩ := two_uniform H (half_pos hξ) hr
  refine ⟨2*C,max K₀ 6,by positivity,?_⟩
  intro P hk hlt u v hu hv hq
  have hg : Range (left P) (Joint.second P) v ξ := ⟨rfl,hv,hq,hx⟩
  obtain ⟨ht,ht',hv'⟩ := sizes hg
  let S := grid (left P) (Joint.second P) v ξ
  have hb := h (left P) (Joint.second P) (max_le_iff.mp hk).1 rfl u v hu hv hv'
    (K (left P)^2) ht ht' le_rfl (omitW S) (guard hg)
    (fun k => remainder_measurable Dyadic.partition (S k))
  have ha := MixedTrace.original_absolute P H (max_le_iff.mp hk).2 hu hv
  have hs := apply_bound (left P) (Joint.second P) A H (MixedTrace.firstPeriod P)
    (MixedTrace.secondPeriod P) hu hv S ha hb.1.1 hb.1.2 hb.2.1 hb.2.2
  exact (reduction P u v ξ A hlt hu hg hs.1).trans hs.2

end QuadraticTwists.Arithmetic.ProductTail
