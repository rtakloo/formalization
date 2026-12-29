import HilbertWWSpectral

/-! §24, v1 lines 5495–5540. Restrict a pointwise basis expansion
to two possibly different period domains. Real Hecke and test
multipliers make the two orders conjugate. The torus-first mixed
period uses the positive character on the second axis. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Finset
open scoped ComplexConjugate

variable {ι J X : Type} (l : Finset ι) (s : Finset J) (A lam : ι → ℝ)
  (φ : ι → X → ℂ) (B R : J → X → ℂ) (c : ι → J → ℂ) (K : X → X → ℂ)
  (expansion : ∀ x y, K x y = ∑ j ∈ s, R j x * conj (B j y))
  (action : ∀ j ∈ s, ∀ x, R j x =
    ∑ i ∈ l, (↑(A i * lam i):ℂ) * φ i x * conj (c i j))
  (lines : ∀ i ∈ l, ∀ y, φ i y = ∑ j ∈ s, c i j * B j y)

include expansion action lines

theorem ww_packet_hermitian (x y : X) :
    K x y = ∑ i ∈ l, (↑(A i * lam i):ℂ) * (φ i x * conj (φ i y)) ∧
    K y x = conj (K x y) := by
  have h (u v : X) : K u v =
      ∑ i ∈ l, (↑(A i * lam i):ℂ) * (φ i u * conj (φ i v)) := by
    rw [expansion]
    trans ∑ j ∈ s, ∑ i ∈ l, (↑(A i * lam i):ℂ) * φ i u * conj (c i j) * conj (B j v)
    · exact sum_congr rfl fun j hj => by rw [action j hj,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [lines i hi v,map_sum,mul_sum,mul_sum]
    exact sum_congr rfl fun j _ => by rw [map_mul]; ring
  refine ⟨h x y, ?_⟩
  rw [h y x,h x y,map_sum]
  exact sum_congr rfl fun i _ => by
    rw [map_mul,Complex.conj_ofReal,map_mul,starRingEnd_self_apply,mul_comm (φ i y)]

set_option maxHeartbeats 800000 in
theorem ww_packet_mixed_orders {T U : Type} [MeasurableSpace T] [MeasurableSpace U]
    (μ : Measure T) (ν : Measure U) [SFinite μ] [SFinite ν]
    (t : T → X) (w : U → X) (ψ : U → ℂ)
    (ρ : ι → ℂ) (L : ι → ℝ) {Z g e : ℝ} (hz : Z ≠ 0) (hg : g ≠ 0) (he : e ≠ 0)
    (it : ∀ i ∈ l, Integrable (fun x => φ i (t x)) μ)
    (iw : ∀ i ∈ l, Integrable (fun y => conj (ψ y) * φ i (w y)) ν)
    (ht : ∀ i ∈ l, (∫ x, φ i (t x) ∂μ) = ρ i * g * L i)
    (hw : ∀ i ∈ l, (∫ y, conj (ψ y) * φ i (w y) ∂ν) = ρ i * e) :
    let TW := fun z : T × U => ψ z.2 * K (t z.1) (w z.2)
    let WT := fun z : U × T => conj (ψ z.1) * K (w z.1) (t z.2)
    let M := ∑ i ∈ l, mass Z (ρ i) * A i * (lam i * L i)
    Integrable TW (μ.prod ν) ∧ Integrable WT (ν.prod μ) ∧
    (∫ z, TW z ∂μ.prod ν) / (↑(Z*g*e):ℂ) = ↑M ∧
    (∫ z, WT z ∂ν.prod μ) / (↑(Z*g*e):ℂ) = ↑M := by
  intro TW WT M
  have spec := ww_packet_hermitian l s A lam φ B R c K expansion action lines
  let P := fun i x => φ i (t x)
  let W := fun i y => conj (ψ y) * φ i (w y)
  have hi (i : ι) (h : i ∈ l) :
      Integrable (fun z : T × U => P i z.1 * conj (W i z.2)) (μ.prod ν) :=
    (it i h).mul_prod (Complex.conjCLE.toContinuousLinearMap.integrable_comp (iw i h))
  have hk : ∀ᵐ z ∂μ.prod ν, TW z =
      ∑ i ∈ l, (↑(A i * lam i):ℂ) * (P i z.1 * conj (W i z.2)) := by
    refine Filter.Eventually.of_forall fun z => ?_
    unfold TW
    rw [(spec _ _).1,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold P W
    rw [map_mul,starRingEnd_self_apply]
    ring
  have htw : Integrable TW (μ.prod ν) :=
    (integrable_finset_sum l (fun i h => (hi i h).const_mul (↑(A i * lam i):ℂ))).congr
      (hk.mono fun _ h => h.symm)
  have swap : WT = fun z : U × T => conj (TW z.swap) := by
    funext z
    unfold WT TW
    rw [map_mul,(spec (t z.2) (w z.1)).2]
    rfl
  have h := kernel_periods μ ν l A lam L ρ P W TW hz hg he ht hw hi hk
  refine ⟨htw, ?_, h, ?_⟩
  · rw [swap]
    exact Complex.conjCLE.toContinuousLinearMap.integrable_comp htw.swap
  · rw [swap,integral_conj,integral_prod_swap,← Complex.conj_ofReal (Z*g*e),
      ← map_div₀,h,Complex.conj_ofReal]

end QuadraticTwists.Hilbert.Hecke
