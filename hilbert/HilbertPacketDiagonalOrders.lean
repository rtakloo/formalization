import HilbertWWPacketCompatibility

/-! §24 (kernel and divisions). A diagonal restriction with an arbitrary
phase gives a square of the corresponding real coefficient. Both
diagonals and both mixed orders use a single finite basis expansion. -/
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

set_option maxHeartbeats 800000 in
theorem packet_diagonal_order {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
    (p : Y → X) (u : Y → ℂ) (ρ : ι → ℂ) (D : ι → ℝ)
    {Z d : ℝ} (hz : Z ≠ 0) (hd : d ≠ 0)
    (hi : ∀ i ∈ l, Integrable (fun x => u x * φ i (p x)) μ)
    (hp : ∀ i ∈ l, (∫ x, u x * φ i (p x) ∂μ) = ρ i * d * D i) :
    let H := fun z : Y × Y => u z.1 * conj (u z.2) * K (p z.1) (p z.2)
    Integrable H (μ.prod μ) ∧
    (∫ z, H z ∂μ.prod μ) / (↑(Z*d^2):ℂ) =
      ↑(∑ i ∈ l, mass Z (ρ i) * A i * (lam i * D i ^ 2)) := by
  intro H
  let P := fun i x => u x * φ i (p x)
  have hl (i : ι) (h : i ∈ l) :
      Integrable (fun z : Y × Y => P i z.1 * conj (P i z.2)) (μ.prod μ) :=
    line_integrability (hi i h)
  have hk : ∀ᵐ z ∂μ.prod μ, H z =
      ∑ i ∈ l, (↑(A i * lam i):ℂ) * (P i z.1 * conj (P i z.2)) := by
    refine Filter.Eventually.of_forall fun z => ?_
    unfold H
    rw [(ww_packet_hermitian l s A lam φ B R c K expansion action lines _ _).1,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold P
    rw [map_mul]
    ring
  refine ⟨(integrable_finset_sum l (fun i h => (hl i h).const_mul (↑(A i * lam i):ℂ))).congr
      (hk.mono fun _ h => h.symm), ?_⟩
  let r := fun i => ρ i * (D i : ℂ)
  have h (i : ι) (hi : i ∈ l) : (∫ x, P i x ∂μ) = r i * d := by
    unfold P r
    rw [hp i hi]
    ring
  rw [pow_two,← mul_assoc,kernel_periods μ μ l A lam (fun _ => 1) r P P H hz hd hd
    (fun i hi => by simp only [h i hi,Complex.ofReal_one,mul_one]) h hl hk]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  unfold mass r
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

set_option maxHeartbeats 800000 in
theorem packet_four_orders {T U : Type} [MeasurableSpace T] [MeasurableSpace U]
    (μ : Measure T) (ν : Measure U) [SFinite μ] [SFinite ν]
    (t : T → X) (w : U → X) (ψ : U → ℂ)
    (ρ : ι → ℂ) (L : ι → ℝ) {Z g e : ℝ} (hz : Z ≠ 0) (hg : g ≠ 0) (he : e ≠ 0)
    (it : ∀ i ∈ l, Integrable (fun x => φ i (t x)) μ)
    (iw : ∀ i ∈ l, Integrable (fun y => conj (ψ y) * φ i (w y)) ν)
    (ht : ∀ i ∈ l, (∫ x, φ i (t x) ∂μ) = ρ i * g * L i)
    (hw : ∀ i ∈ l, (∫ y, conj (ψ y) * φ i (w y) ∂ν) = ρ i * e) :
    let WW := fun z : U × U => conj (ψ z.1) * ψ z.2 * K (w z.1) (w z.2)
    let TT := fun z : T × T => K (t z.1) (t z.2)
    let TW := fun z : T × U => ψ z.2 * K (t z.1) (w z.2)
    let WT := fun z : U × T => conj (ψ z.1) * K (w z.1) (t z.2)
    let M := ∑ i ∈ l, mass Z (ρ i) * A i * (lam i * L i)
    Integrable WW (ν.prod ν) ∧ Integrable TT (μ.prod μ) ∧
    (∫ z, WW z ∂ν.prod ν) / (↑(Z*e^2):ℂ) =
      ↑(∑ i ∈ l, mass Z (ρ i) * A i * lam i) ∧
    (∫ z, TT z ∂μ.prod μ) / (↑(Z*g^2):ℂ) =
      ↑(∑ i ∈ l, mass Z (ρ i) * A i * (lam i * L i ^ 2)) ∧
    Integrable TW (μ.prod ν) ∧ Integrable WT (ν.prod μ) ∧
    (∫ z, TW z ∂μ.prod ν) / (↑(Z*g*e):ℂ) = ↑M ∧
    (∫ z, WT z ∂ν.prod μ) / (↑(Z*g*e):ℂ) = ↑M := by
  intro WW TT TW WT M
  have a := packet_diagonal_order l s A lam φ B R c K expansion action lines ν w
    (fun y => conj (ψ y)) ρ (fun _ => 1) hz he iw
    (fun i hi => by simpa only [Complex.ofReal_one,mul_one] using hw i hi)
  have b := packet_diagonal_order l s A lam φ B R c K expansion action lines μ t
    (fun _ => 1) ρ L hz hg (by simpa only [one_mul] using it) (by simpa only [one_mul] using ht)
  simp only [starRingEnd_self_apply,one_pow,mul_one] at a
  simp only [map_one,one_mul] at b
  exact ⟨a.1,b.1,a.2,b.2,ww_packet_mixed_orders l s A lam φ B R c K expansion action lines
    μ ν t w ψ ρ L hz hg he it iw ht hw⟩

end QuadraticTwists.Hilbert.Hecke
