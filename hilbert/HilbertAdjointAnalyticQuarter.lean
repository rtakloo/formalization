import HilbertAdjointShortApprox
import HilbertAdjointSieveRow

/-! §29, lines 6900–6987. Select the exceptional forms by their
lift zero counts, then use the short approximation on the complement.
The density input is at just the required height and abscissa. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real Filter Topology MeasureTheory QuadraticTwists.Moments
open scoped Classical
attribute [local instance] localMeas localBorel localProper
variable {F ι : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "I" => Ideal (𝓞 F)
set_option maxHeartbeats 1400000

def adjointAnalyticRow (E : Finset P) (c C H J A₀ M B₀ B R K : ℝ) (d₀ : ℕ)
    (k : V → ℕ) (Ω : Finset ι) (b : ι → Finset P → ℝ) (Z : ℝ) : Prop :=
    (∀ v, 4 ≤ k v) ∧ (∏ v, (k v:ℝ)) = K ∧ Z ≠ 0 ∧
    ∃ (a : ι → P → ℂˣ) (W : ι → ℝ),
    (∀ i ∈ Ω, ∀ w ∉ E, ‖(a i w:ℂ)‖ = 1) ∧
    let d := fun i => adjointMass (b i) Z E
    let l := fun i => wwEulerCoeff E (fun w => (a i w:ℂ))
    let r := c / (∏ v, ((k v:ℝ)-1))
    (∀ i ∈ Ω, 0 ≤ d i) ∧ (∀ i ∈ Ω, d i * W i = r) ∧
    (∀ U : Finset I, U ⊆ awayIdeals (mixedPrimeSet E) (K^(1/4:ℝ)) →
      ∀ y : I → ℂ, ∑ i ∈ Ω, d i * ‖∑ m ∈ U, y m * l i m‖^2 ≤
        C * ∑ m ∈ U, ‖y m‖^2) ∧
    (∃ (Λ Χ : Type) (D : Finset ι) (U : Finset Λ) (X : Finset Χ)
        (lift : ι → Λ) (tw : Χ → ι → ι) (N : Λ → ℝ → ℝ → ℕ) (L : ι → ℂ → ℂ),
      let η := adjointEta A₀ M d₀
      let T := 2 * log K ^ 2
      let σ := 1 - 2 * η
      let S := {z : ℂ | 1-η ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ T}
      (D.card:ℝ) ≤ H ∧ (X.card:ℝ) ≤ J ∧
      (∀ i ∈ Ω \ D, lift i ∈ U) ∧
      (∀ i ∈ Ω \ D, ∀ j ∈ Ω \ D, lift i = lift j → ∃ χ ∈ X, tw χ i = j) ∧
      (∀ i ∈ Ω \ D, ∀ z ∈ S, L i z = 0 →
        ∀ u t : ℝ, u < z.re → |z.im| ≤ t → 0 < N (lift i) u t) ∧
      (∑ u ∈ U, (N u σ T:ℝ)) ≤ B₀ * (K^(A₀+1) * T^d₀)^(M * (1-σ)) ∧
      (∀ i ∈ Ω \ D, (∀ s : ℂ, 1 < s.re →
        HasProd (fun w : {w : P // w ∉ E} => adjointEulerFactor w.val (a i w.val) s) (L i s)) ∧
        DifferentiableOn ℂ (L i) S ∧ (∀ z ∈ S, ‖L i z‖ ≤ K^B) ∧
        (W i:ℂ) * adjointZetaDen E 0 = L i 1)) ∧
    ∃ (g : ∀ i ∈ Ω, ∀ w ∈ adjointCutoff E R \ E, AdjointGoodData w) (A : ι → P → ℝ),
    (∀ i hi w hw, a i w = (g i hi w hw).α) ∧
    (∀ i ∈ Ω, ∀ w ∈ adjointCutoff E R \ E, let t := (↑(adjointQ w) : ℂ)⁻¹
                                           let z := (a i w:ℂ)
                                           (A i w : ℂ) = ((1-z^2*t)*(1-t)*(1-(z⁻¹)^2*t))⁻¹) ∧
    (∀ i (hi : i ∈ Ω), ∀ T, E ⊆ T → T ⊆ adjointCutoff E R →
      ∀ w (h : w ∈ adjointCutoff E R \ E), w ∉ T →
      ∃ (U : ℝ) (τ : fieldAt w → ℂ) (n : ℕ) (L : TracePlace w τ n) (σ : L.D.Ω),
      (1 = U * b i T * (∫ y, ‖adjointNewvector w (g i hi w h).T (g i hi w h).u y‖^2
        ∂(g i hi w h).ν)) ∧
      (1 = U * b i (insert w T) * (∫ y, ‖whittakerAt w L σ (L.h σ) y‖^2 ∂L.P.ν)))


theorem adjoint_analytic_quarter (E : Finset P) (c H J C B q A₀ M B₀ G : ℝ) (d₀ : ℕ)
    (hA : 0 ≤ A₀) (hm : 0 ≤ M) (hB : 0 ≤ B₀) (hG : 0 < G)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hq : 0 < q)
    (primes : ∀ᶠ K : ℝ in atTop, q * K^(1/8:ℝ) ≤ (adjointSievePrimes E K).card * log K)
    (count : ∀ Y : ℝ, 1 ≤ Y → ((awayIdeals (F:=F) ∅ Y).card:ℝ) ≤ B * Y)
    (K : ℕ → ℝ) (hK : Tendsto K atTop atTop) (k : ℕ → V → ℕ)
    (Ω T : ℕ → Finset ι) (sub : ∀ n, T n ⊆ Ω n)
    (b : ℕ → ι → Finset P → ℝ) (Z : ℕ → ℝ) {bΩ : ℝ} (hb : 0 < bΩ)
    (rows : ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      adjointAnalyticRow E c C H J A₀ M B₀ G R (K n) d₀ (k n) (Ω n) (b n) (Z n)) :
    let m := fun R n i => adjointMass (b n i) (Z n) (adjointCutoff E R)
    let r := fun n => c / (∏ v, ((k n v:ℝ)-1))
    (∀ᶠ R in atTop, Tendsto (fun n => ∑ i ∈ Ω n, m R n i) atTop (𝓝 bΩ)) →
    (∀ᶠ R in atTop, Lower (fun n => ∑ i ∈ T n, m R n i) (bΩ/4)) →
    Tendsto (fun n => r n * (Ω n).card) atTop (𝓝 bΩ) ∧
    Lower (fun n => r n * (T n).card) (bΩ/4) ∧
    1/4 ≤ liminf (fun n => ((T n).card : ℝ) / (Ω n).card) atTop := by
  obtain ⟨hη,hs⟩ := adjoint_eta_bound A₀ M d₀ hA hm
  obtain ⟨e,he,hshort⟩ := adjoint_short_rows (ι:=ι) E _ G B hη hs hG count
  refine adjoint_sieve_quarter E c (H+B₀*J) C B q hc hC hq primes count e he
    K hK k Ω T sub b Z hb ?_
  filter_upwards [rows] with R hR
  filter_upwards [hR,hK.eventually hshort,hK.eventually (eventually_ge_atTop 3)] with n hn ht hk
  obtain ⟨hmin,hprod,hZ,a,W,ha,hd,hw,sieve,analytic,loc⟩ := hn
  obtain ⟨Λ,Χ,D,U,X,lift,tw,N,L,hD,hX,hu,htw,hzero,tz,hl⟩ := analytic
  let η := adjointEta A₀ M d₀
  let Y := 2 * log (K n) ^ 2
  let S := {z : ℂ | 1-η ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ Y}
  let zero := fun u : Λ => fun z : ℂ =>
    ∃ i ∈ Ω n \ D, lift i = u ∧ z ∈ S ∧ L i z = 0
  let bad := (Ω n).filter fun i => i ∈ D ∨
    ∃ z : ℂ, zero (lift i) z ∧ 1-η ≤ z.re ∧ |z.im| ≤ Y
  have hbad : (bad.card:ℝ) ≤ (H+B₀*J) * (K n)^(1/16:ℝ) := by
    refine (adjoint_exceptional (K n) A₀ M B₀ H d₀ (by linarith) hA hm hB
      (Ω n) D hD U X lift tw zero N hu htw
      (by
        rintro _ _ u t z ⟨i,hi,rfl,hz,heq⟩ hr him
        exact hzero i hi z hz heq u t hr him) tz).trans ?_
    exact mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hX hB))
      (Real.rpow_nonneg (by linarith) _)
  refine ⟨hmin,hprod,hZ,bad,a,W,filter_subset _ _,hbad,ha,hd,hw,sieve,?_,loc⟩
  apply ht (Ω n) bad a W ha
  intro i hi
  obtain ⟨hi,hnot⟩ := mem_sdiff.mp hi
  have hdi := mem_sdiff.mpr ⟨hi,show i ∉ D from fun h => hnot (mem_filter.mpr ⟨hi,Or.inl h⟩)⟩
  obtain ⟨hp,hdiff,hpoly,hval⟩ := hl i hdi
  refine ⟨L i,hp,hdiff,?_,hpoly,hval⟩
  intro z hz heq
  exact hnot (mem_filter.mpr ⟨hi,Or.inr ⟨z,⟨i,hdi,rfl,hz,heq⟩,hz.1,hz.2.2⟩⟩)

end QuadraticTwists.Hilbert.Hecke
