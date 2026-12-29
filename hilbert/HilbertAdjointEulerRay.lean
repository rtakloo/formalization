import HilbertAdjointFiniteOrder
import HilbertAdjointShortApprox
import HilbertMixedEulerContinuation
import HilbertIdealLinearCount

/-! §29, v1 lines 6920–6958. Begin with the full degree-three product
on a real ray. Remove the prescribed places and continue the agreement
using the holomorphic Euler logarithm. Apply the strip and truncation
estimates to this same function with constants independent of the row. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter Finset
open scoped Classical Topology
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

def adjointTriple (β : P × Fin 3 → ℂ) (w : P) (s : ℂ) :=
  (∏ j : Fin 3, (1 - β (w,j) * adjointPrimePower w s))⁻¹

/-- The ordering of local parameters may vary with the prime. -/
def adjointTripleMatch (E : Finset P) (a : P → ℂˣ) (β : P × Fin 3 → ℂ) : Prop :=
  ∀ w ∉ E, ∃ τ : Equiv.Perm (Fin 3),
    β (w,τ 0) = (a w : ℂ)^2 ∧ β (w,τ 1) = ((a w : ℂ)^2)⁻¹ ∧ β (w,τ 2) = 1

def adjointFullRay (β : P × Fin 3 → ℂ) (L : ℂ → ℂ) : Prop :=
  ∃ B : ℝ, ∀ x : ℝ, B < x → L x = ∏' w, adjointTriple β w x

variable (E : Finset (FinitePlace F)) {a : FinitePlace F → ℂˣ} {β : FinitePlace F × Fin 3 → ℂ} {L : ℂ → ℂ}

theorem adjoint_triple_good (hm : adjointTripleMatch E a β) (w : P) (hw : w ∉ E)
    (s : ℂ) : adjointTriple β w s = adjointEulerFactor w (a w) s := by
  obtain ⟨τ,h₀,h₁,h₂⟩ := hm w hw
  unfold adjointTriple
  rw [← Equiv.prod_comp τ (fun j => 1 - β (w,j) * adjointPrimePower w s),
    Fin.prod_univ_three,h₀,h₁,h₂,one_mul,mul_inv,mul_inv]
  rfl

theorem adjoint_triple_bad (β : P × Fin 3 → ℂ) (s : ℂ) :
    ∏ w ∈ E, adjointTriple β w s = (adjointDeletion E β s)⁻¹ := by
  unfold adjointTriple adjointDeletion
  rw [Finset.prod_product,prod_inv_distrib]

theorem adjoint_ray_delete (ha : ∀ w ∉ E, ‖(a w : ℂ)‖ = 1)
    (hb : ∀ j, j.1 ∈ E → ‖β j‖ ≤ 1) (hm : adjointTripleMatch E a β)
    (ray : adjointFullRay β L) :
    ∃ B : ℝ, ∀ x : ℝ, B < x →
      L x * adjointDeletion E β x = Complex.exp (adjointEulerLog E a x) := by
  obtain ⟨B,hB⟩ := ray
  refine ⟨max B 1,?_⟩
  intro x hx
  obtain ⟨hxB,hx1⟩ := max_lt_iff.mp hx
  let f := fun w : P => adjointTriple β w x
  have hc : HasProd (fun w : {w : P // w ∉ E} => f w.val)
      (Complex.exp (adjointEulerLog E a x)) :=
    (adjoint_euler_log_bound E a ha x hx1 x le_rfl).1.congr_fun fun w =>
      adjoint_triple_good E hm _ w.property _
  have hp := HasProd.compl_mul (s:=(E : Set P)) (f:=f) hc (E.hasProd f)
  have hn := ((adjoint_deletion_control E β hb).2 x (zero_lt_one.trans hx1)).1
  rw [hB x hxB]
  change (∏' w, f w) * _ = _
  rw [hp.tprod_eq]
  dsimp only [f]
  rw [adjoint_triple_bad,mul_assoc,inv_mul_cancel₀ hn,mul_one]

theorem adjoint_ray_product (ha : ∀ w ∉ E, ‖(a w : ℂ)‖ = 1)
    (hb : ∀ j, j.1 ∈ E → ‖β j‖ ≤ 1) (hm : adjointTripleMatch E a β)
    (hf : Differentiable ℂ L) (ray : adjointFullRay β L)
    (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun w : {w : P // w ∉ E} => adjointEulerFactor w.val (a w.val) s)
      (L s * adjointDeletion E β s) := by
  obtain ⟨B,hB⟩ := adjoint_ray_delete E ha hb hm ray
  obtain ⟨x,hx⟩ := exists_gt (max B 1)
  obtain ⟨xb,xs⟩ := max_lt_iff.mp hx
  have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd := hf.mul (adjoint_deletion_control E β hb).1
  have he : L s * adjointDeletion E β s = Complex.exp (adjointEulerLog E a s) := by
    refine (hd.differentiableOn.analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq
      ((adjoint_log_holomorphic E a ha).cexp.analyticOnNhd ho)
      (convex_halfSpace_re_gt 1).isPreconnected
      (show (x:ℂ) ∈ {z : ℂ | 1 < z.re} from xs) (mixed_real_ray_freq x ?_) hs
    exact fun y hy => hB y (xb.trans hy)
  rw [he]
  exact (adjoint_euler_log_bound E a ha s.re hs s le_rfl).1


local notation "V" => InfinitePlace F

/-- The two analytic inputs of the density packet obtained together.
The finite order and functional equation hypotheses are those of
HilbertAdjointFiniteOrder and HilbertAdjointFullGrowth. -/
theorem adjoint_ray_bounds (ha : ∀ w ∉ E, ‖(a w : ℂ)‖ = 1)
    (hb : ∀ j, j.1 ∈ E → ‖β j‖ ≤ 1) (hm : adjointTripleMatch E a β)
    (hf : Differentiable ℂ L) (ray : adjointFullRay β L)
    (k : V → ℕ) (hk : ∀ v, 3 ≤ k v) (K : ℝ) (weight : ∏ v, (k v:ℝ) = K)
    (hK : 3 ≤ K)
    (large : Real.exp (adjointLogCap E 2) * (4/3:ℝ)^(E.card*3) *
      6^(5 * Fintype.card V) ≤ K)
    (ε : ℂ) (hε : ‖ε‖ = 1) (N : ℝ) (hN : 1 ≤ N) (cap : N ≤ K)
    (fe : ∀ s : ℂ, s.re = -1 → L s = ε * (N:ℂ)^(1/2 - s) *
      (∏ v, adjointGammaQuotient (k v) s) * L (1-s))
    (C c : ℝ) (hc : 0 ≤ c)
    (order : ∀ z : ℂ, -1 < z.re → z.re < 2 → ‖L z‖ ≤ C * Real.exp (c * ‖z‖^2)) :
    (∀ z : ℂ, 7/8 ≤ z.re → z.re ≤ 2 → |z.im| ≤ 2 * Real.log K^2 →
      ‖L z‖ ≤ K^((2*(5 * Fintype.card V)+7:ℕ):ℝ)) ∧
    (∀ z : ℂ, 1 < z.re → HasProd (fun w : {w : P // w ∉ E} =>
      adjointEulerFactor w.val (a w.val) z) (L z * adjointDeletion E β z)) := by
  have hp := adjoint_ray_product E ha hb hm hf ray
  exact ⟨adjoint_full_growth_order E a ha β hb k hk L hf ε hε N K weight hN hK cap
    large fe hp C c hc order,hp⟩

/-- One error function for all sufficiently large rows. The ray threshold,
functional equation data and order constants are allowed to depend on i.
Only the full function must be zero-free off X in the rectangle. -/
theorem adjoint_ray_short_rows {ι : Type} [IsTotallyReal F]
    (η : ℝ) (hη : 0 < η) (hs : η < 1/8) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ K : ℝ in atTop, ∀ (k : V → ℕ) (Ω X : Finset ι) (a : ι → P → ℂˣ) (W : ι → ℝ),
    (∀ v, 3 ≤ k v) → (∏ v, (k v:ℝ)) = K →
    (∀ i ∈ Ω, ∀ w ∉ E, ‖(a i w:ℂ)‖ = 1) →
    (∀ i ∈ Ω \ X, ∃ (β : P × Fin 3 → ℂ) (L : ℂ → ℂ) (ε : ℂ) (N C c : ℝ),
      (∀ j, j.1 ∈ E → ‖β j‖ ≤ 1) ∧ adjointTripleMatch E (a i) β ∧
      Differentiable ℂ L ∧ adjointFullRay β L ∧
      ‖ε‖ = 1 ∧ 1 ≤ N ∧ N ≤ K ∧
      (∀ s : ℂ, s.re = -1 → L s = ε * (N:ℂ)^(1/2 - s) *
        (∏ v, adjointGammaQuotient (k v) s) * L (1-s)) ∧
      0 ≤ c ∧ (∀ z : ℂ, -1 < z.re → z.re < 2 → ‖L z‖ ≤ C * Real.exp (c * ‖z‖^2)) ∧
      (∀ z : ℂ, 1-η ≤ z.re → z.re ≤ 2 → |z.im| ≤ 2*(Real.log K)^2 → L z ≠ 0) ∧
      (W i:ℂ) * adjointZetaDen E 0 = L 1 * adjointDeletion E β 1) →
    ∀ i ∈ Ω \ X, ‖(W i:ℂ) - ∑ m ∈ awayIdeals (mixedPrimeSet E) (K^(1/8:ℝ)),
      adjointSmoothCoeff K m * wwEulerCoeff E (fun w => (a i w:ℂ)) (m^2)‖ ≤ e K := by
  let G : ℝ := ((2*(5 * Fintype.card V)+7:ℕ):ℝ)
  have hG : 0 < G + 1 := by unfold G; positivity
  obtain ⟨J,_,count⟩ := ideal_linear_count F
  obtain ⟨e,he,row⟩ := adjoint_short_rows (ι:=ι) E η (G+1) J hη hs hG count
  refine ⟨e,he,?_⟩
  filter_upwards [row,eventually_ge_atTop (3:ℝ),
    eventually_ge_atTop (Real.exp (adjointLogCap E 2) * (4/3:ℝ)^(E.card*3) *
      6^(5 * Fintype.card V)), eventually_ge_atTop ((2:ℝ)^(E.card*3))]
    with K hr hK large hdel
  intro k Ω X a W hk weight ha inputs
  apply hr Ω X a W ha
  intro i hi
  obtain ⟨β,L,ε,N,C,c,hb,hm,hf,ray,hε,hN,cap,fe,hc,order,nz,hW⟩ := inputs i hi
  obtain ⟨bound,hp⟩ := adjoint_ray_bounds E (ha i (mem_sdiff.mp hi).1) hb hm hf ray
    k hk K weight hK large ε hε N hN cap fe C c hc order
  obtain ⟨hd,hb'⟩ := adjoint_deletion_control E β hb
  refine ⟨fun z => L z * adjointDeletion E β z,hp,(hf.mul hd).differentiableOn,?_,?_,hW⟩
  · rintro z ⟨hz,hu,ht⟩
    exact mul_ne_zero (nz z hz hu ht) (hb' z (by linarith)).1
  · rintro z ⟨hz,hu,ht⟩
    rw [norm_mul,Real.rpow_add (by linarith : 0 < K),Real.rpow_one]
    exact mul_le_mul (bound z (by linarith) hu ht) ((hb' z (by linarith)).2.trans hdel)
      (norm_nonneg _) (Real.rpow_nonneg (by linarith) _)

end QuadraticTwists.Hilbert.Hecke
