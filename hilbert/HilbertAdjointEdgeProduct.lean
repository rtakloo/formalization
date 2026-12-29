import HilbertAdjointJointRows

/-! §29, v1 lines 6760–6775. Interpolate the comparison numerators
on the lattice of deletion sets before choosing a cutoff. The same
positive scalar works on both sides of every incoming edge. The
construction does not assert that any additional shell occurs. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset MeasureTheory
open scoped Classical
attribute [local instance] localMeas localBorel localProper
variable {F ι : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

variable (E : Finset (FinitePlace F)) (g : ∀ w : FinitePlace F, w ∉ E → AdjointGoodData w)
local notation "A" => adjointNormLocal E g (fun _ => 1)
local notation "D" => adjointNormFactor A

/-- The phase is retained from the base coefficient. -/
def adjointEdgeProduct (r : ℂ) (T : Finset P) : ℂ :=
  r * (Real.sqrt (∏ w ∈ T \ E, D w) : ℂ)

theorem adjoint_edge_factor_pos (w : P) : 0 < D w := by
  by_cases hw : w ∈ E
  · have h : 1 < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
    have hl := inv_lt_one_of_one_lt₀ h
    have hp := inv_pos.mpr (zero_lt_one.trans h)
    simp only [adjointNormFactor,adjointNormLocal,if_pos hw,adjointZetaOne,adjointZetaTwo]
    exact div_pos (mul_pos (inv_pos.mpr (sub_pos.mpr hl)) zero_lt_one)
      (inv_pos.mpr (sub_pos.mpr (pow_lt_one₀ hp.le hl (by decide))))
  obtain ⟨he,h₁,ha,h₂⟩ := adjoint_enlarge_mass w (g w hw) (A w)
    (adjoint_norm_local_value E g (fun _ => 1) w hw)
  apply lt_of_le_of_ne _ (div_ne_zero (mul_ne_zero h₁ ha) h₂).symm
  rw [← he]
  exact integral_nonneg fun _ => sq_nonneg _

theorem adjoint_edge_product_base (r : ℂ) : adjointEdgeProduct E g r E = r := by
  simp [adjointEdgeProduct]

theorem adjoint_edge_product_sq (r : ℂ) (T : Finset P) :
    ‖adjointEdgeProduct E g r T‖^2 = ‖r‖^2 * ∏ w ∈ T \ E, D w := by
  rw [adjointEdgeProduct,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (prod_nonneg fun w _ => (adjoint_edge_factor_pos E g w).le)]

theorem adjoint_edge_product_pos {r : ℂ} (hr : r ≠ 0) (T : Finset P) :
    0 < ‖adjointEdgeProduct E g r T‖^2 := by
  rw [adjoint_edge_product_sq]
  exact mul_pos (pow_pos (norm_pos_iff.mpr hr) _) (prod_pos fun w _ => adjoint_edge_factor_pos E g w)

/-- Replacing the initial set by any intermediate one preserves even
the chosen complex phase. This includes empty increments. -/
theorem adjoint_edge_product_chain (r : ℂ) {S T : Finset P} (h : E ⊆ S) (ht : S ⊆ T) :
    adjointEdgeProduct S (fun w hw => g w (fun hv => hw (h hv)))
      (adjointEdgeProduct E g r S) T = adjointEdgeProduct E g r T := by
  have he : (T \ E) \ (S \ E) = T \ S := by
    ext w
    simp only [mem_sdiff]
    have := @h w
    tauto
  have hs : S \ E ⊆ T \ E := sdiff_subset_sdiff ht (Subset.refl _)
  have eq := prod_sdiff hs (f:=D)
  rw [he,mul_comm] at eq
  have hagree : (∏ w ∈ T \ S, adjointNormFactor
      (adjointNormLocal S (fun v hv => g v (fun he => hv (h he))) (fun _ => 1)) w) =
      ∏ w ∈ T \ S, D w := by
    apply prod_congr rfl
    intro w hw
    have hwS := (mem_sdiff.mp hw).2
    have hwE : w ∉ E := fun hv => hwS (h hv)
    simp only [adjointNormFactor,adjointNormLocal,adjointNormParam,if_neg hwS,if_neg hwE,
      dif_pos hwS,dif_pos hwE]
  unfold adjointEdgeProduct
  rw [hagree,← eq,Real.sqrt_mul (prod_nonneg fun w _ => (adjoint_edge_factor_pos E g w).le),
    Complex.ofReal_mul,mul_assoc]

theorem adjoint_edge_product_step (r : ℂ) {T : Finset P} (w : P) (hw : w ∈ T \ E) :
    ‖adjointEdgeProduct E g r T‖^2 =
      ‖adjointEdgeProduct E g r (T.erase w)‖^2 * D w := by
  rw [adjoint_edge_product_sq,adjoint_edge_product_sq,erase_sdiff_comm,
    ← mul_prod_erase (T \ E) D hw]
  ring

variable {U : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {d : FinitePlace F → ℕ} {L : ∀ w ∈ U, TracePlace w (τ w) (d w)}
    {σ : ∀ w hw, (L w hw).D.Ω}

/-- Stronger than one predecessor: every added prime can be removed,
and the common multiplier depends only on the target set. -/
theorem adjoint_edge_product_pair {r : ℂ} (hr : r ≠ 0) (T : Finset P) :
    ∃ M : ℝ, 0 < M ∧ ∀ w : P, ∀ hw : w ∈ T \ E,
    ∀ {ψ : fieldAt w → ℂ} {a : ℕ} (B : TracePlace w ψ a) (i : B.D.Ω),
    let G := g w (mem_sdiff.mp hw).2
    (1 = M * ‖adjointEdgeProduct E g r (T.erase w)‖^2 *
      (∫ y, ‖adjointNewvector w G.T G.u y‖^2 ∂G.ν)) ∧
    (1 = M * ‖adjointEdgeProduct E g r T‖^2 *
      (∫ y, ‖whittakerAt w B i (B.h i) y‖^2 ∂B.P.ν)) := by
  have hp := adjoint_edge_product_pos E g hr T
  refine ⟨_,inv_pos.mpr hp,?_⟩
  intro w hw ψ a B i G
  have h := (adjoint_enlarge_mass w G (A w)
    (adjoint_norm_local_value E g (fun _ => 1) w (mem_sdiff.mp hw).2)).1
  constructor
  · rw [h,mul_assoc,← adjointNormFactor,← adjoint_edge_product_step E g r w hw,
      inv_mul_cancel₀ hp.ne']
  · rw [(adjoint_unit_norm w B i).2,mul_one,inv_mul_cancel₀ hp.ne']

theorem adjoint_edge_product_edges {r : ℂ} (hr : r ≠ 0) :
    adjointJointEdges E U τ d L σ g (adjointEdgeProduct E g r) := by
  intro T h ht ne
  obtain ⟨w,hw,hwE⟩ := Set.not_subset.mp
    (show ¬ (↑T : Set P) ⊆ ↑E from fun le => ne (Subset.antisymm le h))
  have hw' : w ∈ T \ E := mem_sdiff.mpr ⟨hw,hwE⟩
  obtain ⟨M,_,hm⟩ := adjoint_edge_product_pair E g hr T
  exact ⟨w,hw',ht hw,M,hm w hw' (L w (ht hw)) (σ w (ht hw))⟩

/-- The F594 equations force exactly the product magnitudes. In the
reverse direction no condition is needed on any of the phases. -/
theorem adjoint_edge_product_iff (ρ : Finset P → ℂ) (hr : ρ E ≠ 0) :
    adjointJointEdges E U τ d L σ g ρ ↔
    ∀ T : Finset P, E ⊆ T → T ⊆ U →
      ‖ρ T‖^2 = ‖adjointEdgeProduct E g (ρ E) T‖^2 := by
  constructor
  · intro edges T h ht
    have hp : adjointJointEdges E U τ d L σ g (adjointEdgeProduct E g (ρ E)) :=
      adjoint_edge_product_edges E g hr
    have h₁ := adjoint_joint_edges edges (fun _ => 1) T h ht
    have h₂ := adjoint_joint_edges hp (fun _ => 1) T h ht
    rw [adjoint_edge_product_base] at h₂
    have hn : (∏ w ∈ T, (D w)⁻¹) ≠ 0 :=
      prod_ne_zero_iff.mpr fun w _ => inv_ne_zero (adjoint_edge_factor_pos E g w).ne'
    exact mul_right_cancel₀ hn (h₁.trans h₂.symm)
  intro eq T h ht ne
  obtain ⟨w,hw,hu,M,ho,hn⟩ := adjoint_edge_product_edges E g (L:=L) (σ:=σ) hr T h ht ne
  have he : E ⊆ T.erase w := fun v hv =>
    mem_erase.mpr ⟨fun e => (mem_sdiff.mp hw).2 (e ▸ hv),h hv⟩
  rw [← eq T h ht] at hn
  rw [← eq (T.erase w) he ((erase_subset _ _).trans ht)] at ho
  exact ⟨w,hw,hu,M,ho,hn⟩

variable {c : ℝ} {q : InfinitePlace F → ℝ} {n : InfinitePlace F → ℕ}
    {ρ : Finset (FinitePlace F) → ℂ} {J : ℂ}

omit g in
theorem adjoint_edge_base_ne (base : adjointJointBase E c q n ρ J) : ρ E ≠ 0 := by
  obtain ⟨_,h⟩ := base
  intro hz
  simp [hz] at h

/-- The given base identity suffices at all cutoffs, even when U = E.
No global identity at a larger deletion set is presumed. -/
theorem adjoint_edge_product_joint (base : adjointJointBase E c q n ρ J) :
    adjointJointBase E c q n (adjointEdgeProduct E g (ρ E)) J ∧
    adjointJointEdges E U τ d L σ g (adjointEdgeProduct E g (ρ E)) := by
  refine ⟨?_,adjoint_edge_product_edges E g (adjoint_edge_base_ne E base)⟩
  unfold adjointJointBase
  rw [adjoint_edge_product_base]
  exact base

/-- The base and all incoming comparisons for the carrier. Coefficients
off the carrier are unrestricted. One system is fixed before varying
the cutoff and the local shell data. -/
theorem adjoint_edge_product_family (Ω : Finset ι)
    (G : ι → ∀ w : P, w ∉ E → AdjointGoodData w) (Z : ι → ℂ)
    (r a : ι → Finset P → ℂ)
    (base : ∀ i ∈ Ω, adjointJointBase E c q n (r i) (Z i))
    (chosen : ∀ i ∈ Ω, ∀ T : Finset P, E ⊆ T →
      ‖a i T‖^2 = ‖adjointEdgeProduct E (G i) (r i E) T‖^2) :
    ∀ (U : Finset P) (τ : ∀ w : P, fieldAt w → ℂ) (d : P → ℕ)
      (L : ∀ w ∈ U, TracePlace w (τ w) (d w))
      (σ : ι → ∀ w hw, (L w hw).D.Ω),
    ∀ i ∈ Ω, adjointJointBase E c q n (a i) (Z i) ∧
      adjointJointEdges E U τ d L (σ i) (G i) (a i) := by
  intro U τ d L σ i hi
  have he := chosen i hi E (Subset.refl _)
  rw [adjoint_edge_product_base] at he
  have hb : adjointJointBase E c q n (a i) (Z i) := by
    unfold adjointJointBase
    rw [he]
    exact base i hi
  refine ⟨hb,(adjoint_edge_product_iff E (G i) _ (adjoint_edge_base_ne E hb)).mpr ?_⟩
  intro T h _
  rw [chosen i hi T h,adjoint_edge_product_sq,adjoint_edge_product_sq,he]

end QuadraticTwists.Hilbert.Hecke
