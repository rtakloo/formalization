import HilbertAdjointWeightedTransfer
import HilbertAdjointArchResidue

/-! §29, v1 lines 6760–6790 and 6920–6958. Supply the weighted norm
rows used for ordinary counting. Use the global norm formula only at
the base set and compare a single pair of local vectors for each
enlargement. The density argument uses the same deleted value and
the same Satake parameters as the norm calculation. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset MeasureTheory Real Filter Topology
open scoped Classical
attribute [local instance] localMeas localBorel localProper
variable {F ι : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

/-- A local comparison along one edge into each nonbase set.
The scalar for the other factors need not be the same on different edges. -/
def adjointJointEdges (E U : Finset P)
    (τ : ∀ w : P, fieldAt w → ℂ) (d : P → ℕ)
    (L : ∀ w ∈ U, TracePlace w (τ w) (d w))
    (σ : ∀ w hw, (L w hw).D.Ω)
    (g : ∀ w : P, w ∉ E → AdjointGoodData w) (ρ : Finset P → ℂ) : Prop :=
  ∀ T : Finset P, E ⊆ T → T ⊆ U → T ≠ E →
    ∃ (w : P) (hw : w ∈ T \ E) (hu : w ∈ U) (M : ℝ),
    let G := g w (mem_sdiff.mp hw).2
    (1 = M * ‖ρ (T.erase w)‖^2 * (∫ y, ‖adjointNewvector w G.T G.u y‖^2 ∂G.ν)) ∧
    (1 = M * ‖ρ T‖^2 *
      (∫ y, ‖whittakerAt w (L w hu) (σ w hu) ((L w hu).h (σ w hu)) y‖^2 ∂(L w hu).P.ν))

theorem adjoint_joint_edges {E U : Finset P}
    {τ : ∀ w : P, fieldAt w → ℂ} {d : P → ℕ}
    {L : ∀ w ∈ U, TracePlace w (τ w) (d w)}
    {σ : ∀ w hw, (L w hw).D.Ω}
    {g : ∀ w : P, w ∉ E → AdjointGoodData w} {ρ : Finset P → ℂ}
    (edges : adjointJointEdges E U τ d L σ g ρ) (A₀ : P → ℝ) :
    let A := adjointNormLocal E g A₀
    ∀ T : Finset P, E ⊆ T → T ⊆ U →
      ‖ρ T‖^2 * (∏ w ∈ T, (adjointNormFactor A w)⁻¹) =
      ‖ρ E‖^2 * (∏ w ∈ E, (adjointNormFactor A w)⁻¹) := by
  intro A T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro h ht
    by_cases e : T = E
    · rw [e]
    obtain ⟨w,hw,hu,M,ho,hn⟩ := edges T h ht e
    obtain ⟨hwT,hwE⟩ := mem_sdiff.mp hw
    have he : E ⊆ T.erase w := fun v hv =>
      mem_erase.mpr ⟨fun eq => hwE (eq ▸ hv),h hv⟩
    have hi := ih (T.erase w) (erase_ssubset hwT) he ((erase_subset _ _).trans ht)
    obtain ⟨hnorm,h₁,ha,h₂⟩ := adjoint_enlarge_mass w (g w hwE) (A w)
      (adjoint_norm_local_value E g A₀ w hwE)
    rw [hnorm] at ho
    rw [(adjoint_unit_norm w (L w hu) (σ w hu)).2,mul_one] at hn
    have hm : M ≠ 0 := by intro hz; simp [hz] at hn
    have ratio : ‖ρ T‖^2 = ‖ρ (T.erase w)‖^2 * adjointNormFactor A w := by
      apply mul_left_cancel₀ hm
      rw [← mul_assoc]
      exact hn.symm.trans ho
    have ne : adjointNormFactor A w ≠ 0 := div_ne_zero (mul_ne_zero h₁ ha) h₂
    rw [← hi,ratio,← mul_prod_erase T (fun v => (adjointNormFactor A v)⁻¹) hwT,
      ← mul_assoc,mul_assoc _ (adjointNormFactor A w),mul_inv_cancel₀ ne,mul_one]

/-- Scalar left after the local adjoint factors are cancelled. At the
base this is the real norm equality of adjoint_selected_comparison,
with the omitted complex product cancelled before taking real parts. -/
def adjointJointBase (E : Finset P) (c : ℝ) (q : V → ℝ) (n : V → ℕ)
    (ρ : Finset P → ℂ) (J : ℂ) : Prop :=
  ∃ y : ℂ, ((1:ℝ):ℂ) = ↑(c * ‖ρ E‖^2) *
    (J * y * ↑(∏ v, adjointRealAtOne (n v))) *
    ↑(∏ v, (∫ x : ℝˣ, ‖lowestWhittaker ((n v+1)/2) x.val‖^2 ∂mixedRealUnitsMeasure) /
      (q v * adjointRealAtOne (n v))) *
    (↑(∏ w ∈ E, (adjointNormFactor (fun _ => 1) w)⁻¹) / y)

theorem adjoint_joint_norm {E U : Finset P} {c : ℝ} {q : V → ℝ} {n : V → ℕ}
    {τ : ∀ w : P, fieldAt w → ℂ} {d : P → ℕ}
    {L : ∀ w ∈ U, TracePlace w (τ w) (d w)}
    {σ : ∀ w hw, (L w hw).D.Ω}
    {g : ∀ w : P, w ∉ E → AdjointGoodData w} {ρ : Finset P → ℂ} {J : ℂ}
    (base : adjointJointBase E c q n ρ J)
    (edges : adjointJointEdges E U τ d L σ g ρ) :
    (J.re : ℂ) = J ∧
    ∀ T : Finset P, ∀ h : E ⊆ T, ∀ ht : T ⊆ U,
      1 = c * ‖ρ T‖^2 * (J.re * (∏ _w ∈ E, (1:ℝ)) * (∏ v, adjointRealAtOne (n v))) *
      (∏ v, (∫ x : ℝˣ, ‖lowestWhittaker ((n v+1)/2) x.val‖^2 ∂mixedRealUnitsMeasure) /
        (q v * adjointRealAtOne (n v))) *
      (∏' w, adjointFiniteRatio T τ d (fun w => L w.val (ht w.property))
        (fun w => σ w.val (ht w.property)) (adjointNormLocal E g (fun _ => 1))
        adjointZetaOne adjointZetaTwo (fun v hv => g v (fun h' => hv (h h'))) w).re := by
  obtain ⟨y,hy⟩ := base
  obtain ⟨_,hj,hb⟩ := (adjoint_complex_cancel (one_ne_zero : (1:ℝ) ≠ 0) _ _ _ _ J y).mp hy
  refine ⟨hj,?_⟩
  intro T h ht
  have he := adjoint_joint_edges edges (fun _ => 1) T h ht
  have eq : (∏ w ∈ E, (adjointNormFactor (adjointNormLocal E g (fun _ => 1)) w)⁻¹) =
      ∏ w ∈ E, (adjointNormFactor (fun _ => 1) w)⁻¹ := by
    refine prod_congr rfl fun w hw => ?_
    simp only [adjointNormFactor,adjointNormLocal,if_pos hw]
  rw [eq] at he
  rw [prod_const_one,mul_one,adjoint_norm_finite_inverse]
  apply hb.trans
  linear_combination -c * (J.re * ∏ v, adjointRealAtOne (n v)) *
    (∏ v, (∫ x : ℝˣ, ‖lowestWhittaker ((n v+1)/2) x.val‖^2 ∂mixedRealUnitsMeasure) /
      (q v * adjointRealAtOne (n v))) * he


/-- External row data before using the sieve or the zero count.
On the lifted part, the deleted value in the norm formula is
literally the full function times the three-root deletion. -/
def adjointJointInput {Λ : Type} (E : Finset P) (level : P → ℝ)
    (cuspidal : Λ → Prop) (central : Λ → ℝ → ℂ)
    (conduct : Λ → ℝ) (full : Λ → ℂ → ℂ)
    (c : ℝ) (q : V → ℝ) (H J B W R : ℝ)
    (h : V → ℕ) (Ω : Finset ι) (ρ : ι → Finset P → ℂ) : Prop :=
  let n := fun v => 2*h v-1
  let k := fun v => 2*h v
  let K := ∏ v, 2*(h v:ℝ)
  let U := adjointCutoff E R
  ∃ (τ : ∀ w : P, fieldAt w → ℂ) (d : P → ℕ)
    (L : ∀ w ∈ U, TracePlace w (τ w) (d w))
    (σ : ι → ∀ w hw, (L w hw).D.Ω)
    (g : ι → ∀ w : P, w ∉ E → AdjointGoodData w)
    (Z : ι → ℂ) (p : Finset ι) (v : ι → ℝ)
    (Χ : Type) (Y : Finset ι) (X : Finset Χ) (lift : ι → Λ) (tw : Χ → ι → ι)
    (β : ι → P × Fin 3 → ℂ),
    let a := fun i => adjointNormParam E (g i)
    let m := adjointWeightedMass n ρ E
    (∀ i ∈ Ω, adjointJointBase E c q n (ρ i) (Z i) ∧
      adjointJointEdges E U τ d L (σ i) (g i) (ρ i)) ∧
    Ω ⊆ p ∧ (∀ i ∈ p, (if i ∈ Ω then m i else 0) ≤ v i) ∧
    WW (mixedPrimeSet E) K B W p v (fun i => harmonicTraceCoeff E (a i)) ∧
    (Y.card:ℝ) ≤ H ∧ (X.card:ℝ) ≤ J ∧
    (∀ i ∈ Ω \ Y, ∀ j ∈ Ω \ Y, lift i = lift j → ∃ χ ∈ X, tw χ i = j) ∧
    (∀ i ∈ Ω \ Y, cuspidal (lift i) ∧ (∀ t : ℝ, 0 < t → central (lift i) t = 1) ∧
      (∀ j, j.1 ∈ E → ‖β i j‖ ≤ 1) ∧ adjointTripleMatch E (a i) (β i) ∧
      adjointFullRay (β i) (full (lift i)) ∧
      Z i = full (lift i) 1 * adjointDeletion E (β i) 1 ∧
      ∃ (T : Finset P) (A : P → ℝ) (ε : ℂ) (M u : ℝ),
      E ⊆ T ∧ (∀ w ∈ T, adjointWDRealization (A w) (if w ∈ E then level w else 0)) ∧
      let N := ((NumberField.discr F).natAbs:ℝ)^3 * adjointFiniteCost T A
      conduct (lift i) = N * (∏ v, adjointArchCost 3 (k v)) ∧
      ‖ε‖ = 1 ∧ 1 ≤ N ∧ (∀ s : ℂ, s.re = -1 → full (lift i) s = ε * (N:ℂ)^(1/2 - s) *
        (∏ v, adjointGammaQuotient (k v) s) * full (lift i) (1-s)) ∧
      0 ≤ u ∧ ∀ z : ℂ, -1 < z.re → z.re < 2 → ‖full (lift i) z‖ ≤ M * exp (u * ‖z‖^2))

/-- Produce the rows of harmonic_ordinary_cap for the original
coefficient system. The constants and error precede both limits.
The density input is that of HilbertAdjointWeightedShort, using the
normalization of Thorner–Zaman in HilbertAdjointDensityFamily. -/
theorem adjoint_joint_rows [IsTotallyReal F] {Λ : Type} (E : Finset P) (level : P → ℝ)
    (family : ℝ → Finset Λ) (cuspidal : Λ → Prop) (central : Λ → ℝ → ℂ)
    (conduct : Λ → ℝ) (full : Λ → ℂ → ℂ)
    (univLaw : ∀ Q u, u ∈ family Q ↔ cuspidal u ∧
      (∀ t : ℝ, 0 < t → central u t = 1) ∧ conduct u ≤ Q)
    (analytic : ∀ u, cuspidal u → Differentiable ℂ (full u) ∧
      ∃ a : ℕ → ℂ, a 1 = 1 ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (full u s))
    (B : ℝ) (hB : 0 ≤ B)
    (tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        B * (Q*T^(Module.finrank ℚ F))^(adjointTZPower * (1-σ)))
    (c : ℝ) (q : V → ℝ) (hc : 0 < c) (hq : ∀ v, 0 < q v)
    (H J B₀ W : ℝ) :
    ∃ (C D : ℝ) (f : ℝ → ℝ), 0 < C ∧ 0 < D ∧ Tendsto f atTop (𝓝 0) ∧
    ∀ (h : ℕ → V → ℕ), (∀ j v, 2 ≤ h j v) →
    Tendsto (fun j => ∏ v, 2*(h j v:ℝ)) atTop atTop →
    ∀ (Ω : ℕ → Finset ι) (ρ : ℕ → ι → Finset P → ℂ),
    (∀ᶠ R in atTop, ∀ᶠ j in atTop,
      adjointJointInput E level cuspidal central conduct full c q H J B₀ W R (h j) (Ω j) (ρ j)) →
    ∀ᶠ R in atTop, ∀ᶠ j in atTop,
      let K := ∏ v, 2*(h j v:ℝ)
      adjointWeightedNormRow E c q C D R K (f K) (fun v => 2*h j v-1) (Ω j) (ρ j) := by
  obtain ⟨C,D,hC,hD,sieve⟩ := adjoint_common_ww E B₀ W
  obtain ⟨_,f,_,hf,short⟩ := adjoint_weighted_short (ι:=ι) E level family cuspidal central
    conduct full univLaw analytic B hB tz H J C D (adjointFieldConstant c q) hC.le
    (adjoint_field_constant_pos c q hc hq).le
  refine ⟨C,D,f,hC,hD,hf,?_⟩
  intro h hh hK Ω ρ inputs
  filter_upwards [inputs] with R hr
  filter_upwards [hr,hK.eventually short,hK.eventually (eventually_ge_atTop 2)] with j row hs h2
  intro K
  obtain ⟨τ,d,L,σ,g,Z,p,v,Χ,Y,X,lift,tw,β,norms,sub,major,ww,hY,hX,fib,data⟩ := row
  let n := fun v => 2*h j v-1
  let k := fun v => 2*h j v
  let a := fun i => adjointNormParam E (g i)
  let m := adjointWeightedMass n (ρ j) E
  let A := fun i => (Z i).re / adjointDeletedTwo E
  have he (v) : Even (n v + 1) := (tt_row_weight (hh j v)).2
  have kn (v) : n v+1 = k v := by unfold n k; have := hh j v; omega
  have hk (v) : 3 ≤ k v := by unfold k; have := hh j v; omega
  have prod : (∏ v, (k v:ℝ)) = K := by simp [k,K]
  have hprod : (∏ v, ((n v:ℝ)+1)) = K := by
    simpa only [← kn,Nat.cast_add,Nat.cast_one] using prod
  have ha (i) (w) (hw : w ∉ E) : ‖(a i w:ℂ)‖ = 1 := by
    simp only [a,adjointNormParam,dif_pos hw]
    exact (g i w hw).ha
  have norm (i) (hi : i ∈ Ω j) := adjoint_joint_norm (norms i hi).1 (norms i hi).2
  have allnorm := fun T h ht i hi => (norm i hi).2 T h ht
  have comp := adjoint_norm_enlargement c q hc hq (Ω j) E (adjointCutoff E R)
    subset_union_left n he τ d L σ (fun _ _ => 1) g
    (fun _ v => adjointRealAtOne (n v)) (ρ j) (fun i => (Z i).re) (by simpa using allnorm)
  have pos (i) (hi : i ∈ Ω j) : 0 ≤ m i := (comp i hi).2.2.1.le
  have sv := sieve K h2 p (Ω j) sub v m pos major a (fun i _ => ha i) ww
  refine ⟨he,hprod,τ,d,L,σ,(fun _ _ => 1),g,(fun _ v => adjointRealAtOne (n v)),
    (fun i => (Z i).re),by simpa using allnorm,sv,?_⟩
  have mass (i) (hi : i ∈ Ω j) :
      m i * A i = adjointFieldConstant c q / ∏ v, ((k v:ℝ)-1) := by
    simp only [← kn,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    exact (comp i hi).2.2.2.1
  have hs' := hs k hk prod Χ (Ω j) Y X lift tw hY hX fib a m A sv mass
    (fun i _ => ha i) β
  suffices h : _ by exact (hs' h).2.2.2.1
  intro i hi
  obtain ⟨cus,cen,hb,hm,ray,hz,rest⟩ := data i hi
  refine ⟨cus,cen,hb,hm,ray,?_,rest⟩
  obtain ⟨_,hne,hden⟩ := adjoint_deleted_two_product E
  change (A i:ℂ) * adjointZetaDen E 0 = full (lift i) 1 * adjointDeletion E (β i) 1
  unfold A
  rw [← hz,← hden,Complex.ofReal_div,div_mul_cancel₀ _ (by
    exact_mod_cast (zero_lt_one.trans_le hne).ne')]
  exact (norm i (mem_sdiff.mp hi).1).1

/-- The norm conclusion of adjoint_selected_comparison also supplies
the base and edge inputs directly, with q constant π. This implication
is independent of the chosen phases of the line coefficients. -/
theorem adjoint_joint_from_common {E U : Finset P} (sub : E ⊆ U)
    {c : ℝ} {q : V → ℝ} {n : V → ℕ}
    {τ : ∀ w : P, fieldAt w → ℂ} {d : P → ℕ}
    {L : ∀ w ∈ U, TracePlace w (τ w) (d w)}
    {σ : ∀ w hw, (L w hw).D.Ω}
    {g : ∀ w : P, w ∉ E → AdjointGoodData w} {ρ : Finset P → ℂ} {J : ℂ}
    (hj : (J.re : ℂ) = J)
    (hn : ∀ T : Finset P, ∀ h : E ⊆ T, ∀ ht : T ⊆ U,
      1 = c * ‖ρ T‖^2 * (J.re * (∏ v, adjointRealAtOne (n v))) *
      (∏ v, (∫ x : ℝˣ, ‖lowestWhittaker ((n v+1)/2) x.val‖^2 ∂mixedRealUnitsMeasure) /
        (q v * adjointRealAtOne (n v))) *
      (∏' w, adjointFiniteRatio T τ d (fun w => L w.val (ht w.property))
        (fun w => σ w.val (ht w.property)) (adjointNormLocal E g (fun _ => 1))
        adjointZetaOne adjointZetaTwo (fun v hv => g v (fun h' => hv (h h'))) w).re) :
    adjointJointBase E c q n ρ J ∧ adjointJointEdges E U τ d L σ g ρ := by
  let A := adjointNormLocal E g (fun _ => 1)
  let b := fun T => ‖ρ T‖^2
  let K := c * (J.re * (∏ v, adjointRealAtOne (n v))) *
    (∏ v, (∫ x : ℝˣ, ‖lowestWhittaker ((n v+1)/2) x.val‖^2 ∂mixedRealUnitsMeasure) /
      (q v * adjointRealAtOne (n v)))
  have red (T : Finset P) (h : E ⊆ T) (ht : T ⊆ U) :
      1 = K * b T * ∏ w ∈ T, (adjointNormFactor A w)⁻¹ := by
    have he := hn T h ht
    rw [adjoint_norm_finite_inverse] at he
    apply he.trans
    unfold K b A
    ring
  constructor
  · refine ⟨1,(adjoint_complex_cancel (one_ne_zero : (1:ℝ) ≠ 0) _ _ _ _ J 1).mpr
      ⟨one_ne_zero,hj,?_⟩⟩
    have he := hn E (Subset.refl _) sub
    rw [adjoint_norm_finite_inverse] at he
    apply he.trans
    congr 1
    refine prod_congr rfl fun w hw => ?_
    simp only [adjointNormFactor,adjointNormLocal,if_pos hw]
  intro T h ht ne
  obtain ⟨w,hw,hwE⟩ := Set.not_subset.mp
    (show ¬ (↑T : Set P) ⊆ ↑E from fun le => ne (Subset.antisymm le h))
  have hwT : w ∈ T := hw
  have hE : w ∉ E := hwE
  have hs : E ⊆ T.erase w := fun v hv =>
    mem_erase.mpr ⟨fun eq => hE (eq ▸ hv),h hv⟩
  have hu := (erase_subset w T).trans ht
  have pair := adjoint_common_norm (T.erase w) w (by simp) (g w hE)
    (L w (ht hwT)) (σ w (ht hwT)) A (adjoint_norm_local_value E g (fun _ => 1) w hE)
    K (b (T.erase w)) (b T) (red _ hs hu) (by rw [insert_erase hwT]; exact red T h ht)
  exact ⟨w,mem_sdiff.mpr ⟨hwT,hE⟩,ht hwT,_,pair⟩

end QuadraticTwists.Hilbert.Hecke
