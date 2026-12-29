import HilbertAdjointSignedMass
import HilbertAdjointWeightedTransfer

/-! §29, 6791–6799 and 6959–6975. Use the single-place mass ratios
and determinant rows on the signed image, with a maximum over all
events before either limit. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter Finset Asymptotics
open scoped Classical Topology
attribute [local instance] localMeas localBorel localProper
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

theorem adjoint_signed_cutoff (E : Finset P) (m : Finset P → ℝ)
    (g : ∀ w : P, w ∉ E → AdjointGoodData w) (b : P → ℂˣ)
    (agree : ∀ w hw, adjointTraceSq (g w hw).α = adjointTraceSq (b w))
    (pos : 0 < m E)
    (ratio : ∀ T : Finset P, E ⊆ T → ∀ w ∉ T,
      m (insert w T) / m T = adjointNormLocal E g (fun _ => 1) w / adjointZetaTwo w)
    (r : ℝ) : 0 < m (adjointCutoff E r) ∧
    m (adjointCutoff E r) = m E * adjointCorrection E r (fun w => 2 * (b w:ℂ).re) := by
  have step (S : Finset P) (hs : S ⊆ adjointCutoff E r \ E) :
      0 < m (E ∪ S) ∧ m (E ∪ S) = m E *
        ∏ w ∈ S, adjointWeight (adjointQ w) (2 * (b w:ℂ).re) := by
    induction S using Finset.induction_on with
    | empty => simp [pos]
    | @insert w S hn ih =>
      obtain ⟨hw,hS⟩ := insert_subset_iff.mp hs
      have out := (mem_sdiff.mp hw).2
      have free : w ∉ E ∪ S := fun h => (mem_union.mp h).elim out hn
      obtain ⟨hp,hprod⟩ := ih hS
      have mul := (div_eq_iff hp.ne').mp (ratio _ subset_union_left _ free)
      have eq := (adjoint_even_series w (g w out) _
        (adjoint_norm_local_value E g (fun _ => 1) w out)).2
      change adjointWeight (adjointQ w) (2 * ((g w out).α:ℂ).re) = _ at eq
      have bound : |2 * ((g w out).α:ℂ).re| ≤ 2 := by
        rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
        exact mul_le_of_le_one_right (by norm_num)
          ((Complex.abs_re_le_norm _).trans_eq (g w out).ha)
      have pw := (adjoint_weight_bound (adjointQ w) _ (by
        unfold adjointQ
        exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
        bound).1
      have same : adjointWeight (adjointQ w) (2 * (b w:ℂ).re) =
          adjointWeight (adjointQ w) (2 * ((g w out).α:ℂ).re) := by
        have h := agree w out
        unfold adjointTraceSq at h
        unfold adjointWeight
        rw [h]
      rw [union_insert,mul,prod_insert hn,same]
      exact ⟨mul_pos (eq ▸ pw) hp,by rw [hprod,eq]; ring⟩
  simpa only [union_sdiff_of_subset (show E ⊆ adjointCutoff E r from subset_union_left),
    adjointCorrection] using step (adjointCutoff E r \ E) (Subset.refl _)

def adjointSignedLimitRow {ι Λ Χ : Type} (E : Finset P) (C : ℝ) (M : ℕ)
    (B L c HD HX HU : ℝ) (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ)
    (K : ℝ) (k : V → ℕ) (s : Finset ι) (m : ι → Finset P → ℝ) : Prop :=
    ∃ (Ω D U : Finset ι) (X : Finset Χ)
      (lift : ι → Λ) (tw : Χ → ι → ι) (t : ι → ι) (a b : ι → P → ℂˣ)
      (R : ι → P → ℂ → ℂ) (p : Finset ι) (v W : ι → ℝ)
      (x : ι → P → ℝ),
      let d := fun i => m i E
      s = Ω.image t ∧
      (D.card:ℝ) ≤ HD * K^(1/16:ℝ) ∧ (X.card:ℝ) ≤ HX ∧
      ((Ω.filter (fun i => t i ∈ U)).card:ℝ) ≤ HU * K^(1/16:ℝ) ∧
      Function.Involutive t ∧
      (∀ i ∈ Ω \ D, lift i ∈ family (K^(2+1:ℝ))) ∧
      (∀ i ∈ Ω \ D, ∀ j ∈ Ω \ D, lift i = lift j → ∃ χ ∈ X, tw χ i = j) ∧
      (∀ i ∈ Ω \ D, t i ∉ U → ∀ w ∉ E, ‖(a i w:ℂ)‖ = 1 ∧
        (b (t i) w = a i w ∨ b (t i) w = -a i w ∨
          b (t i) w = (a i w)⁻¹ ∨ b (t i) w = -(a i w)⁻¹)) ∧
      (∀ i ∈ Ω \ D, let f := full (lift i)
        adjointDetModels E (fun w s => R i w (adjointPrimePower w s)) ∧
        adjointDetRay E (a i) (R i) f ∧
        (∃ c < Real.pi/3, ∃ B₁, f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓
          𝓟 (Complex.re ⁻¹' Set.Ioo (-1) 2)] fun z => Real.exp (B₁ * Real.exp (c * |z.im|))) ∧
        (∀ z : ℂ, z.re = 2 → ‖f z‖ ≤ K^C) ∧
        (∀ z : ℂ, z.re = -1 → ‖f z‖ ≤ K^C * (2+|z.im|)^M)) ∧
      Ω.image t ⊆ p ∧ (∀ i ∈ Ω.image t, 0 < d i) ∧
      (∀ i ∈ p, (if i ∈ Ω.image t then d i else 0) ≤ v i) ∧
      (∀ i ∈ p, ∀ w ∉ E, ‖(b i w:ℂ)‖ = 1) ∧
      WW (mixedPrimeSet E) K B L p v (fun i => harmonicTraceCoeff E (b i)) ∧
      (∀ u, 4 ≤ k u) ∧ (∏ u, (k u:ℝ)) = K ∧
      (∀ i ∈ Ω.image t, d i * W i = c / (∏ u, ((k u:ℝ)-1))) ∧
      (∀ i ∈ Ω.image t, ∀ w ∉ E, (x i w)^2 = adjointTraceSq (b i w)) ∧
      (∀ i ∈ Ω.image t \ U, adjointRayValue E (fun w => (x i w)^2)
        ((W i:ℂ) * adjointZetaDen E 0)) ∧
      ∀ i ∈ Ω.image t, ∃ g : ∀ w : P, w ∉ E → AdjointGoodData w,
        (∀ w hw, adjointTraceSq (g w hw).α = adjointTraceSq (b i w)) ∧
        ∀ T : Finset P, E ⊆ T → ∀ w ∉ T,
          m i (insert w T) / m i T = adjointNormLocal E g (fun _ => 1) w / adjointZetaTwo w

theorem adjoint_signed_limit [IsTotallyReal F] {ι Λ Χ : Type}
    (E : Finset P) (C : ℝ) (M : ℕ) (hc : 0 ≤ C)
    (B L c HD HX HU : ℝ) (hc₀ : 0 ≤ c)
    (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ) (A : ℝ) (ha : 0 ≤ A)
    (analytic : ∀ Q u, u ∈ family Q → Differentiable ℂ (full u) ∧
      ∃ a : ℕ → ℂ, a 1 = 1 ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (full u s))
    (tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        A * (Q*T^(Module.finrank ℚ F))^(adjointTZPower * (1-σ)))
    (K : ℕ → ℝ) (hK : Tendsto K atTop atTop)
    (k : ℕ → V → ℕ) (s : ℕ → Finset ι) (m : ℕ → ι → Finset P → ℝ)
    (rows : ∀ᶠ j in atTop, adjointSignedLimitRow (Χ:=Χ) E C M B L c HD HX HU
      family full (K j) (k j) (s j) (m j)) :
    let r := fun j => c / (∏ u, ((k j u:ℝ)-1))
    let d := fun R j i => m j i (adjointCutoff E R)
    Tendsto (fun R => limsup (fun j => adjointEventError (s j) (r j) (d R j)) atTop)
      atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ᶠ j in atTop,
      ∀ u : ι → ℂ, (∀ i ∈ s j, ‖u i‖ ≤ 1) →
        ‖(r j:ℂ) * ∑ i ∈ s j, u i - ∑ i ∈ s j, u i * (d R j i:ℂ)‖ < ε := by
  intro r d
  obtain ⟨G,N,e,_,_,_,hf,short⟩ :=
    adjoint_signed_mass (ι:=ι) (Χ:=Χ) E C M hc B L c HD HX HU hc₀ family full A ha analytic tz
  obtain ⟨J,Q,_,_,sieve⟩ := adjoint_common_ww E B L
  let f := fun z => adjointShortCost F (HD+A*HX+HU) G N c z (e z)
  let cost := fun R j => adjointTransferCost E J R (K j) (f (K j))
  have bound : ∀ᶠ j in atTop, ∀ R : ℝ,
      ∑ i ∈ s j, |r j - d R j i| ≤ cost R j := by
    filter_upwards [rows,hK.eventually short,hK.eventually (eventually_ge_atTop (2:ℝ))]
      with j row hs hj
    obtain ⟨Ω,D,U,X,lift,tw,t,a,b,T,p,v,W,x,eqS,cD,cX,cU,ht,hu,fib,signed,models,
      sub,pos,dom,unit,ww,hk,weight,normLaw,traceSq,rays,localLaw⟩ := row
    obtain ⟨_,_,_,_,_,_,_,err,_⟩ := hs Ω D U X lift tw t a b T p v (fun i => m j i E)
      W (k j) x cD cX cU ht hu fib signed models sub (fun i hi => (pos i hi).le)
      dom unit ww hk weight normLaw traceSq rays
    have sv := sieve (K j) hj p (Ω.image t) sub v (fun i => m j i E)
      (fun i hi => (pos i hi).le) dom b unit ww
    intro R
    rw [eqS]
    refine le_trans ?_ (adjoint_weighted_sharp E (by linarith : 0 ≤ K j) sv
      (fun i hi => unit i (sub hi)) R (f (K j)) err)
    refine sum_le_sum fun i hi => ?_
    obtain ⟨g,agree,ratio⟩ := localLaw i hi
    have step := (adjoint_signed_cutoff E (m j i) g (b i) agree (pos i hi) ratio R).2
    change |r j - m j i (adjointCutoff E R)| ≤ _
    have law : m j i E * W i = r j := normLaw i hi
    rw [← law,step,← mul_sub,abs_mul,abs_of_pos (pos i hi)]
  obtain ⟨limit,fixed⟩ := adjoint_transfer_limits E J hK (f:=f) hf
  constructor
  · refine adjoint_event_iterated s r d cost (fun R _ => ?_)
      (fun R _ => (fixed R).isBoundedUnder_le) ?_
    · exact bound.mono fun j h => (adjoint_weighted_test (s j) (r j) (d R j) _ (h R)).1
    · exact limit.congr' (Eventually.of_forall fun R => (fixed R).limsup_eq.symm)
  intro ε hε
  filter_upwards [limit.eventually_lt_const hε] with R hr
  filter_upwards [bound,(fixed R).eventually_lt_const hr] with j hj h
  exact fun u hu => ((adjoint_weighted_test (s j) (r j) (d R j) _ (hj R)).2 u hu).trans_lt h

end QuadraticTwists.Hilbert.Hecke
