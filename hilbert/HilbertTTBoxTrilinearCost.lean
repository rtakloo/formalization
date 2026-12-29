import HilbertTTBoxCostLink
import HilbertTTShiftCS

/-! §27, v1 lines 6253–6268. Include the box restrictions in the first
two coefficients and the restriction on the sum in the third. Each
branch of the separated box sum is then a trilinear sum with the actual
phase, and its normalized bound gives the cost K^(−1/3+ε+τ)√T. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Real Finset NumberField Oscillation MeasureTheory
open scoped Classical ENNReal
set_option maxHeartbeats 2000000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem tt_global_trisum (h : InfinitePlace F → ℕ) (sz sw b : InfinitePlace F → Bool)
    (Z Ws : Finset F) (S : F → Prop) (l r c : F → ℂ) :
    ∑ x ∈ (Z ×ˢ Ws).filter (fun x => S (x.1+x.2)),
        l x.1 * r x.2 * (c (x.1+x.2) * ttGlobalPhase h sz sw b x) =
      ttTriSum Z Ws (fun z => if z ∈ Z then l z else 0) (fun w => if w ∈ Ws then r w else 0)
        (fun s => if S s then c s else 0)
        (fun z w => ∑ v, ttLocalAngle (h v) (sz v && sw v) (b v)
          (|arch IsTotallyReal.isReal z v| / |arch IsTotallyReal.isReal w v|)) := by
  unfold ttTriSum
  rw [sum_filter]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hz,hw⟩ := mem_product.mp hx
  beta_reduce
  rw [if_pos hz,if_pos hw]
  have e : ttGlobalPhase h sz sw b x =
      ttOsc (∑ v, ttLocalAngle (h v) (sz v && sw v) (b v)
        (|arch IsTotallyReal.isReal x.1 v| / |arch IsTotallyReal.isReal x.2 v|)) := rfl
  rw [e]
  split_ifs
  · ring
  · ring

theorem tt_box_trilinear_cost (μ : Measure ℝˣ) [μ.IsHaarMeasure]
    (hm : μ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (m : ℕ) {C ε : ℝ} (hc : 1 ≤ C) (he : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ (Z Ws : Finset F) (S : F → Prop) (h : InfinitePlace F → ℕ)
      (U W : InfinitePlace F → ℝ) (P H T τ Ds Q bt : ℝ) (sz sw : InfinitePlace F → Bool)
      (u v c : F → ℂ),
      let p := (Z ×ˢ Ws).filter (fun x => S (x.1+x.2))
      let K := ∏ i, 2*(h i:ℝ)
      let D := ∏ i, max 1 (max (U i) (W i)/P)
      let ρ := ∏ i, min (U i) (W i)/max (U i) (W i)
      let A := (16*((2*H^2)^2*(2*H)^6*(32*π^2)^2))^Fintype.card (InfinitePlace F)
      p.Nonempty → (∀ i, 2 ≤ h i) → 0 < P → 1 ≤ H → 0 < T →
      (p.card:ℝ) ≤ C*K^m → (∀ i, 0 < U i) → (∀ i, 0 < W i) →
      (∀ x ∈ p, ∀ i, P/H ≤ arch IsTotallyReal.isReal (x.1+x.2) i ∧
        arch IsTotallyReal.isReal (x.1+x.2) i ≤ H*P) →
      (∀ x ∈ p, ∀ i, U i ≤ |arch IsTotallyReal.isReal x.1 i| ∧
        |arch IsTotallyReal.isReal x.1 i| < 2*U i) →
      (∀ x ∈ p, ∀ i, W i ≤ |arch IsTotallyReal.isReal x.2 i| ∧
        |arch IsTotallyReal.isReal x.2 i| < 2*W i) →
      (∀ x ∈ p, ∀ i, decide (0 < arch IsTotallyReal.isReal x.1 i) = sz i ∧
        decide (0 < arch IsTotallyReal.isReal x.2 i) = sw i) →
      (∀ x, ‖u x‖ ≤ 1) → (∀ y, ‖v y‖ ≤ 1) → (∀ s, ‖c s‖ ≤ 1) →
      1 ≤ Ds → 0 ≤ Q → Q ≤ 1 → 0 ≤ bt → (∏ i, max (U i) (W i)) ≤ T*D →
      (K^τ < ttLengthGain K T ρ → Q ≤ Ds*K^τ/ttLengthGain K T ρ) →
      (∀ b ∈ ttGlobalBranches sz sw, ∀ A₁ A₂ A₃ : F → ℂ,
        (∀ z, ‖A₁ z‖ ≤ 1) → (∀ w, ‖A₂ w‖ ≤ 1) → (∀ s, ‖A₃ s‖ ≤ 1) →
        (∀ z ∉ Z, A₁ z = 0) → (∀ w ∉ Ws, A₂ w = 0) →
        ‖ttTriSum Z Ws A₁ A₂ A₃ (fun z w => ∑ i, ttLocalAngle (h i) (sz i && sw i) (b i)
          (|arch IsTotallyReal.isReal z i| / |arch IsTotallyReal.isReal w i|))‖ ≤
          ((∏ i, U i)*(∏ i, W i))*(bt*Q)) →
      ‖∑ x ∈ p, u x.1 * v x.2 * c (x.1+x.2) * ttRegularReal μ h (-x.1/x.2) / (T:ℂ)‖ ≤
        2^Fintype.card (InfinitePlace F)*(L*bt)*A^((1:ℝ)/4)*Ds *
          (K^(-(1:ℝ)/3+ε+τ)*T^((1:ℝ)/2)) := by
  obtain ⟨L,hL,hsep⟩ := tt_global_separation (F:=F) μ hm m hc he
  refine ⟨L,hL,?_⟩
  intro Z Ws S h U W P H T τ Ds Q bt sz sw u v c p K D ρ A hne hh hP hH hT hcard hu hw ha hz hy
    hs hu1 hv1 hc1 hDs hq0 hq1 hbt hM hq htri
  have hX : 0 ≤ ((∏ i, U i)*(∏ i, W i))*(bt*Q) :=
    mul_nonneg (mul_nonneg (prod_nonneg fun i _ => (hu i).le)
      (prod_nonneg fun i _ => (hw i).le)) (mul_nonneg hbt hq0)
  have hphase : ∀ b ∈ ttGlobalBranches sz sw, ∀ (l r : F → ℂ),
      (∀ x, ‖l x‖ ≤ 1) → (∀ y, ‖r y‖ ≤ 1) →
      ‖∑ x ∈ p, l x.1 * r x.2 * (c (x.1+x.2) * ttGlobalPhase h sz sw b x)‖ ≤
        ((∏ i, U i)*(∏ i, W i))*(bt*Q) := by
    intro b hb l r hl hr
    rw [tt_global_trisum h sz sw b Z Ws S l r c]
    refine htri b hb _ _ _ ?_ ?_ ?_ ?_ ?_
    · intro z
      split_ifs
      · exact hl z
      · simp
    · intro w
      split_ifs
      · exact hr w
      · simp
    · intro s
      split_ifs
      · exact hc1 s
      · simp
    · intro z hz'
      exact if_neg hz'
    · intro w hw'
      exact if_neg hw'
  refine (hsep p h U W P H T sz sw u v (fun x => c (x.1+x.2)) _ hne hh hP hH hT hcard hu hw
    ha hz hy hs hu1 hv1 hX hphase).trans ?_
  have e : 2^Fintype.card (InfinitePlace F)*(ttGlobalScale h U W P H*(L*K^ε) *
      (((∏ i, U i)*(∏ i, W i))*(bt*Q)))/T =
      2^Fintype.card (InfinitePlace F)*(ttGlobalScale h U W P H*((L*bt)*K^ε) *
      (((∏ i, U i)*(∏ i, W i))*Q))/T := by ring
  rw [e]
  exact tt_qcost h U W P H T (L*bt) ε τ Ds Q hh hu hw hT (mul_nonneg hL.le hbt) hDs hq0 hq1
    hM hq

end QuadraticTwists.Hilbert.Hecke
