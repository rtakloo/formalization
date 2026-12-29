import HilbertTTBoxSaving
import HilbertTTShiftMassAverage
import HilbertTTShiftCounts

/-! §27, v1 lines 6258–6273 and 6452–6458. The saving for the trilinear
sum on a retained signed dyadic box with G > K^τ. The chosen lengths,
the two Cauchy inequalities on the ideal lattice and the average over
the shifts are combined; the Poisson bound for the inner sum at the
chosen lengths is the only analytic input left explicit. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Oscillation Boxes Real
open scoped Classical nonZeroDivisors
set_option maxHeartbeats 2000000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem tt_retained_trilinear (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (R c τ N a : ℝ)
    (hR : 1 ≤ R) (hc : 0 < c) (hc' : c ≤ 1) (htau : 0 < τ) (hN : 1 ≤ N) (ha : 0 ≤ a) :
    ∃ c₁ E : ℝ, 1 ≤ c₁ ∧ 0 ≤ E ∧ ∀ (p : F × F) (h : InfinitePlace F → ℕ) (T : ℝ),
    (∀ v, 2 ≤ h v) → 1 ≤ T →
    p.1 ∈ groupOf I.val → p.2 ∈ groupOf I.val → p.1 ≠ 0 → p.2 ≠ 0 →
    (∀ v, T^(1/(Fintype.card (InfinitePlace F):ℝ))/R ≤
      arch IsTotallyReal.isReal (p.1+p.2) v) →
    let k := fun v => 2*(h v:ℝ)
    let K := ∏ v, k v
    let U := fun v => side ((ttSignedIndex p.1).1 v)
    let W := fun v => side ((ttSignedIndex p.2).1 v)
    let m := fun v => min (U v) (W v)
    let r := fun v => m v/max (U v) (W v)
    let ρ := ∏ v, r v
    let G := ttLengthGain K T ρ
    let A := ttActiveSet p
    let B := (4*R)^Fintype.card (InfinitePlace F)
    let C := max B ((c^2)^Fintype.card (InfinitePlace F))⁻¹
    let δ := K^(-τ)
    T ≤ K^((2:ℝ)/3) → ¬ttBadInactive h K p → C^τ⁻¹ ≤ K → K^τ < G →
    (∏ v, U v) ≤ K^a →
    ∃ H J : InfinitePlace F → ℝ,
      (∀ v, 0 < H v ∧ H v ≤ c*m v ∧ 0 < J v ∧ J v ≤ c*U v) ∧
      let L := ∏ v ∈ A, max 1 (k v*√(r v)*(H v*J v)/(m v*U v))
      1 < L ∧ L ≤ δ*(∏ v, W v) ∧
      ∃ Rs Qs Y : Finset F,
      (∀ x, x ∈ Rs ↔ x ∈ groupOf I.val ∧ ∀ v, |arch IsTotallyReal.isReal x v| ≤ H v) ∧
      (∀ x, x ∈ Qs ↔ x ∈ groupOf I.val ∧ ∀ v, |arch IsTotallyReal.isReal x v| ≤ J v) ∧
      (∀ x, x ∈ Y ↔ x ∈ groupOf I.val ∧ ∀ v, |arch IsTotallyReal.isReal x v| ≤ 3*W v) ∧
      ∀ (Z Ws : Finset F) (A₁ A₂ A₃ : F → ℂ) (Φ : F → F → ℝ) (Ω : F → ℝ) (P ε : ℝ),
      (∀ z ∈ Z, z ∈ groupOf I.val ∧ ∀ v, |arch IsTotallyReal.isReal z v| ≤ 2*U v) →
      (∀ w ∈ Ws, w ∈ groupOf I.val ∧ ∀ v, |arch IsTotallyReal.isReal w v| ≤ 2*W v) →
      (∀ z, ‖A₁ z‖ ≤ 1) → (∀ w, ‖A₂ w‖ ≤ 1) → (∀ x, ‖A₃ x‖ ≤ 1) →
      (∀ z ∉ Z, A₁ z = 0) → (∀ w ∉ Ws, A₂ w = 0) →
      (∀ w, 0 ≤ Ω w) → (∀ w ∈ Ws, 1 ≤ Ω w) → (∀ w ∈ Y, Ω w ≤ N) →
      0 ≤ P → 0 ≤ ε →
      E*(1+Real.log K)^(2*Fintype.card (InfinitePlace F))*ε ≤ (K^4)⁻¹ →
      (∀ x ∈ Rs.erase 0, ∀ j ∈ Qs.erase 0, ∀ z ∈ ttStar Z x j,
        ‖∑ w ∈ Y, (Ω w:ℂ) * ttOsc (ttDoublePhase Φ x j z w)‖ ≤
          (∏ v, W v)*(P*(∏ v, max 1 (ttActualEll A k U W x j v))⁻¹+ε)) →
      ‖ttTriSum Z Ws A₁ A₂ A₃ Φ‖/((∏ v, U v)*(∏ v, W v)) ≤
        max 1 (2*c₁^9*(B^4/(c^Fintype.card (InfinitePlace F))^2 +
          B/c^Fintype.card (InfinitePlace F) +
          C*(E*P)*(1+((2*Fintype.card (InfinitePlace F):ℕ):ℝ)/τ) ^
            (2*Fintype.card (InfinitePlace F))+1))*K^τ/G := by
  obtain ⟨cg,hcg,hgeo⟩ := tt_dyadic_geometry I.val
  obtain ⟨Cs,hCs,hsym⟩ := tt_lattice_symmetric I.val
  obtain ⟨c₁,hc1,hqcs⟩ := tt_qcs_lattice I hcg hN
  obtain ⟨c₂,hc2,hmp⟩ := tt_shift_mass_poly I.val
  let b := cg⁻¹+Cs*2^Fintype.card (InfinitePlace F)
  have hb : 0 ≤ b := by positivity
  have hΓ : 0 ≤ 1+Real.logb 2 (max 1 c₂)+a/Real.log 2 :=
    add_nonneg (add_nonneg zero_le_one (Real.logb_nonneg one_lt_two (le_max_left _ _)))
      (div_nonneg ha (Real.log_nonneg one_le_two))
  have hE : 0 ≤ b*c₂^2*4^Fintype.card (InfinitePlace F) *
      (1+Real.logb 2 (max 1 c₂)+a/Real.log 2)^(2*Fintype.card (InfinitePlace F)) :=
    mul_nonneg (by positivity) (pow_nonneg hΓ _)
  refine ⟨c₁,_,hc1,hE,?_⟩
  intro p h T hh ht hz hw hz0 hw0 hal k K U W m r ρ G A B C δ htu hi hlarge hg hpoly
  obtain ⟨_,_,_,_,_,hcU,hcW,_⟩ := hgeo T R U W _ _ _ ht hR hal hz hw hz0 hw0 rfl
    (fun v => ((tt_signed_index_iff _ hz0 _).mp rfl v).1)
    (fun v => ((tt_signed_index_iff _ hw0 _).mp rfl v).1)
  obtain ⟨H,J,hcap,hrest⟩ := tt_retained_saving I.val p h hh T R c τ ht hR hc hc' htau
    hz hw hz0 hw0 hal htu hi hlarge hg
  obtain ⟨hL1,hLW,hsave⟩ := hrest
  have hu0 (v : InfinitePlace F) : 0 < U v := side_pos _
  have hw0' (v : InfinitePlace F) : 0 < W v := side_pos _
  have hm0 (v : InfinitePlace F) : 0 < m v := lt_min (hu0 v) (hw0' v)
  have hHU (v : InfinitePlace F) : H v ≤ U v :=
    (hcap v).2.1.trans ((mul_le_of_le_one_left (hm0 v).le hc').trans (min_le_left _ _))
  have hHW (v : InfinitePlace F) : H v ≤ W v :=
    (hcap v).2.1.trans ((mul_le_of_le_one_left (hm0 v).le hc').trans (min_le_right _ _))
  have hJU (v : InfinitePlace F) : J v ≤ U v :=
    (hcap v).2.2.2.trans (mul_le_of_le_one_left (hu0 v).le hc')
  obtain ⟨Rs,Qs,Y,hRs,hQs,hY,hineq⟩ := hqcs U W H J hu0 hw0' (fun v => (hcap v).1)
    (fun v => (hcap v).2.2.1) hcU hcW hHU hHW hJU
  refine ⟨H,J,hcap,hL1,hLW,Rs,Qs,Y,hRs,hQs,hY,?_⟩
  intro Z Ws A₁ A₂ A₃ Φ Ω P ε hZ hWs n1 n2 n3 s1 s2 o1 o2 o3 hP hε hsmall hpois
  have hfourth := hineq Z Ws A₁ A₂ A₃ Φ Ω hZ hWs n1 n2 n3 s1 s2 o1 o2 o3
  have hUp : 0 < ∏ v, U v := prod_pos fun v _ => hu0 v
  have hWp : 0 < ∏ v, W v := prod_pos fun v _ => hw0' v
  have hX : 0 < (∏ v, U v)*(∏ v, W v) := mul_pos hUp hWp
  have hK : 1 ≤ K := by
    simpa only [prod_const_one] using prod_le_prod (s:=univ)
      (f:=fun _ : InfinitePlace F => (1:ℝ))
      (g:=k) (fun _ _ => zero_le_one) (fun v _ => by
        have hv : 2 ≤ (h v:ℝ) := by exact_mod_cast hh v
        change (1:ℝ) ≤ 2*(h v:ℝ)
        linarith)
  have hcount : (Z.card:ℝ)*(∏ v, W v) ≤ b*((∏ v, U v)*(∏ v, W v)) := by
    obtain ⟨s,hs,hn⟩ := hsym (fun v => 2*U v) (fun v => mul_nonneg zero_le_two (hu0 v).le)
    have hsub : Z ⊆ s := fun z hz' => (hs z).mpr (hZ z hz')
    have h1 : (Z.card:ℝ) ≤ s.card := Nat.cast_le.mpr (card_le_card hsub)
    rw [prod_mul_distrib,prod_const,card_univ] at hn
    have h2 : (1:ℝ) ≤ cg⁻¹*∏ v, U v := by
      rw [inv_mul_eq_div]
      exact (one_le_div hcg).mpr hcU
    have h3 : (Z.card:ℝ) ≤ b*∏ v, U v := by
      unfold b
      rw [add_mul]
      linarith [mul_assoc Cs ((2:ℝ)^Fintype.card (InfinitePlace F)) (∏ v, U v)]
    calc
      _ ≤ b*(∏ v, U v)*(∏ v, W v) := mul_le_mul_of_nonneg_right h3 hWp.le
      _ = _ := mul_assoc _ _ _
  have hHK : (∏ v, H v) ≤ K^a :=
    (prod_le_prod (fun v _ => (hcap v).1.le) (fun v _ => hHU v)).trans hpoly
  have hJK : (∏ v, J v) ≤ K^a :=
    (prod_le_prod (fun v _ => (hcap v).2.2.1.le) (fun v _ => hJU v)).trans hpoly
  have hM := hmp A k U W H J Rs Qs Z Y Ω Φ b P ε ((∏ v, U v)*(∏ v, W v)) K a hu0 hw0'
    (fun v => (hcap v).1) (fun v => (hcap v).2.2.1) (fun x hx => (hRs x).mp hx)
    (fun x hx => (hQs x).mp hx) hP hε hX.le hcount hK ha hHK hJK hpois hsmall
  exact hsave c₁ _ _ _ _ (2*Fintype.card (InfinitePlace F)) (zero_le_one.trans hc1)
    (mul_nonneg hE hP) hX hfourth hM

end QuadraticTwists.Hilbert.Hecke
