import HilbertTTBoxTrilinearCost
import HilbertTTTrilinearRanges
import HilbertTTRetainedActual
import HilbertTTRetainedTransfer

/-! §27, lines 6253–6273 and 6450–6459. Cost of a signed box for the
actual real orbital integrals. The retained shell supplies the polynomial
bounds. A fixed order suffices for Poisson and below its threshold the
lattice bound absorbs the gain. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Real Finset NumberField Oscillation MeasureTheory Boxes
open scoped Classical ENNReal nonZeroDivisors
set_option maxHeartbeats 4000000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "d" => Fintype.card (InfinitePlace F)
local notation "a₀" => arch IsTotallyReal.isReal

theorem tt_box_cost_actual (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (μ : Measure ℝˣ)
    [μ.IsHaarMeasure]
    (hm : μ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    {R ε τ : ℝ} (hR : 1 ≤ R) (he : 0 < ε) (htau : 0 < τ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (Z Ws : Finset F) (S : F → Prop)
      (h : V → ℕ) (T : ℝ) (p₀ : F × F) (u v c₃ : F → ℂ),
      let p := (Z ×ˢ Ws).filter (fun x => S (x.1+x.2))
      let K := ∏ i, 2*(h i:ℝ)
      let P := T^(1/(d:ℝ))
      p₀ ∈ p → (∀ i, 2 ≤ h i) → 1 ≤ T → T ≤ K^((2:ℝ)/3) →
      2^(ttPartitionKey T p₀).1 ≤ K^6 → ¬ttBadInactive h K p₀ →
      (∀ x ∈ p, ∀ i, P/R ≤ a₀ (x.1+x.2) i ∧ a₀ (x.1+x.2) i ≤ R*P) →
      (∀ z ∈ Z, z ∈ groupOf I.val ∧ z ≠ 0 ∧ ttSignedIndex z = ttSignedIndex p₀.1) →
      (∀ w ∈ Ws, w ∈ groupOf I.val ∧ w ≠ 0 ∧ ttSignedIndex w = ttSignedIndex p₀.2) →
      (∀ x, ‖u x‖ ≤ 1) → (∀ y, ‖v y‖ ≤ 1) → (∀ s, ‖c₃ s‖ ≤ 1) →
      ‖∑ x ∈ p, u x.1 * v x.2 * c₃ (x.1+x.2) * ttRegularReal μ h (-x.1/x.2) / (T:ℂ)‖ ≤
        D*(K^(-(1:ℝ)/3+ε+τ)*T^((1:ℝ)/2)) := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast Fintype.card_pos
  have ht' : 0 < τ/(2*d) := by positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (6/(τ/(2*d)))
  let b := max (d+1) n
  have hb : 6 ≤ τ/(2*d) * b := by
    rw [mul_comm,← div_le_iff₀ ht']
    exact hn.le.trans (Nat.cast_le.mpr (le_max_right _ _))
  let c : ℝ := 1/4
  obtain ⟨c₁,E,c₂,_,_,hc₂,hret⟩ :=
    tt_retained_actual I R c τ 8 b hR (by norm_num [c]) le_rfl htau (by norm_num)
      (le_max_left _ _) hb
  obtain ⟨cg,hcg,hgeo⟩ := tt_dyadic_geometry I.val
  obtain ⟨bt,hbt,htriv⟩ := tt_trisum_lattice I.val hcg
  obtain ⟨Cp,hCp,hpairs⟩ := tt_pair_box I.val R hR
  obtain ⟨L,hL,hcost⟩ := tt_box_trilinear_cost (F:=F) μ hm 8
    (le_max_left 1 (2*Cp)) he
  let B := (4*R)^d
  let C := max B ((c^2)^d)⁻¹
  let P₀ := (axisCost b (ttCutoffAxis true))^d/idealCov I
  let D₀ := max 1 (2*c₁^9*(B^4/(c^d)^2+B/c^d+
    C*(E*P₀)*(1+((2*d:ℕ):ℝ)/τ)^(2*d)+1))
  let K₀ := max (max 2 (C^τ⁻¹)) (max ((2/c₂)^((τ/2)⁻¹))
    (E*(2*((4:ℝ)^d+1)*P₀)*(1+((2*d:ℕ):ℝ))^(2*d)))
  let Ds := max D₀ (bt*K₀)
  have hDs : 1 ≤ Ds := (le_max_left 1 _).trans (le_max_left D₀ _)
  let Ac := (16*((2*R^2)^2*(2*R)^6*(32*π^2)^2))^d
  refine ⟨2^d*(L*bt)*Ac^((1:ℝ)/4)*Ds,?_,?_⟩
  · have := zero_le_one.trans hDs
    have hbt' := zero_le_one.trans hbt
    unfold Ac
    positivity
  intro Z Ws S h T p₀ u v c₃ p K P hp hh ht htu hcut hi hsum hZ hWs hu1 hv1 hc1
  let U := fun i => side ((ttSignedIndex p₀.1).1 i)
  let W := fun i => side ((ttSignedIndex p₀.2).1 i)
  let sz := (ttSignedIndex p₀.1).2
  let sw := (ttSignedIndex p₀.2).2
  let ρ := ∏ i, min (U i) (W i)/max (U i) (W i)
  let G := ttLengthGain K T ρ
  have hu (i : V) : 0 < U i := side_pos _
  have hw (i : V) : 0 < W i := side_pos _
  have hX : 0 < (∏ i, U i)*(∏ i, W i) :=
    mul_pos (prod_pos fun i _ => hu i) (prod_pos fun i _ => hw i)
  have hK1 : 1 ≤ K := by
    simpa only [prod_const_one] using prod_le_prod (s:=univ)
      (f:=fun _ : V => (1:ℝ)) (g:=fun i => 2*(h i:ℝ))
      (fun _ _ => zero_le_one) (fun i _ => by
        have hv : 2 ≤ (h i:ℝ) := by exact_mod_cast hh i
        change (1:ℝ) ≤ 2*(h i:ℝ)
        linarith)
  have hK := zero_lt_one.trans_le hK1
  have hT := zero_lt_one.trans_le ht
  have hP : 0 < P := rpow_pos_of_pos hT _
  have hTK : T ≤ K := htu.trans (by
    simpa using rpow_le_rpow_of_exponent_le hK1 (by norm_num : (2:ℝ)/3 ≤ 1))
  have hr (i : V) : 0 < min (U i) (W i)/max (U i) (W i) :=
    div_pos (lt_min (hu i) (hw i)) ((hu i).trans_le (le_max_left _ _))
  have hr0 : 0 < ρ := prod_pos fun i _ => hr i
  have hr1 : ρ ≤ 1 := prod_le_one (fun i _ => (hr i).le) (fun i _ =>
    (div_le_one ((hu i).trans_le (le_max_left _ _))).mpr ((min_le_left _ _).trans
      (le_max_left _ _)))
  have hG : 0 < G := by unfold G ttLengthGain; positivity
  have hGK : G ≤ K := by
    have h1 : K^(-(1:ℝ)/6) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hK1 (by norm_num)
    have h2 : T^((1:ℝ)/2) ≤ K := by
      refine le_trans ?_ hTK
      simpa using rpow_le_rpow_of_exponent_le ht (by norm_num : (1:ℝ)/2 ≤ 1)
    have h3 : ρ^((3:ℝ)/4) ≤ 1 := rpow_le_one hr0.le hr1 (by norm_num)
    exact (mul_le_of_le_one_right (by positivity) h3).trans
      ((mul_le_of_le_one_left (by positivity) h1).trans h2)
  have hmem (x : F × F) (hx : x ∈ p) := mem_product.mp (mem_filter.mp hx).1
  have hz (z : F) (hz : z ∈ Z) := (tt_signed_index_iff z (hZ z hz).2.1 _).mp (hZ z hz).2.2
  have hy (w : F) (hw : w ∈ Ws) := (tt_signed_index_iff w (hWs w hw).2.1 _).mp (hWs w hw).2.2
  have hz0 := (hmem p₀ hp).1
  have hw0 := (hmem p₀ hp).2
  have hal := fun i => (hsum p₀ hp i).1
  obtain ⟨_,hM,_,_,_,hcU,hcW,_⟩ := hgeo T R U W _ _ _ ht hR hal
    (hZ _ hz0).1 (hWs _ hw0).1 (hZ _ hz0).2.1 (hWs _ hw0).2.1 rfl
    (fun i => (hz _ hz0 i).1) (fun i => (hy _ hw0 i).1)
  have hstretch : ttBoxStretch T U W ≤ 2*K^6 := (tt_retained_stretch K T p₀ hcut).le
  obtain ⟨q,hq,hinc⟩ := hpairs T U W ht
  have hpq : p ⊆ q := by
    rintro ⟨z,w⟩ hx
    obtain ⟨hmz,hmw⟩ := hmem _ hx
    refine hinc z w (hZ _ hmz).1 (hWs _ hmw).1 (fun i => ?_) (fun i => (hz _ hmz i).1.2)
    have ha := hsum _ hx i
    rw [abs_of_nonneg ((div_nonneg hP.le (zero_le_one.trans hR)).trans ha.1)]
    exact ha.2
  have hcard : (p.card:ℝ) ≤ max 1 (2*Cp)*K^8 := by
    calc
      _ ≤ (q.card:ℝ) := by exact_mod_cast card_le_card hpq
      _ ≤ _ := hq
      _ ≤ Cp*K^2*(2*K^6) := by
        have hnonneg : 0 ≤ ttBoxStretch T U W := by
          unfold ttBoxStretch
          exact prod_nonneg fun _ _ => zero_le_one.trans (le_max_left _ _)
        gcongr
      _ = 2*Cp*K^8 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hQ : 0 ≤ min 1 (Ds*K^τ/G) :=
    le_min zero_le_one (div_nonneg (mul_nonneg (zero_le_one.trans hDs)
      (rpow_pos_of_pos hK _).le) hG.le)
  refine hcost Z Ws S h U W P R T τ Ds _ bt sz sw u v c₃ ⟨p₀,hp⟩ hh hP hR hT hcard
    hu hw hsum (fun x hx i => (hz _ (hmem x hx).1 i).1)
    (fun x hx i => (hy _ (hmem x hx).2 i).1)
    (fun x hx i => ⟨(hz _ (hmem x hx).1 i).2,(hy _ (hmem x hx).2 i).2⟩)
    hu1 hv1 hc1 hDs hQ (min_le_left _ _) (zero_le_one.trans hbt) hM
    (fun _ => min_le_right _ _) ?_
  intro sg _ A₁ A₂ A₃ n1 n2 n3 s1 s2
  have htr := htriv U W Z Ws A₁ A₂ A₃ (ttGlobalAngle (fun i => sz i && sw i) sg h)
    hu hw hcU hcW (fun z hz' => ⟨(hZ z hz').1,fun i => (hz z hz' i).1.2.le⟩)
    (fun w hw' => ⟨(hWs w hw').1,fun i => (hy w hw' i).1.2.le⟩) n1 n2 n3
  refine tt_trilinear_ranges hX hG hK hDs hbt htr ?_
  intro hg
  rcases le_total K K₀ with hk|hk
  · refine ((div_le_iff₀ hX).mpr htr).trans ((le_div_iff₀ hG).mpr ?_)
    exact (mul_le_mul_of_nonneg_left (hGK.trans hk) (zero_le_one.trans hbt)).trans
      ((le_max_right _ _).trans (le_mul_of_one_le_right (zero_le_one.trans hDs)
        (one_le_rpow hK1 htau.le)))
  have hk2 : 2 ≤ K := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have hpoly : (∏ i, U i) ≤ K^(8:ℝ) := by
    rw [show (8:ℝ) = (↑(8:ℕ):ℝ) by norm_num,rpow_natCast]
    calc
      _ ≤ ∏ i, max (U i) (W i) := prod_le_prod (fun i _ => (hu i).le)
        (fun _ _ => le_max_left _ _)
      _ ≤ _ := hM
      _ ≤ K*(K*K^6) := mul_le_mul hTK
        (hstretch.trans (mul_le_mul_of_nonneg_right hk2 (by positivity)))
        (by unfold ttBoxStretch; exact prod_nonneg fun _ _ => zero_le_one.trans (le_max_left _ _))
        hK.le
      _ = _ := by ring
  have ht2 : 0 < τ/2 := by positivity
  have hlarge : 1 < c₂*K^(τ/2) := by
    have ht0 : (2/c₂)^((τ/2)⁻¹) ≤ K :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hk)
    have hh' := rpow_le_rpow (by positivity) ht0 ht2.le
    rw [rpow_inv_rpow (by positivity) ht2.ne'] at hh'
    have := (div_le_iff₀ hc₂).mp hh'
    rw [mul_comm] at this
    exact lt_of_lt_of_le (by norm_num) this
  have hs := hret p₀ h T hh ht (hZ _ hz0).1 (hWs _ hw0).1 (hZ _ hz0).2.1
    (hWs _ hw0).2.1 hal htu hi ((le_max_right _ _).trans ((le_max_left _ _).trans hk))
    hg hpoly hlarge ((le_max_right _ _).trans ((le_max_right _ _).trans hk))
    Z Ws A₁ A₂ A₃ sg
    (fun z h' => ⟨(hZ _ h').1,fun i =>
      ⟨(hz z h' i).1.1,(hz z h' i).1.2.le,(hz z h' i).2⟩⟩)
    (fun w h' => ⟨(hWs _ h').1,fun i =>
      ⟨(hy w h' i).1.1,(hy w h' i).1.2.le,(hy w h' i).2⟩⟩)
    n1 n2 n3 s1 s2
  exact hs.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left D₀ _) (rpow_pos_of_pos hK _).le) hG.le)

end QuadraticTwists.Hilbert.Hecke
