import HilbertTTSignedPoissonFull
import HilbertTTRetainedTrilinear

/-! §27, lines 6269–6273, 6403–6412 and 6450–6458. The saving
`|Σ|/(UV) ≪ K^τ/G` on a retained signed dyadic box for the actual phase, with
no Poisson hypothesis. The smooth signed cutoff of the `w` box is the weight
of the second Cauchy inequality, the proved (eq:qpois) of order six supplies
the bound for the inner sums at the chosen lengths, and for large `K` its
remainder is absorbed into `K⁻⁴`. Active places are those where both
coordinates are positive, so the cutoff sign is positive there. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Oscillation Boxes Real
open scoped Classical nonZeroDivisors
set_option maxHeartbeats 2000000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "a₀" => arch IsTotallyReal.isReal
local notation "d" => Fintype.card (InfinitePlace F)

theorem tt_retained_actual (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (R c τ a : ℝ) (b : ℕ)
    (hR : 1 ≤ R) (hc : 0 < c) (hc' : c ≤ 1/4) (htau : 0 < τ) (ha : 0 ≤ a)
    (hb : d+1 ≤ b) (hb6 : 6 ≤ τ/(2*d) * b) :
    ∃ c₁ E c₃ : ℝ, 1 ≤ c₁ ∧ 0 ≤ E ∧ 0 < c₃ ∧
    ∀ (p : F × F) (h : InfinitePlace F → ℕ) (T : ℝ),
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
    let B := (4*R)^Fintype.card (InfinitePlace F)
    let C := max B ((c^2)^Fintype.card (InfinitePlace F))⁻¹
    let sz := (ttSignedIndex p.1).2
    let sw := (ttSignedIndex p.2).2
    let P := (axisCost b (ttCutoffAxis true))^d/idealCov I
    T ≤ K^((2:ℝ)/3) → ¬ttBadInactive h K p → C^τ⁻¹ ≤ K → K^τ < G →
    (∏ v, U v) ≤ K^a →
    1 < c₃*K^(τ/2:ℝ) → E*(2*((4:ℝ)^d+1)*P)*(1+((2*d:ℕ):ℝ))^(2*d) ≤ K →
    ∀ (Z Ws : Finset F) (A₁ A₂ A₃ : F → ℂ) (sg : InfinitePlace F → Bool),
    (∀ z ∈ Z, z ∈ groupOf I.val ∧ ∀ v, U v ≤ |a₀ z v| ∧ |a₀ z v| ≤ 2*U v ∧
      decide (0 < a₀ z v) = sz v) →
    (∀ w ∈ Ws, w ∈ groupOf I.val ∧ ∀ v, W v ≤ |a₀ w v| ∧ |a₀ w v| ≤ 2*W v ∧
      decide (0 < a₀ w v) = sw v) →
    (∀ z, ‖A₁ z‖ ≤ 1) → (∀ w, ‖A₂ w‖ ≤ 1) → (∀ x, ‖A₃ x‖ ≤ 1) →
    (∀ z ∉ Z, A₁ z = 0) → (∀ w ∉ Ws, A₂ w = 0) →
    ‖ttTriSum Z Ws A₁ A₂ A₃ (ttGlobalAngle (fun v => sz v && sw v) sg h)‖/
        ((∏ v, U v)*(∏ v, W v)) ≤
      max 1 (2*c₁^9*(B^4/(c^Fintype.card (InfinitePlace F))^2 +
        B/c^Fintype.card (InfinitePlace F) +
        C*(E*P)*(1+((2*Fintype.card (InfinitePlace F):ℕ):ℝ)/τ) ^
          (2*Fintype.card (InfinitePlace F))+1))*K^τ/G := by
  obtain ⟨c₁,E,hc1,hE,hret⟩ := tt_retained_trilinear I R c τ 1 a hR hc
    (hc'.trans (by norm_num)) htau le_rfl ha
  obtain ⟨c₃,hc3,hq⟩ := tt_qpois_full I
  refine ⟨c₁,E,c₃,hc1,hE,hc3,?_⟩
  intro p h T hh ht hz hw hz0 hw0 hal k K U W m r ρ G B C sz sw P htu hi hlarge hg hpoly
    hsmallK hbig Z Ws A₁ A₂ A₃ sg hZ hWs ha1 ha2 ha3 hz1 hw1
  obtain ⟨H,J,hHJ,hL1,hL2,Rs,Qs,Y,hRs,hQs,hY,hfinal⟩ :=
    hret p h T hh ht hz hw hz0 hw0 hal htu hi hlarge hg hpoly
  have hk1 : 1 ≤ K := by
    have h1 : ∀ v, (1:ℝ) ≤ k v := fun v => by
      have h2 : (2:ℝ) ≤ h v := by exact_mod_cast hh v
      show (1:ℝ) ≤ 2*(h v:ℝ)
      linarith
    calc
      (1:ℝ) = ∏ _v : InfinitePlace F, (1:ℝ) := by simp
      _ ≤ K := prod_le_prod (fun _ _ => zero_le_one) (fun v _ => h1 v)
  have hK0 : 0 < K := zero_lt_one.trans_le hk1
  have hU : ∀ v, 0 < U v := fun v => side_pos _
  have hW : ∀ v, 0 < W v := fun v => side_pos _
  have hA : ttActive (fun v => sz v && sw v) = ttActiveSet p := by
    ext v
    simp [ttActive,ttActiveSet,sz,sw]
  have hcapEq : ttBandCap (fun v => sz v && sw v) h U W H J =
      ∏ v ∈ ttActiveSet p, max 1 (k v*√(r v)*(H v*J v)/(m v*U v)) := by
    unfold ttBandCap
    rw [hA]
  have hKτ : 0 < K^τ := rpow_pos_of_pos hK0 τ
  have hinv : K^τ * K^(-τ) = 1 := by
    rw [← rpow_add hK0]
    simp
  have cap : K^τ * ttBandCap (fun v => sz v && sw v) h U W H J ≤ ∏ v, W v := by
    calc
      _ = K^τ * ∏ v ∈ ttActiveSet p, max 1 (k v*√(r v)*(H v*J v)/(m v*U v)) := by
        rw [hcapEq]
      _ ≤ K^τ * (K^(-τ) * ∏ v, W v) := mul_le_mul_of_nonneg_left hL2 hKτ.le
      _ = _ := by rw [← mul_assoc,hinv,one_mul]
  have hHW : ∀ v, (sz v && sw v) = true → H v ≤ W v/4 := by
    intro v _
    have h1 : c*m v ≤ 1/4*W v :=
      mul_le_mul hc' (min_le_right _ _) (le_min (hU v).le (hW v).le) (by norm_num)
    linarith [(hHJ v).2.1]
  have hx : ∀ v, (sz v && sw v) = true → ∀ x ∈ Z,
      ttCutoffSign (sw v) (a₀ x v) ∈ Set.Icc (U v) (2*U v) := by
    intro v hv x hx'
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hv
    obtain ⟨hl,hu,hs⟩ := (hZ x hx').2 v
    rw [h1] at hs
    have hpos : 0 < a₀ x v := of_decide_eq_true hs
    rw [abs_of_pos hpos] at hl hu
    rw [h2]
    exact ⟨by simpa [ttCutoffSign] using hl,by simpa [ttCutoffSign] using hu⟩
  have hq1 := hq (fun v => sz v && sw v) sw sg h U W H J Z Y Rs Qs b K τ 6 hU hW hx hHW hY
    (fun x hx' => ((hRs x).mp hx').2) (fun x hx' => ((hQs x).mp hx').2) hk1 hb cap
    hsmallK hb6
  rw [hA] at hq1
  obtain ⟨hP,hpois⟩ := hq1
  have hc0 : 0 ≤ 2*((4:ℝ)^d+1)*P := by positivity
  have hε : 0 ≤ 2*((4:ℝ)^d+1)*(P*K^(-(6:ℝ))) := by
    have := rpow_nonneg hK0.le (-(6:ℝ))
    positivity
  have hsmall : E*(1+Real.log K)^(2*d)*(2*((4:ℝ)^d+1)*(P*K^(-(6:ℝ)))) ≤ (K^4)⁻¹ :=
    le_of_eq_of_le (by ring) (tt_remainder_small (2*d) hk1 hE hc0 hbig)
  exact hfinal Z Ws A₁ A₂ A₃ (ttGlobalAngle (fun v => sz v && sw v) sg h)
    (fun w => ttOmega sw W (a₀ w)) P (2*((4:ℝ)^d+1)*(P*K^(-(6:ℝ))))
    (fun z hz' => ⟨(hZ z hz').1,fun v => ((hZ z hz').2 v).2.1⟩)
    (fun w hw' => ⟨(hWs w hw').1,fun v => ((hWs w hw').2 v).2.1⟩)
    ha1 ha2 ha3 hz1 hw1
    (fun w => (tt_omega_bounds sw W (a₀ w)).1)
    (fun w hw' => (tt_omega_one sw W (a₀ w) hW ((hWs w hw').2)).ge)
    (fun w _ => (tt_omega_bounds sw W (a₀ w)).2.1)
    hP hε hsmall
    (fun x hx' j hj z hz' => hpois x (mem_of_mem_erase hx') j (mem_of_mem_erase hj) z hz')

end QuadraticTwists.Hilbert.Hecke
