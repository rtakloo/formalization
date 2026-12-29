import HilbertTTLineProduct

/-! §27, lines 6232–6239. On the exterior branch the sign of
1-t contributes a fixed real unit. The unsigned paired integral
is monotone on each side, so its discrete variation telescopes. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Real MeasureTheory Finset
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

def ttInactiveMass (h : ℕ) (t : ℝ) : ℝ :=
  2 * ∫ s, ttExterior h (arsinh (ttExteriorA t)) s

def ttInactiveSide (b : Bool) (t : ℝ) : Prop :=
  0 < t ∧ (if b then t < 1 else 1 < t)

def ttInactiveScale (h : ℕ) (U W P H : ℝ) : ℝ :=
  √(√(((2*H^2)^2*(2*H)^6*(32*π^2)^2) /
    ((2*(h:ℝ))^2*(min U W/max U W)*(max 1 (max U W/P))^8)))

theorem tt_inactive_phase {h : ℕ} (hh : 0 < h) {b : Bool} {t : ℝ}
    (ht : ttInactiveSide b t) :
    0 < ttInactiveMass h t ∧
    ttLinePair h t = ((if b then (1:ℂ) else -1)^h)*(ttInactiveMass h t:ℂ) := by
  have hn : t ≠ 1 := by cases b <;> simp [ttInactiveSide] at ht <;> linarith
  have h0 := ht.1
  have hd := abs_pos.mpr (sub_ne_zero.mpr hn.symm)
  have hp : 0 < ttExteriorA t := by unfold ttExteriorA; positivity
  have he : (↑((1-t)/|1-t|):ℂ) = if b then 1 else -1 := by
    cases b
    · have h1 : 1 < t := ht.2
      rw [abs_of_neg (by linarith : 1-t < 0),div_neg,div_self (sub_ne_zero.mpr hn.symm)]
      simp
    · have h1 : t < 1 := ht.2
      rw [abs_of_pos (by linarith : 0 < 1-t),div_self (sub_ne_zero.mpr hn.symm)]
      simp
  refine ⟨mul_pos zero_lt_two (tt_exterior_positive h hh (arsinh_pos_iff.mpr hp)),?_⟩
  rw [ttLinePair,tt_exterior_original_line h h0 hn,tt_exterior_line_eq h hh h0 hn,he]
  cases b <;> simp [ttInactiveMass] <;> ring

theorem tt_inactive_monotone {h : ℕ} (hh : 0 < h) {b : Bool} {x y : ℝ}
    (hx : ttInactiveSide b x) (hy : ttInactiveSide b y) (hxy : x ≤ y) :
    if b then ttInactiveMass h y ≤ ttInactiveMass h x
    else ttInactiveMass h x ≤ ttInactiveMass h y := by
  have hp (t : ℝ) (ht : ttInactiveSide b t) : 0 < ttExteriorA t := by
    have hn : t ≠ 1 := by cases b <;> simp [ttInactiveSide] at ht <;> linarith
    have h0 := ht.1
    have hd := abs_pos.mpr (sub_ne_zero.mpr hn.symm)
    unfold ttExteriorA
    positivity
  have hc (a c : ℝ) (ha : ttInactiveSide b a) (hc : ttInactiveSide b c)
      (hle : (c-a)*(1-a*c) ≥ 0) : ttInactiveMass h c ≤ ttInactiveMass h a := by
    have he (t : ℝ) (ht : ttInactiveSide b t) :
        ttExteriorA t ^ 2 = 4*t/(1-t)^2 := by
      rw [ttExteriorA,div_pow,mul_pow,sq_sqrt ht.1.le,sq_abs]
      norm_num
    have hd (t : ℝ) (ht : ttInactiveSide b t) : 0 < (1-t)^2 := by
      apply sq_pos_of_ne_zero
      cases b <;> simp [ttInactiveSide] at ht <;> linarith
    have hi : ttExteriorA a ≤ ttExteriorA c := by
      apply (sq_le_sq₀ (hp a ha).le (hp c hc).le).mp
      rw [he _ ha,he _ hc,div_le_div_iff₀ (hd _ ha) (hd _ hc)]
      linarith
    exact mul_le_mul_of_nonneg_left (tt_exterior_antitone h hh
      (Set.mem_Ioi.mpr (arsinh_pos_iff.mpr (hp a ha)))
      (Set.mem_Ioi.mpr (arsinh_pos_iff.mpr (hp c hc)))
      (arsinh_le_arsinh.mpr hi)) (by norm_num)
  cases b
  · have h1 : 1 < x := hx.2
    have h2 : 1 < y := hy.2
    exact hc y x hy hx (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by nlinarith))
  · have h1 : x < 1 := hx.2
    have h2 : y < 1 := hy.2
    exact hc x y hx hy (mul_nonneg (by linarith) (by nlinarith [hx.1,hy.1]))

theorem tt_inactive_variation {h : ℕ} (hh : 0 < h) (b : Bool)
    (r : ℕ → ℝ) (n : ℕ) (hm : Monotone r) (B : ℝ)
    (hr : ∀ j ≤ n, ttInactiveSide b (r j) ∧ ‖ttLinePair h (r j)‖ ≤ B) :
    ‖ttLinePair h (r 0)‖ +
      (∑ j ∈ range n, ‖ttLinePair h (r (j+1)) - ttLinePair h (r j)‖) ≤ 2*B := by
  let g := fun j => ttInactiveMass h (r j)
  let c := (if b then (1:ℂ) else -1)^h
  have hc : ‖c‖ = 1 := by cases b <;> simp [c]
  have he (j : ℕ) (hj : j ≤ n) : 0 < g j ∧ ttLinePair h (r j) = c * g j :=
    tt_inactive_phase hh (hr j hj).1
  have hb (j : ℕ) (hj : j ≤ n) : g j ≤ B := by
    have h := (hr j hj).2
    rwa [(he j hj).2,norm_mul,hc,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (he j hj).1] at h
  have hv : (∑ j ∈ range n, ‖ttLinePair h (r (j+1)) - ttLinePair h (r j)‖) =
      ∑ j ∈ range n, ((if b then -g (j+1) else g (j+1)) - (if b then -g j else g j)) := by
    apply sum_congr rfl
    intro j hj
    have h1 : j+1 ≤ n := mem_range.mp hj
    have h2 : j ≤ n := by omega
    rw [(he _ h1).2,(he _ h2).2,← mul_sub,norm_mul,hc,one_mul,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    have h := tt_inactive_monotone hh (hr _ h2).1 (hr _ h1).1 (hm (Nat.le_succ j))
    change (if b then g (j+1) ≤ g j else g j ≤ g (j+1)) at h
    cases b
    · exact abs_of_nonneg (sub_nonneg.mpr h)
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      simp
      ring
  rw [hv,sum_range_sub (fun j => if b then -g j else g j)]
  have h1 := (hr 0 (by omega)).2
  have h2 := hb n le_rfl
  have h3 := hb 0 (by omega)
  have h4 := (he 0 (by omega)).1
  have h5 := (he n le_rfl).1
  split <;> simp_all only [ite_true,ite_false] <;> linarith

theorem tt_inactive_scale_fourth {h : ℕ} (hh : 2 ≤ h) {U W P H : ℝ}
    (hu : 0 < U) (hw : 0 < W) :
    (ttInactiveScale h U W P H)^4 * (2*(h:ℝ))^2 * (min U W/max U W) *
      (max 1 (max U W/P))^8 = (2*H^2)^2*(2*H)^6*(32*π^2)^2 := by
  have h0 : 0 < (h:ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hd : 0 < max 1 (max U W/P) := zero_lt_one.trans_le (le_max_left _ _)
  unfold ttInactiveScale
  rw [show 4 = 2*2 by rfl,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt (by positivity)]
  simp only [mul_assoc]
  rw [div_mul_cancel₀ _ (by positivity)]

theorem tt_inactive_box_bound {h : ℕ} (hh : 2 ≤ h) {z w U W P H : ℝ}
    (hp : 0 < P) (hH : 1 ≤ H) (hu : 0 < U) (hw : 0 < W)
    (ha : P/H ≤ z+w ∧ z+w ≤ H*P)
    (hz : U ≤ |z| ∧ |z| < 2*U) (hy : W ≤ |w| ∧ |w| < 2*W)
    (b : Bool) (hs : if b then z < 0 ∧ 0 < w else 0 < z ∧ w < 0) :
    |z|/|w| = -z/w ∧ ttInactiveSide b (|z|/|w|) ∧
      ‖ttLinePair h (|z|/|w|)‖ ≤ ttInactiveScale h U W P H := by
  have hH0 := zero_lt_one.trans_le hH
  have ha0 := (div_pos hp hH0).trans_le ha.1
  have hn : z*w < 0 := by
    cases b
    · exact mul_neg_of_pos_of_neg hs.1 hs.2
    · exact mul_neg_of_neg_of_pos hs.1 hs.2
  obtain ⟨ht,ht1,_⟩ := tt_ext_parameter hn ha0
  have he : |z|/|w| = -z/w := by
    rw [← abs_div,← abs_neg,← neg_div,abs_of_pos ht]
  refine ⟨he,⟨he.symm ▸ ht,?_⟩,?_⟩
  · have hw0 := hw.trans_le hy.1
    cases b
    · change 0 < z ∧ w < 0 at hs
      exact (one_lt_div hw0).mpr (by rw [abs_of_pos hs.1,abs_of_neg hs.2]; linarith)
    · change z < 0 ∧ 0 < w at hs
      exact (div_lt_one hw0).mpr (by rw [abs_of_neg hs.1,abs_of_pos hs.2]; linarith)
  have hl : P ≤ 4*H*max U W := by
    have hm : z+w ≤ 4*max U W := by
      linarith [le_abs_self z,le_abs_self w,hz.2,hy.2,le_max_left U W,le_max_right U W]
    linarith [(div_le_iff₀ hH0).mp (ha.1.trans hm)]
  have hb := tt_exterior_box z w U W P H h hh hn hp hH ha0 ha.2 hu hw hz.1 hy.1 hl
  have he' : ttLinePair h (-z/w) = ttExteriorPair h (-z/w) := by
    rw [ttLinePair,tt_exterior_original_line h ht ht1]
    rfl
  rw [he,he']
  have h0 : 0 < (h:ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hd : 0 < max 1 (max U W/P) := zero_lt_one.trans_le (le_max_left _ _)
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by unfold ttInactiveScale; positivity)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2*(h:ℝ))^2)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < min U W/max U W)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (max 1 (max U W/P))^8)
  rw [tt_inactive_scale_fourth hh hu hw]
  exact hb

theorem tt_inactive_box_variation {α β : Type} (p : Finset (α × β))
    (z : α → ℝ) (w : β → ℝ) {h : ℕ} (hh : 2 ≤ h) {U W P H : ℝ}
    (hp : 0 < P) (hH : 1 ≤ H) (hu : 0 < U) (hw : 0 < W)
    (ha : ∀ x ∈ p, P/H ≤ z x.1+w x.2 ∧ z x.1+w x.2 ≤ H*P)
    (hz : ∀ x ∈ p, U ≤ |z x.1| ∧ |z x.1| < 2*U)
    (hy : ∀ x ∈ p, W ≤ |w x.2| ∧ |w x.2| < 2*W)
    (b : Bool) (hs : ∀ x ∈ p, if b then z x.1 < 0 ∧ 0 < w x.2 else 0 < z x.1 ∧ w x.2 < 0)
    (r : ℕ → ℝ) (n : ℕ) (hm : Monotone r)
    (hr : ∀ j ≤ n, ∃ x ∈ p, |z x.1| / |w x.2| = r j) :
    ‖ttLinePair h (r 0)‖ +
      (∑ j ∈ range n, ‖ttLinePair h (r (j+1)) - ttLinePair h (r j)‖) ≤
      2 * ttInactiveScale h U W P H := by
  apply tt_inactive_variation (by omega) b r n hm
  intro j hj
  obtain ⟨x,hx,he⟩ := hr j hj
  rw [← he]
  exact (tt_inactive_box_bound hh hp hH hu hw (ha x hx) (hz x hx) (hy x hx) b (hs x hx)).2

end QuadraticTwists.Hilbert.Hecke
