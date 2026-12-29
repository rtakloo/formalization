import HilbertTTBoxLower
import HilbertTTShiftNormalize

/-! §27, lines 6331–6368. Half-box shifts on the fractional ideal and enlarged
rectangles for the two Cauchy inequalities. Only the products of the original
side scales require a fixed lower bound. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Oscillation
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "a₀" => arch IsTotallyReal.isReal
local notation "d" => Fintype.card (InfinitePlace F)
local notation "J₀" => FractionalIdeal (𝓞 F)⁰ F
set_option maxHeartbeats 2000000

theorem tt_shift_half_box (I : J₀ˣ) :
    ∃ c : ℝ, 0 < c ∧ ∀ H : V → ℝ, (∀ v, 0 < H v) →
    ∃ S R : Finset F,
      (∀ x, x ∈ S ↔ x ∈ groupOf I.val ∧ ∀ v, |a₀ x v| ≤ H v/2) ∧
      (∀ x, x ∈ R ↔ x ∈ groupOf I.val ∧ ∀ v, |a₀ x v| ≤ H v) ∧
      (∀ a ∈ S, ∀ b ∈ S, a-b ∈ R) ∧
      (∏ v, H v) ≤ 2^d * idealCov I * S.card ∧
      ((R.erase 0).card:ℝ) ≤ c * ∏ v, H v := by
  obtain ⟨c,hc,h⟩ := tt_lattice_symmetric I.val
  refine ⟨c,hc,?_⟩
  intro H hp
  have hh (v : V) : 0 ≤ H v / 2 := div_nonneg (hp v).le (by norm_num)
  obtain ⟨S,hs,_⟩ := h (fun v => H v/2) hh
  obtain ⟨R,hr,hR⟩ := h H (fun v => (hp v).le)
  refine ⟨S,R,hs,hr,?_,?_,?_⟩
  · intro a ha b hb
    obtain ⟨ha',ha''⟩ := (hs a).mp ha
    obtain ⟨hb',hb''⟩ := (hs b).mp hb
    refine (hr _).mpr ⟨(groupOf I.val).sub_mem ha' hb',fun v => ?_⟩
    simp only [arch,map_sub]
    apply (abs_sub ..).trans
    exact (add_le_add (ha'' v) (hb'' v)).trans_eq (add_halves _)
  · have hl := tt_centered_lower I (fun v => H v/2) hh S
      (fun x hx h' => (hs x).mpr ⟨hx,h'⟩)
    rw [prod_div_distrib,prod_const,card_univ,div_le_iff₀ (by positivity)] at hl
    exact hl.trans_eq (by ring)
  · have h0 : (0:F) ∈ R := (hr _).mpr ⟨(groupOf I.val).zero_mem,fun v => by
      simpa [arch] using (hp v).le⟩
    have he : ((R.erase 0).card:ℝ)+1 = R.card := by exact_mod_cast card_erase_add_one h0
    linarith only [hR,he]

theorem tt_shift_enlarged (I : J₀ˣ) {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ U : V → ℝ, (∀ v, 0 < U v) → η ≤ (∏ v, U v) →
    ∃ D : Finset F,
      (∀ x, x ∈ D ↔ x ∈ groupOf I.val ∧ ∀ v, |a₀ x v| ≤ 3*U v) ∧
      (D.card:ℝ) ≤ B * ∏ v, U v := by
  obtain ⟨c,hc,h⟩ := tt_lattice_symmetric I.val
  refine ⟨η⁻¹+c*3^d,by positivity,?_⟩
  intro U hu hl
  obtain ⟨D,hd,hn⟩ := h (fun v => 3*U v) (fun v => mul_nonneg (by norm_num) (hu v).le)
  refine ⟨D,hd,hn.trans ?_⟩
  rw [prod_mul_distrib,prod_const,card_univ,add_mul,← mul_assoc c]
  exact add_le_add (by rw [← div_eq_inv_mul]; exact (one_le_div hη).mpr hl) le_rfl

theorem tt_qcs_lattice (I : J₀ˣ) {η N : ℝ} (hη : 0 < η) (hN : 1 ≤ N) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ U T H J : V → ℝ,
    (∀ v, 0 < U v) → (∀ v, 0 < T v) → (∀ v, 0 < H v) → (∀ v, 0 < J v) →
    η ≤ (∏ v, U v) → η ≤ (∏ v, T v) →
    (∀ v, H v ≤ U v) → (∀ v, H v ≤ T v) → (∀ v, J v ≤ U v) →
    ∃ R Q Y : Finset F,
      (∀ x, x ∈ R ↔ x ∈ groupOf I.val ∧ ∀ v, |a₀ x v| ≤ H v) ∧
      (∀ x, x ∈ Q ↔ x ∈ groupOf I.val ∧ ∀ v, |a₀ x v| ≤ J v) ∧
      (∀ x, x ∈ Y ↔ x ∈ groupOf I.val ∧ ∀ v, |a₀ x v| ≤ 3*T v) ∧
      ∀ (Z W : Finset F) (A B C : F → ℂ) (Φ : F → F → ℝ) (Ω : F → ℝ),
      (∀ z ∈ Z, z ∈ groupOf I.val ∧ ∀ v, |a₀ z v| ≤ 2*U v) →
      (∀ w ∈ W, w ∈ groupOf I.val ∧ ∀ v, |a₀ w v| ≤ 2*T v) →
      (∀ z, ‖A z‖ ≤ 1) → (∀ w, ‖B w‖ ≤ 1) → (∀ x, ‖C x‖ ≤ 1) →
      (∀ z ∉ Z, A z = 0) → (∀ w ∉ W, B w = 0) →
      (∀ w, 0 ≤ Ω w) → (∀ w ∈ W, 1 ≤ Ω w) → (∀ w ∈ Y, Ω w ≤ N) →
      let X := (∏ v, U v)*(∏ v, T v)
      let L := ∏ v, H v
      let P := ∏ v, J v
      (‖ttTriSum Z W A B C Φ‖/X)^4 ≤ 2*c^9*(1/L^2+1/P+
        (∑ h ∈ R.erase 0, ∑ j ∈ Q.erase 0, ttShiftMass Z Y Ω Φ h j)/(L*P*X)) := by
  obtain ⟨r,_,hr⟩ := tt_shift_half_box I
  obtain ⟨b,hb,hb'⟩ := tt_shift_enlarged I hη
  let c := max (max 1 (2^d * idealCov I)) (max r (b^2*N))
  have hc : 1 ≤ c := (le_max_left _ _).trans (le_max_left _ _)
  have hc' : 2^d * idealCov I ≤ c := (le_max_right _ _).trans (le_max_left _ _)
  have hc'' : r ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hcN : b^2*N ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨c,hc,?_⟩
  intro U T H J hu ht hh hj hU hT hhu hht hju
  obtain ⟨S,R,hs,hR,hsr,hnS,hnR⟩ := hr H hh
  obtain ⟨P,Q,hp,hQ,hpq,hnP,_⟩ := hr J hj
  obtain ⟨D,hd,hnD⟩ := hb' U hu hU
  obtain ⟨Y,hy,hnY⟩ := hb' T ht hT
  refine ⟨R,Q,Y,hR,hQ,hy,?_⟩
  intro Z W A B C Φ Ω hZ hW ha ha' ha'' hz hw ho ho' ho''
  have hzD : Z ⊆ D := by
    intro z h
    exact (hd _).mpr ⟨(hZ z h).1,fun v => by linarith only [(hZ z h).2 v,hu v]⟩
  have hwY : W ⊆ Y := by
    intro w h
    exact (hy _).mpr ⟨(hW w h).1,fun v => by linarith only [(hW w h).2 v,ht v]⟩
  have hsub (a : F) (ha₀ : a ∈ groupOf I.val) (ha₁ : ∀ v, |a₀ a v| ≤ U v)
      (z : F) (h : z ∈ Z) : z-a ∈ D := by
    refine (hd _).mpr ⟨(groupOf I.val).sub_mem (hZ z h).1 ha₀,fun v => ?_⟩
    simp only [arch,map_sub]
    apply (abs_sub ..).trans
    exact (add_le_add ((hZ z h).2 v) (ha₁ v)).trans_eq (by ring)
  have he (a : F) (h : a ∈ S) (z : F) (h' : z ∈ Z) (w : F) (h'' : w ∈ W) :
      (z-a,w+a) ∈ D ×ˢ Y := by
    obtain ⟨hm,hn⟩ := (hs _).mp h
    refine mem_product.mpr ⟨hsub a hm (fun v => by linarith only [hn v,hhu v,hu v]) z h',
      (hy _).mpr ⟨(groupOf I.val).add_mem (hW w h'').1 hm,fun v => ?_⟩⟩
    simp only [arch,map_add]
    apply (abs_add_le ..).trans
    exact (add_le_add ((hW w h'').2 v) (hn v)).trans (by linarith only [hht v,ht v])
  have hpd (a : F) (h : a ∈ P) : ∀ z ∈ Z, z-a ∈ D :=
    hsub a ((hp _).mp h).1 (fun v => by linarith only [((hp _).mp h).2 v,hju v,hu v])
  have hx := hη.trans_le hU
  have hy' := hη.trans_le hT
  have hH : 0 < ∏ v, H v := prod_pos (fun v _ => hh v)
  have hJ : 0 < ∏ v, J v := prod_pos (fun v _ => hj v)
  have hcard : (D.card:ℝ)*Y.card ≤ b^2*((∏ v, U v)*(∏ v, T v)) :=
    (mul_le_mul hnD hnY (by positivity) (by positivity)).trans_eq (by ring)
  have hcard' := hcard.trans (mul_le_mul_of_nonneg_right
    ((le_mul_of_one_le_right (sq_nonneg b) hN).trans hcN) (mul_pos hx hy').le)
  have hz' : (Z.card:ℝ) ≤ D.card := by exact_mod_cast card_le_card hzD
  have hw' : (W.card:ℝ) ≤ Y.card := by exact_mod_cast card_le_card hwY
  refine tt_qcs Z W Y S R P Q D (D ×ˢ Y) A B C Φ Ω ha ha' ha'' hz hw hwY ho ho'
    hsr he hpq hpd _ _ _ _ c hx hy' hH hJ hc
    (hnS.trans (mul_le_mul_of_nonneg_right hc' (by positivity)))
    (hnP.trans (mul_le_mul_of_nonneg_right hc' (by positivity)))
    (by simpa only [card_product,Nat.cast_mul] using hcard')
    ((mul_le_mul hz' hw' (by positivity) (by positivity)).trans hcard')
    (hnR.trans (mul_le_mul_of_nonneg_right hc'' hH.le)) hcard' ?_
  have hΩ : (∑ w ∈ Y, Ω w) ≤ Y.card*N := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum ho''
  calc
    _ ≤ (D.card:ℝ)*(Y.card*N) :=
      mul_le_mul hz' hΩ (sum_nonneg fun w _ => ho w) (by positivity)
    _ = D.card*(Y.card:ℝ)*N := by ring
    _ ≤ b^2*((∏ v, U v)*(∏ v, T v))*N := mul_le_mul_of_nonneg_right hcard (zero_le_one.trans hN)
    _ = b^2*N*((∏ v, U v)*(∏ v, T v)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcN (mul_pos hx hy').le

end QuadraticTwists.Hilbert.Hecke
