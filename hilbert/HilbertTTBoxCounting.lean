import HilbertTTDyadicGeometry
import HilbertBoxes

/-! §27, v1 lines 6184–6204. Use a fixed common denominator for
the fractional ideal, then enumerate possible sums and first
coordinates. The second coordinate is forced by these two choices.
The cover works before any upper cutoff on the stretch. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Oscillation
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "a₀" => arch IsTotallyReal.isReal
local notation "d" => Fintype.card (InfinitePlace F)
set_option maxHeartbeats 1400000

theorem tt_lattice_box (I : FractionalIdeal (𝓞 F)⁰ F) :
    ∃ C : ℝ, 0 < C ∧ ∀ a l : V → ℝ, (∀ v, 0 ≤ l v) →
    ∃ s : Finset F,
      (∀ x, x ∈ s ↔ x ∈ groupOf I ∧ ∀ v, a₀ x v ∈ Set.Icc (a v) (a v+l v)) ∧
      (s.card : ℝ) ≤ 1 + C * ∏ v, l v := by
  obtain ⟨b,hb,hi⟩ := clear_group I
  have hc := clearance_pos hb
  refine ⟨(clearance b)⁻¹, inv_pos.mpr hc,?_⟩
  intro a l hl
  let X : V → groupOf I →+ ℝ := fun v =>
    { toFun := fun x => a₀ x.val v
      map_zero' := by simp [arch]
      map_add' := by intro x y; simp [arch] }
  have hX (x : groupOf I) (hx : x ≠ 0) : clearance b ≤ ∏ v, |X v x| :=
    arch_min IsTotallyReal.isReal hb (fun h : x.val = 0 => hx (Subtype.ext h)) (hi _ x.property)
  obtain ⟨u,hu,hn⟩ := Boxes.lattice_count X a l (Classical.arbitrary V) hc hl hX
  let i : groupOf I ↪ F := ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨u.map i,?_,?_⟩
  · intro x
    rw [mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,(hu y).mp hy⟩
    · rintro ⟨hx,h⟩
      exact ⟨⟨x,hx⟩,(hu _).mpr h,rfl⟩
  · rw [card_map,add_comm,inv_mul_eq_div]
    have hp := div_nonneg (prod_nonneg (s:=univ) (fun v _ => hl v)) hc.le
    refine (Nat.cast_le (α:=ℝ) |>.mpr hn).trans ?_
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add_right (Nat.floor_le hp) _

theorem tt_lattice_symmetric (I : FractionalIdeal (𝓞 F)⁰ F) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : V → ℝ, (∀ v, 0 ≤ U v) →
    ∃ s : Finset F, (∀ x, x ∈ s ↔ x ∈ groupOf I ∧ ∀ v, |a₀ x v| ≤ U v) ∧
      (s.card : ℝ) ≤ 1 + C * ∏ v, U v := by
  obtain ⟨C,hC,h⟩ := tt_lattice_box I
  refine ⟨C*2^d,by positivity,?_⟩
  intro U hU
  obtain ⟨s,hs,hb⟩ := h (fun v => -U v) (fun v => 2*U v)
    (fun v => mul_nonneg (by norm_num) (hU v))
  refine ⟨s,?_,?_⟩
  · intro x
    simp only [hs,Set.mem_Icc,abs_le,show ∀ v, -U v + 2*U v = U v by intro; ring]
  · rw [prod_mul_distrib,prod_const,card_univ,← mul_assoc] at hb
    exact hb

theorem tt_pair_box (I : FractionalIdeal (𝓞 F)⁰ F) (H : ℝ) (hh : 1 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (U W : V → ℝ), 1 ≤ T →
    ∃ s : Finset (F × F), (s.card:ℝ) ≤ C * T^2 * ttBoxStretch T U W ∧
      ∀ z y : F, z ∈ groupOf I → y ∈ groupOf I →
        (∀ v, |a₀ (z+y) v| ≤ H*T^(1/(d:ℝ))) →
        (∀ v, |a₀ z v| < 2*U v) → (z,y) ∈ s := by
  obtain ⟨C,hC,h⟩ := tt_lattice_symmetric I
  have hh0 := zero_lt_one.trans_le hh
  refine ⟨(1+C*H^d)*(1+C*2^d),by positivity,?_⟩
  intro T U W ht
  have ht0 := zero_lt_one.trans_le ht
  let P := T^(1/(d:ℝ))
  have hp : 0 < P := by unfold P; positivity
  have hd0 : (d:ℝ) ≠ 0 := by positivity
  have hpow : P^d = T := by
    unfold P
    rw [← Real.rpow_mul_natCast ht0.le,div_mul_cancel₀ _ hd0,Real.rpow_one]
  let D := fun v => max 1 (max (U v) (W v)/P)
  have hD (v) : 1 ≤ D v := le_max_left _ _
  have hD0 (v) : 0 < D v := zero_lt_one.trans_le (hD v)
  have hvol : 1 ≤ T * ∏ v, D v :=
    one_le_mul_of_one_le_of_one_le ht (by simpa using prod_le_prod (s:=univ) (fun _ _ => zero_le_one) (fun v _ => hD v))
  obtain ⟨s,hs,hS⟩ := h (fun _ => H*P) (fun _ => by positivity)
  obtain ⟨t,ht',hT⟩ := h (fun v => 2*P*D v) (fun v => mul_nonneg (by positivity) (hD0 v).le)
  refine ⟨(s ×ˢ t).image (fun p => (p.2,p.1-p.2)),?_,?_⟩
  · rw [prod_const,card_univ,mul_pow,hpow] at hS
    rw [prod_mul_distrib,prod_const,card_univ,mul_pow,hpow] at hT
    have ha : (s.card:ℝ) ≤ (1+C*H^d)*T := hS.trans (by linarith)
    have hb : (t.card:ℝ) ≤ (1+C*2^d)*(T * ∏ v, D v) := hT.trans (by linarith)
    refine (Nat.cast_le (α:=ℝ) |>.mpr card_image_le).trans ?_
    rw [card_product,Nat.cast_mul]
    refine (mul_le_mul ha hb (by positivity) (by positivity)).trans_eq ?_
    change _ = _ * ∏ v, D v
    ring
  · intro z y hz hy ha hu
    refine mem_image.mpr ⟨(z+y,z),mem_product.mpr ⟨(hs _).mpr
      ⟨(groupOf I).add_mem hz hy,ha⟩,(ht' _).mpr ⟨hz,?_⟩⟩,?_⟩
    · intro v
      have hv := (div_le_iff₀' hp).mp (show max (U v) (W v)/P ≤ D v from le_max_right _ _)
      rw [mul_assoc]
      exact (hu v).le.trans (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hv) (by norm_num))
    · simp

end QuadraticTwists.Hilbert.Hecke
