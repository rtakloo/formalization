import HilbertTTBoxDyadicSum
import HilbertTTBoxCostActual
import HilbertTTShiftMassAverage

/-! §27, v1 lines 6196–6216 and 6460–6463. Count the occupied
signed pairs of shapes at each ideal scale. A shape pair fixes the
stretch shell and the inactive test. The representative is a separate
index, even when the same shapes occur in two narrow classes. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Oscillation Boxes Real MeasureTheory
open scoped Classical nonZeroDivisors ENNReal
set_option maxHeartbeats 1800000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "d" => Fintype.card (InfinitePlace F)
local notation "a₀" => arch IsTotallyReal.isReal
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
local notation "Sh" => ttShape (InfinitePlace F)
local notation "R₀" => Ideal (𝓞 F)

def ttBoxKey (p : F × F) : Sh × Sh := (ttSignedIndex p.1,ttSignedIndex p.2)

def ttQuarterBoxes (H : Finset R₀) (s : R₀ → Finset (F × F)) :
    Finset (Σ _ : R₀, Sh × Sh) :=
  H.sigma fun c => (s c).image ttBoxKey

theorem tt_quarter_signed_count (I : J) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ (K T : ℝ) (s : Finset (F × F)),
      1 ≤ K → 1 ≤ T → T ≤ K^((2:ℝ)/3) →
      (∀ x ∈ s, x.1 ∈ groupOf I ∧ x.2 ∈ groupOf I ∧ x.1 ≠ 0 ∧ x.2 ≠ 0 ∧
        2^(ttPartitionKey T x).1 ≤ K^6) →
      ((s.image ttBoxKey).card:ℝ) ≤ N*(1+log K)^(2*d) := by
  obtain ⟨C,hc,h⟩ := tt_box_shapes I
  let L := 1+logb 2 (max 1 2)+7/log 2
  have hl : 0 ≤ L := by
    unfold L
    have := logb_nonneg one_lt_two (le_max_left 1 2)
    have := log_pos one_lt_two
    positivity
  let B := 2*(2*(C+((d:ℝ)+1)*L)+1)
  refine ⟨B^(2*d),by positivity,?_⟩
  intro K T s hk ht htk hs
  obtain ⟨u,hu,hcvr⟩ := h T (K^6) ht (one_le_pow₀ hk)
  have hsub : s.image ttBoxKey ⊆ u := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    obtain ⟨hz,hw,hz0,hw0,hd⟩ := hs x hx
    exact hcvr (ttSignedIndex x.1) (ttSignedIndex x.2) _ _ hz hw hz0 hw0
      (fun v => ((tt_signed_index_iff _ hz0 _).mp rfl v).1.2)
      (fun v => ((tt_signed_index_iff _ hw0 _).mp rfl v).1.2)
      (tt_retained_stretch K T x hd).le
  have htK := htk.trans ((rpow_le_rpow_of_exponent_le hk
    (by norm_num : (2:ℝ)/3 ≤ 1)).trans_eq (rpow_one K))
  have hk6 : 1 ≤ K^6 := one_le_pow₀ hk
  have hx : 1 ≤ 2*T*K^6 := one_le_mul_of_one_le_of_one_le (by linarith) hk6
  have hu' : 2*T*K^6 ≤ 2*K^(7:ℝ) := by
    rw [show (7:ℝ) = ↑(7:ℕ) by norm_num,rpow_natCast]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htK zero_le_two)
      (zero_le_one.trans hk6)).trans_eq (by ring)
  have he := tt_log_poly hk (by norm_num : (0:ℝ) ≤ 7) hu'
  rw [max_eq_right hx] at he
  have hlog : logb 2 (2*T*K^6) ≤ L*(1+log K) := (le_add_of_nonneg_left zero_le_one).trans he
  have hpos := logb_nonneg one_lt_two hx
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans (hu.trans ?_)
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  unfold B
  have hlk := log_nonneg hk
  linarith only [hlk,mul_nonneg hc hlk,
    mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (d:ℝ)+1)]

theorem tt_quarter_box_count (I : J) (H : Finset R₀) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ (K : ℝ) (n : ℕ) (s : ℕ → R₀ → Finset (F × F)),
    1 ≤ K → (2:ℝ)^n ≤ K^((2:ℝ)/3) →
    (∀ i ≤ n, ∀ c ∈ H, ∀ x ∈ s i c, x.1 ∈ groupOf I ∧ x.2 ∈ groupOf I ∧
      x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ 2^(ttPartitionKey (2^i) x).1 ≤ K^6) →
    ∀ i ≤ n, ((ttQuarterBoxes H (s i)).card:ℝ) ≤ N*(1+log K)^(2*d) := by
  obtain ⟨N,hN,h⟩ := tt_quarter_signed_count I
  refine ⟨H.card*N,by positivity,?_⟩
  intro K n s hk hn hs i hi
  rw [ttQuarterBoxes,card_sigma,Nat.cast_sum,mul_assoc]
  refine (sum_le_sum (s:=H) (fun c hc => h K (2^i) (s i c) hk (one_le_pow₀ one_le_two)
    ((pow_le_pow_right₀ one_le_two hi).trans hn) (hs i hi c hc))).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]

theorem tt_quarter_fiber (I : J) (T K : ℝ) (h : V → ℕ)
    (S : F → Prop) (s : Finset (F × F))
    (hs : ∀ x, x ∈ s ↔ x.1 ∈ groupOf I ∧ x.2 ∈ groupOf I ∧ x.1 ≠ 0 ∧ x.2 ≠ 0 ∧
      S (x.1+x.2) ∧ 2^(ttPartitionKey T x).1 ≤ K^6 ∧ ¬ttBadInactive h K x)
    (b : Sh × Sh) (hb : b ∈ s.image ttBoxKey) :
    ∃ (p : F × F) (Z W : Finset F),
      p ∈ s ∧ ttBoxKey p = b ∧
      (∀ z ∈ Z, z ∈ groupOf I ∧ z ≠ 0 ∧ ttSignedIndex z = ttSignedIndex p.1) ∧
      (∀ w ∈ W, w ∈ groupOf I ∧ w ≠ 0 ∧ ttSignedIndex w = ttSignedIndex p.2) ∧
      s.filter (fun x => ttBoxKey x = b) = (Z ×ˢ W).filter (fun x => S (x.1+x.2)) := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hb
  let t := s.filter (fun x => ttBoxKey x = ttBoxKey p)
  let Z := t.image Prod.fst
  let W := t.image Prod.snd
  have hz (z) (hz : z ∈ Z) :
      z ∈ groupOf I ∧ z ≠ 0 ∧ ttSignedIndex z = ttSignedIndex p.1 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hxs,he⟩ := mem_filter.mp hx
    obtain ⟨hm,_,hn,_⟩ := (hs x).mp hxs
    exact ⟨hm,hn,congrArg Prod.fst he⟩
  have hw (w) (hw : w ∈ W) :
      w ∈ groupOf I ∧ w ≠ 0 ∧ ttSignedIndex w = ttSignedIndex p.2 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    obtain ⟨hxs,he⟩ := mem_filter.mp hx
    obtain ⟨_,hm,_,hn,_⟩ := (hs x).mp hxs
    exact ⟨hm,hn,congrArg Prod.snd he⟩
  refine ⟨p,Z,W,hp,rfl,hz,hw,?_⟩
  obtain ⟨_,_,_,_,_,hd,ha⟩ := (hs p).mp hp
  ext x
  constructor
  · intro hx
    have hS := ((hs x).mp (mem_filter.mp hx).1).2.2.2.2.1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem Prod.fst hx,
      mem_image_of_mem Prod.snd hx⟩,hS⟩
  intro hx
  obtain ⟨hprod,hS⟩ := mem_filter.mp hx
  obtain ⟨hx,hx0,h1⟩ := hz _ (mem_product.mp hprod).1
  obtain ⟨hy,hy0,h2⟩ := hw _ (mem_product.mp hprod).2
  refine mem_filter.mpr ⟨(hs x).mpr ⟨hx,hy,hx0,hy0,hS,?_,?_⟩,Prod.ext h1 h2⟩
  · simpa only [ttPartitionKey,h1,h2] using hd
  · simpa only [ttBadInactive,h1,h2] using ha

theorem tt_quarter_regroup (H : Finset R₀) (s : R₀ → Finset (F × F))
    (g : R₀ → F × F → ℂ) :
    (∑ c ∈ H, ‖∑ x ∈ s c, g c x‖) ≤
      ∑ β ∈ ttQuarterBoxes H s, ‖∑ x ∈ (s β.1).filter (fun x => ttBoxKey x = β.2), g β.1 x‖ := by
  rw [ttQuarterBoxes,sum_sigma]
  apply sum_le_sum
  intro c _
  rw [← sum_fiberwise_of_maps_to (s:=s c) (g:=ttBoxKey) (t:=(s c).image ttBoxKey)
    (fun _ hx => mem_image_of_mem _ hx) (g c)]
  exact norm_sum_le _ _

/-- Bounded separated coefficients, with arbitrary sharp restrictions on
the generator. The excluded inactive pairs have already been removed.
In particular no estimate on a sub-sum is inferred by discarding terms
from an oscillatory sum over a larger set. -/
theorem tt_quarter_bounded_boxes (I : Jˣ) (H : Finset R₀)
    (μ : Measure ℝˣ) [μ.IsHaarMeasure]
    (hm : μ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    {B η : ℝ} (hB : 1 ≤ B) (hη : 0 < η) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (h : V → ℕ) (R : ℝ) (n : ℕ)
      (s : ℕ → R₀ → Finset (F × F)) (S : ℕ → R₀ → F → Prop)
      (u v w : ℕ → R₀ → F → ℂ),
    let K := ∏ j, 2*(h j:ℝ)
    let T := fun i : ℕ => (2:ℝ)^i
    (∀ j, 2 ≤ h j) → (2:ℝ)^n ≤ R → R ≤ K^((2:ℝ)/3) →
    (∀ i ≤ n, ∀ c ∈ H, ∀ x, x ∈ s i c ↔
      x.1 ∈ groupOf I.val ∧ x.2 ∈ groupOf I.val ∧ x.1 ≠ 0 ∧ x.2 ≠ 0 ∧
      S i c (x.1+x.2) ∧ 2^(ttPartitionKey (T i) x).1 ≤ K^6 ∧ ¬ttBadInactive h K x) →
    (∀ i ≤ n, ∀ c ∈ H, ∀ x ∈ s i c, ∀ j,
      let P := (T i)^(1/(d:ℝ))
      P/B ≤ a₀ (x.1+x.2) j ∧ a₀ (x.1+x.2) j ≤ B*P) →
    (∀ i ≤ n, ∀ c ∈ H, ∀ x, ‖u i c x‖ ≤ 1 ∧ ‖v i c x‖ ≤ 1 ∧ ‖w i c x‖ ≤ 1) →
    (∑ i ∈ range (n+1), ∑ c ∈ H, ‖∑ x ∈ s i c,
      u i c x.1 * v i c x.2 * w i c (x.1+x.2) *
        ttRegularReal μ h (-x.1/x.2) / (T i:ℂ)‖) ≤
      M*(K^(-(1:ℝ)/3+η)*R^((1:ℝ)/2)) := by
  obtain ⟨N,hN,hcount⟩ := tt_quarter_box_count I.val H
  have he : 0 < η/3 := by positivity
  obtain ⟨D,hD,hbox⟩ := tt_box_cost_actual I μ hm hB he he
  let q := 2*d
  refine ⟨(2+(2:ℝ)^((1:ℝ)/2))*D*N*(1+(q:ℝ)/(η/3))^q,by positivity,?_⟩
  intro h R n s S u v w K T hh hn hR hs ha hu
  have hk : 1 ≤ K := by
    simpa only [prod_const_one] using prod_le_prod (s:=univ)
      (f:=fun _ : V => (1:ℝ)) (g:=fun j => 2*(h j:ℝ))
      (fun _ _ => zero_le_one) (fun j _ => by
        have hj : 2 ≤ (h j:ℝ) := by exact_mod_cast hh j
        change (1:ℝ) ≤ 2*(h j:ℝ)
        linarith)
  let g := fun (i : ℕ) (c : R₀) (x : F × F) =>
    u i c x.1 * v i c x.2 * w i c (x.1+x.2) * ttRegularReal μ h (-x.1/x.2) / (T i:ℂ)
  let boxes := fun i => ttQuarterBoxes H (s i)
  let cost := fun i (β : Σ _ : R₀, Sh × Sh) =>
    ‖∑ x ∈ (s i β.1).filter (fun x => ttBoxKey x = β.2), g i β.1 x‖
  have hcard := hcount K n s hk (hn.trans hR) (by
    intro i hi c hc x hx
    obtain ⟨hz,hy,hz0,hy0,_,hd,_⟩ := (hs i hi c hc x).mp hx
    exact ⟨hz,hy,hz0,hy0,hd⟩)
  refine (sum_le_sum (s:=range (n+1)) (fun i _ =>
    tt_quarter_regroup H (s i) (g i))).trans
      (tt_quarter_exponent K R η D N q n hk hη hD hN hn boxes cost hcard ?_)
  intro i hi β hβ
  obtain ⟨hc,hb⟩ := mem_sigma.mp hβ
  obtain ⟨p,Z,W,hp,hkey,hz,hw,hfiber⟩ :=
    tt_quarter_fiber I.val (T i) K h (S i β.1) (s i β.1) (hs i hi _ hc) β.2 hb
  obtain ⟨_,_,_,_,_,hd,hactive⟩ := (hs i hi _ hc p).mp hp
  have hmem : p ∈ (Z ×ˢ W).filter (fun x => S i β.1 (x.1+x.2)) :=
    hfiber ▸ (show p ∈ (s i β.1).filter (fun x => ttBoxKey x = β.2) from
      mem_filter.mpr ⟨hp,hkey⟩)
  have hti : T i ≤ K^((2:ℝ)/3) :=
    (pow_le_pow_right₀ one_le_two hi).trans (hn.trans hR)
  unfold cost
  rw [hfiber]
  refine hbox Z W (S i β.1) h (T i) p (u i β.1) (v i β.1) (w i β.1)
    hmem hh (one_le_pow₀ one_le_two) hti hd hactive ?_ hz hw
    (fun x => (hu i hi _ hc x).1) (fun x => (hu i hi _ hc x).2.1)
    (fun x => (hu i hi _ hc x).2.2)
  intro x hx
  rw [← hfiber] at hx
  exact ha i hi _ hc x (mem_filter.mp hx).1

end QuadraticTwists.Hilbert.Hecke
