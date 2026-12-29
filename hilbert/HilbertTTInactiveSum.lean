import HilbertTTFullRegularTail
import HilbertTTInactiveDecay
import HilbertTTRetainedTransfer

/-! §27 lines 6211–6216. Select just one offending place per pair.
The other real factors cost at most a fixed multiple of K^14 by
the product floor for the ratios. Count the entire retained region
in a single lattice rectangle, including the straddling shell. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Oscillation FractionalIdeal MeasureTheory Boxes Real
open scoped Classical nonZeroDivisors ENNReal
attribute [local instance] localMeas localBorel localProper
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "a₀" => arch IsTotallyReal.isReal
local notation "d" => Fintype.card (InfinitePlace F)
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000

def ttBadInactive (h : V → ℕ) (K : ℝ) (p : F × F) : Prop :=
  ∃ v : V, ¬ ((ttSignedIndex p.1).2 v = true ∧ (ttSignedIndex p.2).2 v = true) ∧
    let U := side ((ttSignedIndex p.1).1 v)
    let W := side ((ttSignedIndex p.2).1 v)
    K^(1/(10*(d:ℝ)):ℝ) < 2*(h v:ℝ)*√(min U W/max U W)

theorem tt_retained_count (I : J) :
    ∃ A : ℝ, 0 < A ∧ ∀ (K T : ℝ) (s : Finset (F × F)), 1 ≤ K → 1 ≤ T → T ≤ K →
      (∀ p ∈ s, p.1 ∈ groupOf I ∧ p.2 ∈ groupOf I ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
        2^(ttPartitionKey T p).1 ≤ K^6) →
      (s.card:ℝ) ≤ A * K^(14*d) := by
  obtain ⟨C,hc,h⟩ := tt_lattice_symmetric I
  refine ⟨(1+C*4^d)^2,by positivity,?_⟩
  intro K T s hk ht htk hs
  have hk0 := zero_lt_one.trans_le hk
  have ht0 := zero_lt_one.trans_le ht
  let Y := T^(1/(d:ℝ))
  have hy : 0 < Y := by unfold Y; positivity
  have hy' : Y ≤ K := by
    have hd : 1 ≤ (d:ℝ) := by exact_mod_cast Fintype.card_pos (α:=V)
    exact (Real.rpow_le_rpow_of_exponent_le ht
      ((one_div_le_one_div_of_le zero_lt_one hd).trans_eq one_div_one)).trans
      ((Real.rpow_one _).le.trans htk)
  obtain ⟨u,hu,hb⟩ := h (fun _ => 4*K^7) (fun _ => by positivity)
  have hsub : s ⊆ u ×ˢ u := by
    intro p hp
    obtain ⟨hz,hw,hz0,hw0,hd⟩ := hs p hp
    let U := fun v => side ((ttSignedIndex p.1).1 v)
    let W := fun v => side ((ttSignedIndex p.2).1 v)
    let L := fun v => max 1 (max (U v) (W v)/Y)
    have he : ∏ v, L v ≤ 2*K^6 := (tt_retained_stretch K T p hd).le
    have hmax (v : V) : max (U v) (W v) ≤ 2*K^7 := by
      have hr : 1 ≤ ∏ j ∈ univ.erase v, L j := by
        simpa using prod_le_prod (s:=univ.erase v) (f:=fun _ => (1:ℝ)) (g:=L)
          (fun _ _ => zero_le_one) (fun _ _ => le_max_left _ _)
      rw [← mul_prod_erase _ L (mem_univ v)] at he
      have hv := (le_mul_of_one_le_right
        (show 0 ≤ L v from zero_le_one.trans (le_max_left _ _)) hr).trans he
      exact ((div_le_iff₀ hy).mp ((le_max_right _ _).trans hv)).trans
        ((mul_le_mul_of_nonneg_left hy' (by positivity : 0 ≤ 2*K^6)).trans_eq (by ring))
    rw [mem_product,hu,hu]
    refine ⟨⟨hz,fun v => ?_⟩,⟨hw,fun v => ?_⟩⟩
    · have h1 : |a₀ p.1 v| < 2*U v := (((tt_signed_index_iff _ hz0 _).mp rfl v).1).2
      linarith [hmax v,le_max_left (U v) (W v)]
    · have h1 : |a₀ p.2 v| < 2*W v := (((tt_signed_index_iff _ hw0 _).mp rfl v).1).2
      linarith [hmax v,le_max_right (U v) (W v)]
  refine (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hsub)).trans ?_
  rw [card_product,Nat.cast_mul,← sq]
  rw [prod_const,card_univ,mul_pow,← pow_mul] at hb
  have hh : (u.card:ℝ) ≤ (1+C*4^d)*K^(7*d) := by
    linarith [one_le_pow₀ hk (n:=7*d)]
  refine (pow_le_pow_left₀ (by positivity) hh 2).trans_eq ?_
  rw [mul_pow,← pow_mul,show 7*d*2=14*d by omega]

theorem tt_inactive_lines (I : J) (H B : ℝ) (hH : 1 ≤ H) :
    ∃ A : ℝ, 0 < A ∧ ∀ (h : V → ℕ) (T K : ℝ) (z y : F),
    1 ≤ K → 1 ≤ T → T ≤ K → (∀ v, 2 ≤ h v) →
    z ∈ groupOf I → y ∈ groupOf I → z ≠ 0 → y ≠ 0 →
    (∀ v, T^(1/(d:ℝ))/H ≤ a₀ (z+y) v ∧ a₀ (z+y) v ≤ H*T^(1/(d:ℝ))) →
    2^(ttPartitionKey T (z,y)).1 ≤ K^6 → ttBadInactive h K (z,y) →
    ‖∏ v, ttLinePair (h v) (a₀ (-z/y) v)‖ ≤ A*K^(-B) := by
  obtain ⟨c,hc,hgeom⟩ := tt_dyadic_geometry I
  obtain ⟨R,hr,hdec⟩ := tt_inactive_decay d Fintype.card_pos (B+14)
  let A := (2*H^2)^2*(2*H)^6*(32*π^2)^2
  have ha : 0 ≤ A := by unfold A; positivity
  let Q := 4*(1+A)^d/c^2
  have hq : 0 < Q := by unfold Q; positivity
  refine ⟨R*(1+Q),by positivity,?_⟩
  intro h T K z y hk ht htk hh hz hy hz0 hy0 hα hd hbad
  obtain ⟨b,hi,hcut⟩ := hbad
  let U := fun v => side ((ttSignedIndex z).1 v)
  let W := fun v => side ((ttSignedIndex y).1 v)
  let Y := T^(1/(d:ℝ))
  let L := fun v => max 1 (max (U v) (W v)/Y)
  let r := fun v => min (U v) (W v)/max (U v) (W v)
  let g := fun v => ‖ttLinePair (h v) (a₀ (-z/y) v)‖
  let f := fun v => if v = b then (1:ℝ) else g v
  have ht0 := zero_lt_one.trans_le ht
  have hk0 := zero_lt_one.trans_le hk
  have hY : 0 < Y := by unfold Y; positivity
  have hu (v : V) : U v ≤ |a₀ z v| ∧ |a₀ z v| < 2*U v :=
    ((tt_signed_index_iff z hz0 _).mp rfl v).1
  have hw (v : V) : W v ≤ |a₀ y v| ∧ |a₀ y v| < 2*W v :=
    ((tt_signed_index_iff y hy0 _).mp rfl v).1
  have he (v : V) : a₀ (z+y) v = a₀ z v + a₀ y v := by simp [arch]
  have ht' (v : V) : a₀ (-z/y) v = -a₀ z v / a₀ y v := by simp [arch]
  have hpos (v : V) : 0 < a₀ (z+y) v :=
    (div_pos hY (zero_lt_one.trans_le hH)).trans_le (hα v).1
  have hn : a₀ z b*a₀ y b < 0 := by
    rcases tt_inactive_signs z y hz0 hy0 b (hpos b) hi with h1|h1
    · exact mul_neg_of_pos_of_neg h1.1 h1.2
    · exact mul_neg_of_neg_of_pos h1.1 h1.2
  have hgb : g b ≤ R*K^(-(B+14)) := by
    unfold g
    rw [ht']
    exact hdec K _ _ _ _ _ hk (hh b) hn (by rw [← he]; exact hpos b) (hu b) (hw b) hcut
  have hG := hgeom T H U W (z+y) z y ht hH (fun v => (hα v).1) hz hy hz0 hy0 rfl hu hw
  have hf (v : V) : 0 ≤ f v := by unfold f g; split <;> positivity
  have hprod : (∏ v, f v)^4 * (∏ v, r v) ≤ (1+A)^d := by
    rw [← prod_pow,← prod_mul_distrib,← card_univ,← prod_const]
    apply prod_le_prod
    · intro v _
      have h1 : 0 < U v := side_pos _
      have h2 : 0 < W v := side_pos _
      unfold r
      positivity
    intro v _
    have h1 : 0 < U v := side_pos _
    have h2 : 0 < W v := side_pos _
    by_cases hv : v = b
    · rw [show f v = 1 from if_pos hv,one_pow,one_mul]
      exact ((div_le_one (by positivity : 0 < max (U v) (W v))).mpr
        ((min_le_left _ _).trans (le_max_left _ _))).trans (le_add_of_nonneg_right ha)
    have ht1 : 1 ≤ 2*(h v:ℝ) := by
      have : 2 ≤ (h v:ℝ) := by exact_mod_cast hh v
      linarith
    have hb : g v^4 * (2*(h v:ℝ))^2 * r v * L v^8 ≤ A := by
      unfold g
      rw [ht']
      exact tt_line_box _ _ _ _ Y H _ (hh v) hY hH (by rw [← he]; exact hpos v)
        (by rw [← he]; exact (hα v).2) h1 h2 (hu v).1 (hw v).1 (hG.1 v)
    rw [show f v = g v from if_neg hv]
    have hnn : 0 ≤ g v^4*r v := by unfold r; positivity
    exact (le_mul_of_one_le_right hnn (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ ht1 (n:=2)) (one_le_pow₀ (show 1 ≤ L v from le_max_left _ _) (n:=8)))).trans
      ((le_of_eq (by ring)).trans (hb.trans (le_add_of_nonneg_left zero_le_one)))
  have hd' : ttBoxStretch T U W ≤ 2*K^6 := (tt_retained_stretch K T (z,y) hd).le
  have hD : 0 < ttBoxStretch T U W := prod_pos fun _ _ => zero_lt_one.trans_le (le_max_left _ _)
  have hx : T*ttBoxStretch T U W ≤ 2*K^7 :=
    (mul_le_mul htk hd' hD.le hk0.le).trans_eq (by ring)
  have hrho : c^2/(T*ttBoxStretch T U W)^2 ≤ ∏ v, r v := hG.2.2.2.2.2.2.2
  let Z := ∏ v, f v
  have h4 : Z^4 ≤ Q*K^14 := by
    have hl := (div_le_div_of_nonneg_left (sq_nonneg c) (by positivity)
      (pow_le_pow_left₀ (by positivity) hx 2)).trans hrho
    have h := (mul_le_mul_of_nonneg_left hl (show 0 ≤ Z^4 by positivity)).trans hprod
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at h
    unfold Q
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact h.trans_eq (by ring)
  have hZ : Z ≤ (1+Q)*K^14 := by
    rcases le_total Z 1 with h|h
    · exact h.trans (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hk))
    · exact (le_self_pow₀ h (by decide : 4 ≠ 0)).trans (h4.trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  have hz' : ∏ v, g v = g b * Z := by
    unfold Z
    rw [← mul_prod_erase _ g (mem_univ b),← mul_prod_erase _ f (mem_univ b),
      show f b = 1 from if_pos rfl,one_mul]
    exact congrArg (g b * ·) (prod_congr rfl fun v hv => (if_neg (mem_erase.mp hv).1).symm)
  rw [norm_prod]
  change ∏ v, g v ≤ _
  rw [hz']
  refine (mul_le_mul hgb hZ (prod_nonneg fun v _ => hf v) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← Real.rpow_natCast K 14,← Real.rpow_add hk0]
  push_cast
  ring_nf

variable (μ : Measure ℝˣ) [μ.IsHaarMeasure]
    (hm : μ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (E : Finset (FinitePlace F)) (f : LocalTests F) (ν : ∀ w : E, Measure (fieldAt w.val)ˣ)
    [∀ w : E, (ν w).IsHaarMeasure] (mass : ∀ w : E, ν w (Units.val ⁻¹' unitShell w.val) = 1)
include hm mass

theorem tt_inactive_sum (S : Set (Ideal (𝓞 F))) (C L : Ideal (𝓞 F))
    (hc : C ≠ 0) (hl : L ≠ 0) (H B : ℝ) (hH : 1 ≤ H) :
    let I := (1:J)/(L:J)
    ∃ M : ℝ, 0 < M ∧ ∀ (T : ℝ) (h : V → ℕ), 1 ≤ T → (∀ v, 2 ≤ h v) →
    let Y := T^(1/(d:ℝ))
    let K := ∏ v, 2*(h v:ℝ)
    T ≤ K^(2/3:ℝ) →
    ∀ P : F × F → Prop, (∀ x, P x →
      x.1 ∈ groupOf I ∧ x.2 ∈ groupOf I ∧ x.1 ≠ 0 ∧ x.2 ≠ 0 ∧
      ∀ v, Y/H ≤ a₀ (x.1+x.2) v ∧ a₀ (x.1+x.2) v ≤ H*Y) →
    ∀ r : Finset (F × F), (∀ x, x ∈ r ↔ P x ∧ 2^(ttPartitionKey T x).1 ≤ K^6) →
    ∀ A : F → ℂ, (∀ x, ‖A x‖ ≤ 1) →
      let u := fun x : F × F => A (x.1+x.2) * ttStrataValue E f ν x.1 x.2
      let g := (setOf P).indicator (ttRegularWeighted S C μ h T u)
      (∑ x ∈ r.filter (ttBadInactive h K), ‖g x‖) ≤ M*K^(-B) := by
  intro I
  let m : ℕ := 14*d
  obtain ⟨R,hR,hcard⟩ := tt_retained_count I
  obtain ⟨A₀,hA₀,hreal⟩ := tt_inactive_lines I H (B+m+21) hH
  obtain ⟨Z,hZ,hex⟩ := tt_exceptional_growth I E f ν mass 1 zero_lt_one
  let N := 2^d * (Ideal.absNorm L:ℝ)
  let Q := 1+divisorCost F 1*N*2
  have hn : 0 ≤ N := by unfold N; positivity
  have hq : 0 ≤ divisorCost F 1 := by unfold divisorCost lossBase; positivity
  have hQ : 0 < Q := by unfold Q; positivity
  refine ⟨R*(Z*2*(Q*Q*A₀)),by positivity,?_⟩
  intro T h ht hh Y K htk P hP r hr A hA u g
  have hk : 1 ≤ K := by
    unfold K
    simpa only [prod_const_one] using prod_le_prod (s:=univ) (f:=fun _ : V => (1:ℝ))
      (g:=fun v => 2*(h v:ℝ)) (fun _ _ => zero_le_one) (fun v _ => by
        have hv : 2 ≤ (h v:ℝ) := by exact_mod_cast hh v
        change (1:ℝ) ≤ 2 * (h v:ℝ)
        linarith)
  have hk0 := zero_lt_one.trans_le hk
  have ht0 := zero_lt_one.trans_le ht
  have htk' := htk.trans ((Real.rpow_le_rpow_of_exponent_le hk
    (by norm_num : (2:ℝ)/3 ≤ 1)).trans_eq (Real.rpow_one K))
  let s := r.filter (ttBadInactive h K)
  have hs : (s.card:ℝ) ≤ R*K^m := by
    refine hcard K T s hk ht htk' ?_
    intro p hp
    obtain ⟨hx,hd⟩ := (hr p).mp (mem_filter.mp hp).1
    obtain ⟨hz,hy,hz0,hy0,_⟩ := hP p hx
    exact ⟨hz,hy,hz0,hy0,hd⟩
  have hb (p : F × F) (hp : p ∈ s) :
      ‖g p‖ ≤ Z*2*K^7 * ((Q*K^7)*(Q*K^7)*(A₀*K^(-(B+m+21)))) := by
    obtain ⟨hp',hbad⟩ := mem_filter.mp hp
    obtain ⟨hx,hd⟩ := (hr p).mp hp'
    obtain ⟨hz,hy,hz0,hy0,ha⟩ := hP p hx
    let U := fun v => side ((ttSignedIndex p.1).1 v)
    let W := fun v => side ((ttSignedIndex p.2).1 v)
    have hu (v : V) : |a₀ p.1 v| < 2*U v := (((tt_signed_index_iff _ hz0 _).mp rfl v).1).2
    have hw (v : V) : |a₀ p.2 v| < 2*W v := (((tt_signed_index_iff _ hy0 _).mp rfl v).1).2
    have hD : 0 < ttBoxStretch T U W := prod_pos fun _ _ => zero_lt_one.trans_le (le_max_left _ _)
    have hd' : ttBoxStretch T U W ≤ 2*K^6 := (tt_retained_stretch K T p hd).le
    have hvol : T*ttBoxStretch T U W ≤ 2*K^7 :=
      (mul_le_mul htk' hd' hD.le hk0.le).trans_eq (by ring)
    have he : ‖u p‖ ≤ Z*2*K^7 := by
      unfold u
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hA _)).trans ?_
      have he' := hex T U W _ _ ht hz hy hz0 hy0 hu hw
      rw [Real.rpow_one] at he'
      exact he'.trans ((mul_le_mul_of_nonneg_left hvol hZ.le).trans_eq (by ring))
    have hdiv (x : F) (hm' : x ∈ groupOf I) (hx0 : x ≠ 0)
        (hv : ∀ v, |a₀ x v| < 2*max (U v) (W v)) :
        ‖ttDivisorAway S (spanSingleton (𝓞 F)⁰ x/(C:J))‖ ≤ Q*K^7 := by
      have h := tt_divisor_box S C L hc hl x hx0 hm' (ε:=1) zero_lt_one T U W ht hv
      rw [Real.rpow_one] at h
      refine h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvol hn) hq).trans ?_)
      unfold Q
      linarith [show 0 < K^7 by positivity]
    have h1 := hdiv _ hz hz0 (fun v => (hu v).trans_le
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
    have h2 := hdiv _ hy hy0 (fun v => (hw v).trans_le
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))
    have hne : p.1+p.2 ≠ 0 := by
      intro e
      have hY : 0 < Y := by unfold Y; positivity
      have hv := (div_pos hY (zero_lt_one.trans_le hH)).trans_le (ha (Classical.arbitrary V)).1
      simp [e,arch] at hv
    have h3 := hreal h T K _ _ hk ht htk' hh hz hy hz0 hy0 ha hd hbad
    unfold g
    rw [Set.indicator_of_mem (show p ∈ setOf P from hx)]
    unfold ttRegularWeighted
    dsimp only
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0,
      norm_mul,norm_mul,norm_mul,norm_mul,tt_regular_real_line μ hm h hh _ _ hz0 hy0 hne]
    unfold u at he
    rw [norm_mul] at he
    refine (div_le_self (by positivity) ht).trans ?_
    exact mul_le_mul he (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
      h3 (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
  refine (sum_le_card_nsmul _ _ _ hb).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq ?_
  have hpow : K^m * K^21 * K^(-(B+m+21)) = K^(-B) := by
    rw [← Real.rpow_natCast K m,← Real.rpow_natCast K 21,← Real.rpow_add hk0,← Real.rpow_add hk0]
    push_cast
    ring_nf
  rw [← hpow]
  ring

end QuadraticTwists.Hilbert.Hecke
