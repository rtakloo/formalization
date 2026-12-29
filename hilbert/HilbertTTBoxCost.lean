import HilbertTTBoxCounting
import HilbertTTRealAmplitude
import HilbertWWDivisor

/-! §27, v1 lines 6172–6206. Bound the two good-place divisor factors
by integral ideals obtained from the fixed common lattice. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Oscillation FractionalIdeal
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "a₀" => arch IsTotallyReal.isReal
local notation "d" => Fintype.card (InfinitePlace F)
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
set_option maxHeartbeats 2000000

theorem tt_divisor_majorant (S : Set (Ideal (𝓞 F))) (D : J) (I : Ideal (𝓞 F))
    (hi : I ≠ 0) (hle : (I:J) ≤ D) {ε : ℝ} (he : 0 < ε) :
    ‖ttDivisorAway S D‖ ≤ divisorCost F ε * (Ideal.absNorm I : ℝ)^ε := by
  let X := (Ideal.absNorm I : ℝ)
  let r := heckeExponents (S:=∅) (K:=X) I
  let T := (univ : Finset (Places (F:=F) ∅ X)).image goodPlace
  let f := fun w : P => if w.maximalIdeal.asIdeal ∈ S then (1:ℂ) else
    ((FractionalIdeal.count F w.maximalIdeal D + 1).toNat : ℂ)
  have hfin : (Function.mulSupport f).Finite := by
    have h := FractionalIdeal.finite_factors D
    rw [Filter.eventually_cofinite] at h
    have h' := h.preimage (FinitePlace.equivHeightOneSpectrum (K:=F)).injective.injOn
    apply h'.subset
    intro w hw
    change ¬ FractionalIdeal.count F w.maximalIdeal D = 0
    intro hz
    apply hw
    simp [f,hz]
  have h1 : 1 ≤ X := by
    unfold X
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hi)
  have hindex : idealIndex r = I := full_index h1 le_rfl (by simp)
  have hbound (w : P) : ‖f w‖ ≤ (localExponent I w:ℝ)+1 := by
    have hc := count_mono F w.maximalIdeal (coeIdeal_ne_zero.mpr hi) hle
    rw [count_coe F w.maximalIdeal hi] at hc
    change _ ≤ (localExponent I w:ℤ) at hc
    unfold f
    split
    · rw [norm_one]; simp
    rw [Complex.norm_natCast]
    exact_mod_cast (show (FractionalIdeal.count F w.maximalIdeal D+1).toNat ≤ localExponent I w+1 by omega)
  have hg := divisor_global he r
  rw [hindex] at hg
  let U := hfin.toFinset ∪ T
  change ‖∏ᶠ w, f w‖ ≤ _
  rw [finprod_eq_prod_of_mulSupport_subset _ (s:=U) (by simp [U,Set.subset_def]; exact fun _ h => Or.inl h),norm_prod]
  refine (prod_le_prod (fun _ _ => norm_nonneg _) (fun w _ => hbound w)).trans ?_
  have hsub : T ⊆ U := subset_union_right
  rw [← prod_subset hsub (f:= fun w => (localExponent I w:ℝ)+1) (by
    intro w _ hw
    dsimp only
    rw [tt_omitted_degree ∅ X I hi le_rfl w ⟨by simp,hw⟩]
    simp)]
  unfold T
  rw [prod_image good_inj.injOn]
  exact hg

variable [IsTotallyReal F]

theorem tt_shift_divisor_bound (S : Set (Ideal (𝓞 F))) (C L : Ideal (𝓞 F))
    (hc : C ≠ 0) (hl : L ≠ 0) (z : F) (hz : z ≠ 0)
    (hm : z ∈ groupOf ((1:J)/(L:J))) {ε : ℝ} (he : 0 < ε) :
    ‖ttDivisorAway S (spanSingleton (𝓞 F)⁰ z / (C:J))‖ ≤
      divisorCost F ε * ((∏ v : V, |a₀ z v|) * (Ideal.absNorm L:ℝ))^ε := by
  have hL : (L:J) ≠ 0 := coeIdeal_ne_zero.mpr hl
  let Z := spanSingleton (𝓞 F)⁰ z
  have hZ : Z ≠ 0 := spanSingleton_ne_zero_iff.mpr hz
  have h1 : Z * (L:J) ≤ 1 := (le_div_iff_mul_le hL).mp (spanSingleton_le_iff_mem.mpr hm)
  obtain ⟨I,hI⟩ := le_one_iff_exists_coeIdeal.mp h1
  have hi : I ≠ 0 := coeIdeal_ne_zero.mp (hI.symm ▸ mul_ne_zero hZ hL)
  have hd : (I:J) ≤ Z / (C:J) := by
    apply (le_div_iff_mul_le (coeIdeal_ne_zero.mpr hc)).mpr
    rw [hI,mul_assoc]
    exact (FractionalIdeal.mul_le_mul_left
      (show (L:J)*(C:J) ≤ 1 by rw [← coeIdeal_mul]; exact coeIdeal_le_one) Z).trans_eq (mul_one Z)
  have hn := congrArg (FractionalIdeal.absNorm : J →*₀ ℚ) hI
  rw [coeIdeal_absNorm,map_mul,coeIdeal_absNorm,show Z = _ from rfl,
    FractionalIdeal.absNorm_span_singleton] at hn
  have hn' := congrArg (fun x : ℚ => (x:ℝ)) hn
  simp only [Rat.cast_natCast,Rat.cast_mul] at hn'
  rw [arch_norm,← hn']
  exact tt_divisor_majorant S _ I hi hd he


theorem tt_divisor_box (S : Set (Ideal (𝓞 F))) (C L : Ideal (𝓞 F))
    (hc : C ≠ 0) (hl : L ≠ 0) (x : F) (hx : x ≠ 0)
    (hm : x ∈ groupOf ((1:J)/(L:J))) {ε : ℝ} (he : 0 < ε)
    (T : ℝ) (U W : V → ℝ) (ht : 1 ≤ T)
    (hu : ∀ v, |a₀ x v| < 2 * max (U v) (W v)) :
    ‖ttDivisorAway S (spanSingleton (𝓞 F)⁰ x / (C:J))‖ ≤
      divisorCost F ε * (2^d * (Ideal.absNorm L:ℝ) * (T * ttBoxStretch T U W))^ε := by
  have ht0 := zero_lt_one.trans_le ht
  let Y := T ^ (1/(d:ℝ))
  have hY : 0 < Y := by unfold Y; positivity
  have hd : (d:ℝ) ≠ 0 := by positivity
  have hy : Y^d = T := by
    unfold Y
    rw [← Real.rpow_mul_natCast ht0.le,div_mul_cancel₀ _ hd,Real.rpow_one]
  have hvol : (∏ v, |a₀ x v|) ≤ 2^d * (T * ttBoxStretch T U W) := by
    have h (v : V) : |a₀ x v| ≤ 2*Y*max 1 (max (U v) (W v)/Y) := by
      rw [mul_assoc]
      exact (hu v).le.trans (mul_le_mul_of_nonneg_left
        ((div_le_iff₀' hY).mp (le_max_right _ _)) (by norm_num))
    have hh := prod_le_prod (s:=univ) (fun v _ => abs_nonneg (a₀ x v)) (fun v _ => h v)
    rw [prod_mul_distrib,prod_const,card_univ,mul_pow,hy,mul_assoc] at hh
    exact hh
  refine (tt_shift_divisor_bound S C L hc hl x hx hm he).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by unfold divisorCost lossBase; positivity)
  apply Real.rpow_le_rpow (mul_nonneg (prod_nonneg fun _ _ => abs_nonneg _) (by positivity)) _ he.le
  exact (mul_le_mul_of_nonneg_right hvol (Nat.cast_nonneg (Ideal.absNorm L))).trans_eq (by ring)

omit [IsTotallyReal F] [NumberField F] in
theorem tt_box_cost {ι : Type} (s : Finset ι) (g : ι → ℂ)
    (T K D ρ c B A Q : ℝ) (ht : 0 < T) (hk : 0 < K) (hd : 0 < D)
    (hc : 0 < c) (hb : 0 ≤ B) (ha : 0 ≤ A)
    (hs : (s.card:ℝ) ≤ B*T^2*D) (hr : c^2/(T*D)^2 ≤ ρ)
    (h : ∀ i ∈ s, ∃ R : ℂ, ‖g i‖*T ≤ Q*‖R‖ ∧ ‖R‖^4*K^2*ρ*D^8 ≤ A) :
    (∑ i ∈ s, ‖g i‖)^4 * K^2 * D^2 * c^2 ≤ B^4*Q^4*A*T^6 := by
  rcases s.eq_empty_or_nonempty with h0|hne
  · rw [h0,sum_empty,zero_pow (by decide : 4 ≠ 0),zero_mul,zero_mul,zero_mul]
    positivity
  obtain ⟨i,hi,hmax⟩ := s.exists_max_image (fun j => ‖g j‖) hne
  obtain ⟨R,hg,hR⟩ := h i hi
  have hsum : (∑ j ∈ s, ‖g j‖) ≤ B*T*D*Q*‖R‖ := by
    refine (sum_le_card_nsmul _ _ _ hmax).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans ?_
    calc
      _ = B*T*D*(‖g i‖*T) := by ring
      _ ≤ B*T*D*(Q*‖R‖) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = _ := by ring
  have hρ := (div_le_iff₀ (by positivity : 0 < (T*D)^2)).mp hr
  calc
    _ ≤ (B*T*D*Q*‖R‖)^4 * K^2 * D^2 * (ρ*(T*D)^2) := by
      have hn : 0 ≤ ∑ j ∈ s, ‖g j‖ := sum_nonneg fun _ _ => norm_nonneg _
      gcongr
    _ = B^4*Q^4*(‖R‖^4*K^2*ρ*D^8)*T^6 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by positivity)) (by positivity)


theorem tt_shift_box_cost (S : Set (Ideal (𝓞 F))) (C L : Ideal (𝓞 F))
    (hc : C ≠ 0) (hl : L ≠ 0) (H : ℝ) (hh : 1 ≤ H) :
    let I := (1:J)/(L:J)
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
    ∀ (T K ε A : ℝ) (U W : V → ℝ) (s : Finset (F × F)) (g R : F × F → ℂ),
    1 ≤ T → 0 < K → 0 < ε → 0 ≤ A →
    let Y := T^(1/(d:ℝ))
    let D := ttBoxStretch T U W
    let ρ := ∏ v, min (U v) (W v)/max (U v) (W v)
    let τ := fun x : F => ttDivisorAway S (spanSingleton (𝓞 F)⁰ x/(C:J))
    let Q := divisorCost F ε * (2^d * (Ideal.absNorm L:ℝ) * (T*D))^ε
    (∀ p ∈ s, p.1 ∈ groupOf I ∧ p.2 ∈ groupOf I ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
      (∀ v, Y/H ≤ a₀ (p.1+p.2) v ∧ a₀ (p.1+p.2) v ≤ H*Y) ∧
      (∀ v, U v ≤ |a₀ p.1 v| ∧ |a₀ p.1 v| < 2*U v) ∧
      (∀ v, W v ≤ |a₀ p.2 v| ∧ |a₀ p.2 v| < 2*W v) ∧
      ‖g p‖*T ≤ ‖τ p.1‖*‖τ p.2‖*‖R p‖ ∧ ‖R p‖^4*K^2*ρ*D^8 ≤ A) →
    (∑ p ∈ s, ‖g p‖)^4*K^2*D^2*c^2 ≤ B^4*(Q*Q)^4*A*T^6 := by
  intro I
  obtain ⟨B,hB,hcount⟩ := tt_pair_box I H hh
  obtain ⟨c,hc',hgeom⟩ := tt_dyadic_geometry I
  refine ⟨B,c,hB,hc',?_⟩
  intro T K ε A U W s g R ht hk he ha Y D ρ τ Q hs
  have ht0 := zero_lt_one.trans_le ht
  have hH := zero_lt_one.trans_le hh
  have hY : 0 < Y := by unfold Y; positivity
  have hd : 0 < D := prod_pos fun v _ => zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨b,hb,hcov⟩ := hcount T U W ht
  have hsub : s ⊆ b := by
    intro p hp
    obtain ⟨hz,hy,_,_,hα,hu,_⟩ := hs p hp
    apply hcov p.1 p.2 hz hy _ (fun v => (hu v).2)
    intro v
    rw [abs_of_pos ((div_pos hY hH).trans_le (hα v).1)]
    exact (hα v).2
  rcases s.eq_empty_or_nonempty with h0|hne
  · rw [h0,sum_empty,zero_pow (by decide : 4 ≠ 0),zero_mul,zero_mul,zero_mul]
    positivity
  obtain ⟨p,hp⟩ := hne
  obtain ⟨hz,hy,hz0,hy0,hα,hu,hw,_⟩ := hs p hp
  have hr := (hgeom T H U W _ p.1 p.2 ht hh (fun v => (hα v).1)
    hz hy hz0 hy0 rfl hu hw).2.2.2.2.2.2.2
  refine tt_box_cost s g T K D ρ c B A (Q*Q) ht0 hk hd hc' hB.le ha
    ((Nat.cast_le.mpr (card_le_card hsub)).trans hb) hr ?_
  intro i hi
  obtain ⟨hx,hw',hx0,hw0,_,hu',hv',hg,hR⟩ := hs i hi
  have h1 : ‖τ i.1‖ ≤ Q := tt_divisor_box S C L hc hl _ hx0 hx he T U W ht
    (fun v => (hu' v).2.trans_le (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
  have h2 : ‖τ i.2‖ ≤ Q := tt_divisor_box S C L hc hl _ hw0 hw' he T U W ht
    (fun v => (hv' v).2.trans_le (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))
  exact ⟨R i,hg.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)) (norm_nonneg _)),hR⟩

end QuadraticTwists.Hilbert.Hecke
