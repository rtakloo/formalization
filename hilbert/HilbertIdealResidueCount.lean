import HilbertTTZeta
import HilbertTTUniformLaurent
import HilbertIdealMertensTrace

/-! §28, v1 lines 6476–6483. Convert the integral norm coefficients
of K. Debaene, arXiv:1611.10103v2, Corollary 2 (first estimate, p. 3,
notation p. 2), to the exact ideal counts and residues of the traces.
We use only a field-dependent big-O at integral endpoints in degree ≥ 2.
The degree-one count below uses no asymptotic input. The translated
box argument for positivity does not use a zeta nonvanishing theorem.
The ray comparison uses the Euler products of §26, lines 5970–5988,
via HilbertTTZeta and HilbertTTTriangularProduct. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter Topology Real
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "I" => Ideal (𝓞 F)
set_option maxHeartbeats 800000

def idealNormFiber (F : Type) [Field F] [NumberField F] (k : ℕ) : Finset (Ideal (𝓞 F)) :=
  (Ideal.finite_setOf_absNorm_eq k).toFinset

theorem ideal_norm_fiber_mem (a : I) (k : ℕ) :
    a ∈ idealNormFiber F k ↔ Ideal.absNorm a = k := by
  simp [idealNormFiber]

/-- Group by positive norm. In particular the norm-zero fiber is never counted. -/
theorem ideal_count_fibers (F : Type) [Field F] [NumberField F] (Y : ℝ) :
    (awayIdeals (F:=F) ∅ Y).card =
      ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (idealNormFiber F k).card := by
  by_cases hy : 0 ≤ Y
  · have maps : Set.MapsTo (Ideal.absNorm : Ideal (𝓞 F) → ℕ) (awayIdeals (F:=F) ∅ Y)
        (Finset.Icc 1 ⌊Y⌋₊ : Finset ℕ) := by
      intro a ha
      obtain ⟨h0,hn,_⟩ := (awayIdeals_mem a).mp ha
      exact mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp h0),
        Nat.le_floor hn⟩
    rw [card_eq_sum_card_fiberwise maps]
    refine sum_congr rfl fun k hk => congrArg Finset.card ?_
    obtain ⟨h1,h2⟩ := mem_Icc.mp hk
    ext a
    rw [mem_filter,ideal_norm_fiber_mem,and_iff_right_iff_imp]
    intro ha
    refine (awayIdeals_mem _).mpr ⟨?_,ha.symm ▸ (Nat.le_floor_iff hy).mp h2,by simp⟩
    intro e
    rw [e,Ideal.absNorm_bot] at ha
    omega
  have h0 : awayIdeals (F:=F) ∅ Y = ∅ := by
    refine eq_empty_iff_forall_not_mem.mpr fun a ha => hy ?_
    exact (Nat.cast_nonneg _).trans ((awayIdeals_mem a).mp ha).2.1
  simp [h0,Nat.floor_of_nonpos (le_of_not_ge hy)]

theorem ideal_degree_one_span (h : Module.finrank ℚ F = 1) (k : ℕ) :
    Ideal.absNorm (Ideal.span {(k : 𝓞 F)}) = k := by
  rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 F)) k,
    Algebra.norm_algebraMap_of_basis (Module.Free.chooseBasis ℤ (𝓞 F)),
    ← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank,h,pow_one,Int.natAbs_natCast]

theorem ideal_degree_one_fiber (h : Module.finrank ℚ F = 1) (k : ℕ) (hk : 1 ≤ k) :
    idealNormFiber F k = {Ideal.span {(k : 𝓞 F)}} := by
  ext a
  rw [ideal_norm_fiber_mem,mem_singleton]
  refine ⟨fun ha => ?_,fun e => e.symm ▸ ideal_degree_one_span h k⟩
  have hd := Ideal.span_singleton_absNorm_le a
  rw [ha] at hd
  obtain ⟨b,hb⟩ := Ideal.dvd_iff_le.mpr hd
  have eq := ideal_degree_one_span h k
  rw [hb,map_mul,ha] at eq
  have he : Ideal.absNorm b = 1 :=
    Nat.eq_of_mul_eq_mul_left hk (eq.trans (mul_one k).symm)
  rw [Ideal.absNorm_eq_one_iff.mp he,← Ideal.one_eq_top,mul_one] at hb
  exact hb.symm

theorem ideal_degree_one_count (h : Module.finrank ℚ F = 1) (Y : ℝ) :
    (awayIdeals (F:=F) ∅ Y).card = ⌊Y⌋₊ := by
  rw [ideal_count_fibers]
  calc
    _ = ∑ _ ∈ Finset.Icc 1 ⌊Y⌋₊, 1 := sum_congr rfl fun k hk => by
      rw [ideal_degree_one_fiber h k (mem_Icc.mp hk).1,card_singleton]
    _ = _ := by simp [Nat.card_Icc]


/-- Endpoint interpolation costs at most |κ|, even at δ = 1. -/
theorem ideal_count_interpolate {κ A δ : ℝ} (hδ : δ ≤ 1) (hA : 0 ≤ A)
    (h : ∀ m : ℕ, 1 ≤ m →
      |(↑(∑ k ∈ Finset.Icc 1 m, (idealNormFiber F k).card) : ℝ) - κ*m|
        ≤ A * (m : ℝ)^(1-δ)) (Y : ℝ) (hY : 1 ≤ Y) :
    |((awayIdeals (F:=F) ∅ Y).card:ℝ) - κ*Y| ≤ (A+|κ|) * Y^(1-δ) := by
  have h0 := zero_le_one.trans hY
  have h1 := Nat.floor_le h0
  have h2 : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by simpa)
  rw [ideal_count_fibers,add_mul]
  refine (abs_sub_le _ (κ*(⌊Y⌋₊:ℝ)) _).trans (add_le_add ((h _ h2).trans ?_) ?_)
  · exact mul_le_mul_of_nonneg_left (rpow_le_rpow (Nat.cast_nonneg _) h1
      (sub_nonneg.mpr hδ)) hA
  rw [← mul_sub,abs_mul,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h1)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact le_trans (by linarith [Nat.lt_floor_add_one Y] : Y - (⌊Y⌋₊:ℝ) ≤ 1)
    (one_le_rpow hY (sub_nonneg.mpr hδ))

theorem ideal_count_limit (S : Set I) {κ A δ : ℝ} (hd : 0 < δ)
    (h : ∀ Y : ℝ, 1 ≤ Y →
      |((awayIdeals S Y).card:ℝ) - κ*Y| ≤ A * Y^(1-δ)) :
    Tendsto (fun Y : ℝ => ((awayIdeals S Y).card:ℝ) / Y) atTop (𝓝 κ) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have lim := (tendsto_rpow_neg_atTop hd).const_mul A
  rw [mul_zero] at lim
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
  filter_upwards [eventually_ge_atTop (1:ℝ)] with Y hY
  have hy := zero_lt_one.trans_le hY
  rw [Real.norm_eq_abs,div_sub' hy.ne',abs_div,abs_of_pos hy]
  apply (div_le_iff₀ hy).mpr
  rw [mul_assoc, ← Real.rpow_add_one hy.ne', add_comm (-δ), ← sub_eq_add_neg]
  simpa only [mul_comm κ Y] using h Y hY


local notation "P" => FinitePlace F

theorem ideal_residue_delete (E : Finset P) (κ : ℝ) :
    excludedResidue (removedPrimeIdeals E) κ = κ / zetaWW E := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_div,tt_deleted_residue]

/-- The limit for the *deleted Euler product* itself, on the real
approach to one used in the triangular terms. -/
theorem ideal_deleted_ray [IsTotallyReal F] (E : Finset P) {κ A δ : ℝ}
    (hd : 0 < δ) (ha : 0 ≤ A)
    (h : ∀ Y : ℝ, 1 ≤ Y → |ttIdealCount F Y - κ*Y| ≤ A*Y^(1-δ)) :
    Tendsto (fun x : ℝ => (x:ℂ) * ttDeletedZeta E (1+x)) (𝓝[>] 0)
      (𝓝 (excludedResidue (removedPrimeIdeals E) κ : ℂ)) := by
  let q := fun w : P => (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)
  have lim : Tendsto (fun x : ℝ => ∏ w ∈ E, (1-adjointPrimePower w (1+x))) (𝓝[>] 0)
      (𝓝 (∏ w ∈ E, (1-(q w)⁻¹))) := by
    refine tendsto_finset_prod _ fun w _ => ?_
    have hq : q w ≠ 0 := Nat.cast_ne_zero.mpr
      (mt Ideal.absNorm_eq_zero_iff.mp w.maximalIdeal.ne_bot)
    have c : Continuous (fun x : ℝ => 1 - q w ^ (-(1+(x:ℂ)))) := by
      apply continuous_const.sub
      exact (show Continuous (fun x : ℝ => -(1+(x:ℂ))) by fun_prop).const_cpow (.inl hq)
    simpa [adjointPrimePower,q,Complex.cpow_neg] using
      (c.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
  have eq : (∏ w ∈ E, (1-(q w)⁻¹)) = (↑(zetaWW E):ℂ)⁻¹ := by
    simp [zetaWW,Complex.ofReal_prod,prod_inv_distrib,q]
  rw [eq] at lim
  rw [← tt_deleted_residue,div_eq_mul_inv]
  refine ((tt_zeta_residue hd ha h).mul lim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hu : 1 < (1+(x:ℂ)).re := by simpa using (show 0 < x from hx)
  have hf := (tt_deleted_zeta (F:=F) ∅ _ hu).2.2
  rw [prod_empty,mul_one] at hf
  have hn : (∏ w ∈ E, (1-adjointPrimePower w (1+x))) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun w _ => sub_ne_zero.mpr fun e => ?_
    have hq := (adjoint_prime_decay w _ hu).2
    rw [← e,norm_one] at hq
    exact lt_irrefl _ hq
  rw [hf.unique (tt_deleted_zeta E _ hu).2.2,prod_inv_distrib,
    mul_assoc (x:ℂ),inv_mul_cancel_right₀ hn]

theorem ideal_count_degree (F : Type) [Field F] [NumberField F] :
    0 < 1 / (Module.finrank ℚ F : ℝ) ∧ 1 / (Module.finrank ℚ F : ℝ) ≤ 1 := by
  have h1 : 1 ≤ (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast (show 1 ≤ Module.finrank ℚ F from Module.finrank_pos)
  exact ⟨one_div_pos.mpr (zero_lt_one.trans_le h1),by rw [one_div]; exact inv_le_one_of_one_le₀ h1⟩

/-- Debaene's fixed-field estimate is needed only for degree at least
two, and only at positive integers. κ is the full finite zeta residue.
In degree one this picks the coefficient 1 and proves the floor bound. -/
theorem ideal_full_residue_count {κ : ℝ}
    (one : Module.finrank ℚ F = 1 → κ = 1)
    (coeff : 2 ≤ Module.finrank ℚ F → ∃ A : ℝ, 0 ≤ A ∧ ∀ m : ℕ, 1 ≤ m →
      |(↑(∑ k ∈ Finset.Icc 1 m, (idealNormFiber F k).card) : ℝ) - κ*m|
        ≤ A * (m : ℝ)^(1-1/(Module.finrank ℚ F : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 1 ≤ Y →
      |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ*Y| ≤ C*Y^(1-1/(Module.finrank ℚ F : ℝ)) := by
  by_cases h : Module.finrank ℚ F = 1
  · refine ⟨1,zero_le_one,fun Y hY => ?_⟩
    rw [ideal_degree_one_count h,one h,one_mul,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (zero_le_one.trans hY))),h]
    norm_num
    linarith [Nat.lt_floor_add_one Y]
  have hp : 0 < Module.finrank ℚ F := Module.finrank_pos
  obtain ⟨A,ha,hc⟩ := coeff (by omega)
  exact ⟨A+|κ|,add_nonneg ha (abs_nonneg _),
    ideal_count_interpolate (ideal_count_degree F).2 ha hc⟩


section Positive
open Oscillation
variable [IsTotallyReal F]
local notation "V" => InfinitePlace F

/- A small box around a positive rational integer contains no two
distinct associates. Indeed their quotient minus one would be an
algebraic integer of absolute norm strictly below one. -/
def idealRealMap (v : V) : 𝓞 F →+* ℝ :=
  (InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal v)).comp (algebraMap (𝓞 F) F)

theorem ideal_span_norm (a : 𝓞 F) :
    (Ideal.absNorm (Ideal.span {a}):ℝ) = ∏ v : V, |idealRealMap v a| := by
  change _ = ∏ v : V, |arch IsTotallyReal.isReal (a:F) v|
  rw [arch_norm,← Algebra.coe_norm_int,Ideal.absNorm_span_singleton]
  simp [Int.cast_natAbs]

theorem ideal_box_inj {a b : 𝓞 F} {u : ℝ} (hu : 0 < u)
    (ha : ∀ v : V, 3*u ≤ idealRealMap v a ∧ idealRealMap v a ≤ 5*u)
    (hb : ∀ v : V, 3*u ≤ idealRealMap v b ∧ idealRealMap v b ≤ 5*u)
    (he : Ideal.span {a} = Ideal.span {b}) : a = b := by
  have hd : a ∣ b := Ideal.mem_span_singleton.mp
    (he.symm ▸ Ideal.subset_span (Set.mem_singleton b))
  obtain ⟨c,rfl⟩ := hd
  by_cases h : c = 1
  · simp [h]
  have h0 : c-1 ≠ 0 := sub_ne_zero.mpr h
  have h1 : (1:ℝ) ≤ ∏ v : V, |idealRealMap v (c-1)| := by
    rw [← ideal_span_norm]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp h0))
  have h2 : (∏ v : V, |idealRealMap v (c-1)|) < 1 := by
    have hsmall (v : V) : |idealRealMap v (c-1)| < 1 := by
      obtain ⟨h3,h4⟩ := hb v
      rw [map_mul] at h3 h4
      rw [map_sub,map_one,abs_lt]
      obtain ⟨h5,_⟩ := ha v
      have h6 : 0 < idealRealMap v a := by linarith
      constructor
      · refine lt_of_mul_lt_mul_left ?_ h6.le
        linarith
      · refine lt_of_mul_lt_mul_left ?_ h6.le
        linarith
    have hn (v : V) : 0 < |idealRealMap v (c-1)| := by
      apply abs_pos.mpr
      change InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal v) ((c-1:𝓞 F):F) ≠ 0
      exact (map_ne_zero _).mpr (by exact_mod_cast h0)
    simpa using prod_lt_prod_of_nonempty (g:=fun _ => 1)
      (fun v _ => hn v) (fun v _ => hsmall v) univ_nonempty
  exact False.elim (not_lt.mpr h1 h2)

theorem ideal_lower_box (F : Type) [Field F] [NumberField F] [IsTotallyReal F] :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      n ^ Module.finrank ℚ F ≤
        (awayIdeals (F:=F) ∅ ((C*n)^Module.finrank ℚ F)).card := by
  let b := Module.Free.chooseBasis ℤ (𝓞 F)
  let B := fun v : InfinitePlace F => ∑ i, |idealRealMap v (b i)|
  obtain ⟨m,hm⟩ := exists_nat_gt (∑ v, B v)
  have hB (v) : 0 ≤ B v := sum_nonneg fun _ _ => abs_nonneg _
  have hm0 : 0 < (m:ℝ) := lt_of_le_of_lt (sum_nonneg fun v _ => hB v) hm
  refine ⟨5*m,by positivity,fun n hn => ?_⟩
  let T := Module.Free.ChooseBasisIndex ℤ (𝓞 F)
  let f := fun x : T → Fin n => (4:𝓞 F)*m*n + ∑ i, ((x i).val : 𝓞 F) * b i
  let u := (m:ℝ)*n
  have hu : 0 < u := mul_pos hm0 (by exact_mod_cast hn)
  have box (x : T → Fin n) (v : InfinitePlace F) :
      3*u ≤ idealRealMap v (f x) ∧ idealRealMap v (f x) ≤ 5*u := by
    have he : |∑ i, ((x i).val : ℝ) * idealRealMap v (b i)| ≤ u := by
      calc
        _ ≤ ∑ i, |((x i).val : ℝ) * idealRealMap v (b i)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, (n:ℝ) * |idealRealMap v (b i)| := by
          refine sum_le_sum fun i _ => ?_
          rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (x i).isLt.le) (abs_nonneg _)
        _ = B v * n := by rw [← mul_sum,mul_comm]
        _ ≤ u := mul_le_mul_of_nonneg_right
          ((single_le_sum (f:=B) (fun i _ => hB i) (mem_univ v)).trans hm.le) (Nat.cast_nonneg _)
    simp only [f,map_add,map_mul,map_natCast,map_sum,map_ofNat]
    rw [abs_le] at he
    unfold u at *
    constructor <;> linarith
  have hd : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyReal.nrComplexPlaces_eq_zero,add_zero,IsTotallyReal.finrank F]
  have hi : Function.Injective f := by
    intro x y he
    have e := add_left_cancel he
    have eq : (fun i => ((x i).val:ℤ)) = fun i => ((y i).val:ℤ) := by
      apply funext
      apply Fintype.linearIndependent_iffₛ.mp b.linearIndependent
      simpa only [zsmul_eq_mul,Int.cast_natCast] using e
    funext i
    exact Fin.ext (by exact_mod_cast congrFun eq i)
  have maps : ∀ x ∈ (univ : Finset (T → Fin n)),
      Ideal.span {f x} ∈ awayIdeals (F:=F) ∅ ((5*m*n:ℝ)^Module.finrank ℚ F) := by
    intro x _
    refine (awayIdeals_mem _).mpr ⟨?_,?_,by simp⟩
    · apply mt Ideal.span_singleton_eq_bot.mp
      intro h
      obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace F))
      have h3 := (box x v).1
      rw [h,map_zero] at h3
      linarith
    rw [ideal_span_norm]
    calc
      _ ≤ ∏ _ : InfinitePlace F, 5*u := prod_le_prod (fun _ _ => abs_nonneg _)
        (fun v _ => by rw [abs_of_pos (by linarith [(box x v).1])]; exact (box x v).2)
      _ = _ := by rw [prod_const,card_univ,hd]; unfold u; rw [mul_assoc]
  have ht := card_le_card_of_injOn (fun x => Ideal.span {f x}) maps
    (fun x _ y _ e => hi (ideal_box_inj hu (box x) (box y) e))
  simpa only [card_univ,Fintype.card_fun,Fintype.card_fin,T,
    ← Module.finrank_eq_card_chooseBasisIndex,RingOfIntegers.rank] using ht

/-- The counting coefficient is strictly positive, even without a
nonzero-residue or class number formula hypothesis. -/
theorem ideal_count_positive {κ : ℝ}
    (h : Tendsto (fun Y : ℝ => ((awayIdeals (F:=F) ∅ Y).card:ℝ) / Y) atTop (𝓝 κ)) :
    0 < κ := by
  obtain ⟨C,hC,lo⟩ := ideal_lower_box F
  let d := Module.finrank ℚ F
  have hd : 0 < d := Module.finrank_pos
  have ht : Tendsto (fun n : ℕ => (C*(n:ℝ))^d) atTop atTop :=
    (tendsto_pow_atTop hd.ne').comp (tendsto_natCast_atTop_atTop.const_mul_atTop hC)
  refine lt_of_lt_of_le (by positivity : 0 < (C^d)⁻¹) (ge_of_tendsto (h.comp ht) ?_)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change (C^d)⁻¹ ≤ ((awayIdeals (F:=F) ∅ ((C*(n:ℝ))^d)).card:ℝ) / (C*n)^d
  rw [le_div_iff₀ (by positivity),mul_pow C (n:ℝ) d,inv_mul_cancel_left₀ (by positivity)]
  have hncast := Nat.cast_le (α:=ℝ) |>.mpr (lo n hn)
  rw [Nat.cast_pow] at hncast
  simpa only [d,mul_pow] using hncast

/-- The full and deleted counts, the two approaches to the residue,
and the harmonic weight estimate use one and the same coefficient.
C is independent of the set E. -/
theorem ideal_count_normalized {κ : ℝ}
    (one : Module.finrank ℚ F = 1 → κ = 1)
    (coeff : 2 ≤ Module.finrank ℚ F → ∃ A : ℝ, 0 ≤ A ∧ ∀ m : ℕ, 1 ≤ m →
      |(↑(∑ k ∈ Finset.Icc 1 m, (idealNormFiber F k).card) : ℝ) - κ*m|
        ≤ A * (m : ℝ)^(1-1/(Module.finrank ℚ F : ℝ))) :
    let δ := 1/(Module.finrank ℚ F : ℝ)
    0 < δ ∧ δ ≤ 1 ∧ 0 < κ ∧
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ Y : ℝ, 1 ≤ Y → |ttIdealCount F Y - κ*Y| ≤ C*Y^(1-δ)) ∧
      ∀ E : Finset P,
        let k := excludedResidue (removedPrimeIdeals E) κ
        0 < k ∧ k = κ / zetaWW E ∧
        (∀ Y : ℝ, 0 < Y →
          |((awayIdeals (mixedPrimeSet E) Y).card:ℝ) - k*Y| ≤
            (2:ℝ)^(removedPrimeIdeals E).card * (C+|κ|) * Y^(1-δ)) ∧
        Tendsto (fun Y : ℝ => ((awayIdeals (mixedPrimeSet E) Y).card:ℝ) / Y)
          atTop (𝓝 k) ∧
        Tendsto (fun x : ℝ => (x:ℂ) * ttDeletedZeta E (1+x)) (𝓝[>] 0) (𝓝 (k:ℂ)) ∧
        ∃ B : ℝ, ∀ Y : ℝ, 1 ≤ Y →
          |idealHarmonic (mixedPrimeSet E) Y - k*log Y| ≤ B := by
  intro δ
  obtain ⟨hd,hu⟩ := ideal_count_degree F
  obtain ⟨C,hC,h⟩ := ideal_full_residue_count one coeff
  have hk := ideal_count_positive (ideal_count_limit ∅ hd h)
  obtain ⟨M,hm⟩ := ideal_mertens_of_count hk hd hu hC h
  refine ⟨hd,hu,hk,C,hC,h,?_⟩
  intro E k
  have hE : ∀ p ∈ removedPrimeIdeals E, p ≠ ⊥ ∧ p.IsPrime := by
    intro p hp
    apply adjoint_base_primes E p
    rwa [← removed_prime_set]
  have he := ideal_residue_delete E κ
  have he' : 0 < k := (div_pos hk (zero_lt_one.trans_le (zeta_bound E))).trans_eq he.symm
  have hdlt := away_count_error _ hE hd hu hC h
  rw [removed_prime_set] at hdlt
  refine ⟨he',he,hdlt,ideal_count_limit _ hd (fun Y hY => hdlt Y (zero_lt_one.trans_le hY)),
    ideal_deleted_ray E hd hC h,?_⟩
  refine ⟨exp (14 * (max M (log 2) + (removedPrimeIdeals E).card + 1)) *
    (|k| + 2^(removedPrimeIdeals E).card * (C+|κ|) +
      2^(removedPrimeIdeals E).card * (C+|κ|)/δ),?_⟩
  intro Y hY
  rw [← removed_prime_set]
  exact harmonic_estimate _ hE hd hu hC h hm Y hY

end Positive
end QuadraticTwists.Hilbert.Hecke
