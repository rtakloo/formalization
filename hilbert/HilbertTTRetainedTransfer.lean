import HilbertTTDyadicPartition
import HilbertTTShiftProduct

/-! §27 lines 6196–6215. Retain the entire shell that straddles
K^6. Use the same colors on every retained box and the same dual
coefficient for all restrictions of a given ideal block. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Oscillation Boxes MeasureTheory
open scoped Classical nonZeroDivisors
attribute [local instance] localMeas localBorel localProper
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "a₀" => arch IsTotallyReal.isReal
local notation "d" => Fintype.card (InfinitePlace F)
local notation "R" => 𝓞 F
local notation "D" => (Ideal (𝓞 F))⁰
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 150000

theorem tt_retained_stretch (K T : ℝ) (p : F × F)
    (h : 2^(ttPartitionKey T p).1 ≤ K^6) :
    ttShapeStretch T (ttPartitionKey T p).2 < 2*K^6 := by
  have he := (tt_partition_key_iff T p (ttPartitionKey T p).1 (ttPartitionKey T p).2).mp rfl
  exact he.2.2.trans_le (mul_le_mul_of_nonneg_left h (by norm_num))

theorem tt_retained_cutoff (I : J) (C K : ℝ) (hc : 0 < C)
    (hk : 1 + C * 2^d * 2^7 ≤ K) :
    ∃ B : ℕ, (B:ℝ) ≤ K^(8:ℝ) ∧
    ∀ (T : ℝ) (p : F × F), 1 ≤ T → T ≤ K^(2/3:ℝ) →
      p.1 ∈ groupOf I → p.2 ∈ groupOf I → p.1 ≠ 0 → p.2 ≠ 0 →
      2^(ttPartitionKey T p).1 ≤ K^6 →
      ttStrataPoint I C B p.1 ∧ ttStrataPoint I C B p.2 := by
  have hk1 : 1 ≤ K := by linarith [show 0 < C * 2^d * 2^7 by positivity]
  have hk0 := zero_lt_one.trans_le hk1
  let B := ⌈C * 2^d * (2*K)^7⌉₊
  have hb : (B:ℝ) ≤ K^(8:ℝ) := by
    have h7 : 1 ≤ K^7 := one_le_pow₀ hk1
    have h := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ K^7)
    have he : (B:ℝ) < C * 2^d * (2*K)^7 + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [show (8:ℝ) = (↑(8:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    linarith
  refine ⟨B,hb,?_⟩
  intro T p ht htu hz hy hz0 hy0 h
  let U := fun v => side ((ttSignedIndex p.1).1 v)
  let W := fun v => side ((ttSignedIndex p.2).1 v)
  have hd : ttBoxStretch T U W ≤ (2*K)^6 := by
    refine (tt_retained_stretch K T p h).le.trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have htu' := htu.trans (Real.rpow_le_rpow hk0.le (by linarith : K ≤ 2*K) (by norm_num))
  have aux (x : F) (hx : ∀ v, |a₀ x v| < 2*max (U v) (W v)) :
      C * (∏ v, |a₀ x v|) ≤ (B:ℝ) := by
    have hn := tt_box_norm (2*K) T U W x (by linarith) ht htu' hd hx
    refine (mul_le_mul_of_nonneg_left hn hc.le).trans ?_
    rw [← mul_assoc]
    exact Nat.le_ceil _
  have hu (x : F) (hx : x ≠ 0) (v : V) := (((tt_signed_index_iff x hx _).mp rfl v).1).2
  exact ⟨⟨hz,hz0,aux _ (fun v => (hu _ hz0 v).trans_le
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))⟩,
    ⟨hy,hy0,aux _ (fun v => (hu _ hy0 v).trans_le
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))⟩⟩

variable (I : FractionalIdeal (𝓞 F)⁰ F) (E : Finset (FinitePlace F))
variable (f : LocalTests F) (ν : ∀ w : E, Measure (fieldAt w.val)ˣ)

theorem tt_retained_transfer (hf : ∀ w : E, IsLocallyConstant (f.test w.val))
    [∀ w : E, (ν w).IsHaarMeasure] (mass : ∀ w : E, ν w (Units.val ⁻¹' unitShell w.val) = 1) :
    ∃ (K₀ P : ℝ) (n : E → ℕ), 1 ≤ K₀ ∧ 0 ≤ P ∧ (∀ w, 0 < n w) ∧ Finite (ttLabels E n) ∧
    ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 ≤ L ∧
    ∀ K : ℝ, K₀ ≤ K → ∃ B : ℕ, ∃ b : F → ttColors E B n, (B:ℝ) ≤ K^(8:ℝ) ∧
    ∀ (C : D → Ideal R) (α : D → F) (c : Ideal R) (T X : ℝ) (U : D → ℂ),
      c ≠ 0 → 1 ≤ T → T ≤ K^(2/3:ℝ) →
      (∀ m : D, FractionalIdeal.spanSingleton R⁰ (α m) = (↑(C m * m.val) : J)) →
    ∃ A : F → ℂ, (∀ x, ‖A x‖ ≤ 1) ∧
      (∀ x, A x ≠ 0 → ∃ m, ttInBlock C c E T X m ∧ α m = x) ∧
      (∀ m, ttInBlock C c E T X m → A (α m) = ttDualWeight T m (U m)) ∧
      (∀ t : Finset D, (∀ m ∈ t, ttInBlock C c E T X m) →
        (∑ m ∈ t, A (α m) * U m) =
          ((T * ∑ m ∈ t, ‖U m‖ / (Ideal.absNorm m.val:ℝ) : ℝ) : ℂ)) ∧
      ∀ (s : Finset (F × F)) (g : F × F → ℂ) (M : ℝ), 0 ≤ M →
      (∀ p ∈ s, A (p.1+p.2) ≠ 0 →
        p.1 ∈ groupOf I ∧ p.2 ∈ groupOf I ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
        2^(ttPartitionKey T p).1 ≤ K^6) →
      (∀ i j : ttColors E B n,
        ‖∑ p ∈ s.filter (fun p => b p.1 = i ∧ b p.2 = j), A (p.1+p.2) * g p‖ ≤ M) →
      ‖∑ p ∈ s, A (p.1+p.2) * (ttStrataValue E f ν p.1 p.2 * g p)‖ ≤
        P * ((Nat.log 2 B:ℝ)+1)^(4*E.card) * M ∧
      P * ((Nat.log 2 B:ℝ)+1)^(4*E.card) * M ≤ L * K^ε * M := by
  obtain ⟨H,P,n,hh,hp,hn,hfin,h⟩ := tt_strata_uniform I E f ν hf mass
  have h₀ : 1 ≤ 1 + H * 2^d * 2^7 := le_add_of_nonneg_right (by positivity)
  refine ⟨_,P,n,h₀,hp,hn,hfin,?_⟩
  intro ε he
  obtain ⟨L,hl,hb⟩ := h 8 ε (by norm_num) he
  refine ⟨L,hl,?_⟩
  intro K hk
  obtain ⟨B,hB,hcut⟩ := tt_retained_cutoff I H K hh hk
  obtain ⟨b,hb'⟩ := hb B
  refine ⟨B,b,hB,?_⟩
  intro C α c T X U hc ht htu hg
  obtain ⟨A,ha,hsupp,hdual,hsum⟩ := tt_shift_product C α c E T X hc ht hg U
  refine ⟨A,ha,fun x hx => (hsupp x hx).1,hdual,hsum,?_⟩
  intro s g M hm hs hsplit
  refine hb' K (fun w => (Ideal.absNorm w.val.maximalIdeal.asIdeal:ℝ)^
    (-(localExponent c w.val:ℝ))) s A g M (h₀.trans hk) hB hm ?_ hsplit
  intro p hps hA
  obtain ⟨hz,hy,hz0,hy0,hd⟩ := hs p hps hA
  obtain ⟨hz',hy'⟩ := hcut T p ht htu hz hy hz0 hy0 hd
  obtain ⟨⟨m,hm',heq⟩,hnorm⟩ := hsupp _ hA
  refine ⟨hz',hy',?_,hnorm⟩
  have hx : α m ≠ 0 := by
    apply (FractionalIdeal.spanSingleton_ne_zero_iff (S:=R⁰)).mp
    rw [hg,hm'.1]
    exact FractionalIdeal.coeIdeal_ne_zero.mpr (mul_ne_zero hc (nonZeroDivisors.coe_ne_zero m))
  intro he'
  have hyz := (div_eq_one_iff_eq hy0).mp he'
  apply hx
  rw [heq,← hyz,add_neg_cancel]

end QuadraticTwists.Hilbert.Hecke
