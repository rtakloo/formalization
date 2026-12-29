import HilbertTTNarrowClasses
import HilbertTTBoxCounting
import HilbertMollifierReciprocal

/-! §29, v1 lines 6818–6821 ("... which suffices by the ideal count") and
the same count used with \eqref{individual}, lines 6822–6834. The number
of nonzero integral ideals of norm at most Y is O(Y) for a totally real
field. Each ideal is sent to its narrow class representative C and a
totally positive balanced generator of C·I. This generator lies in the
lattice C inside a box of volume ≪ N(C)·Y, the map is injective, and
lattice points in boxes are counted by F's box bound. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Oscillation
open scoped Classical nonZeroDivisors
set_option maxHeartbeats 4000000

theorem ideal_linear_count (F : Type) [Field F] [NumberField F] [IsTotallyReal F] :
    ∃ J₀ : ℝ, 0 ≤ J₀ ∧ ∀ Y : ℝ, 1 ≤ Y →
      ((awayIdeals (F:=F) ∅ Y).card:ℝ) ≤ J₀ * Y := by
  obtain ⟨T,B,C,α,hB,hT,hsel⟩ := tt_narrow_selection F
  choose Cc hCc hbox using fun c : Ideal (𝓞 F) =>
    tt_lattice_box (c : FractionalIdeal (𝓞 F)⁰ F)
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hd : (Fintype.card (InfinitePlace F) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let M : ℝ := ∑ c ∈ T, (Ideal.absNorm c : ℝ)
  have hM : 0 ≤ M := sum_nonneg fun c _ => Nat.cast_nonneg _
  have hterm (c : Ideal (𝓞 F)) :
      0 ≤ 1 + Cc c * (B ^ Fintype.card (InfinitePlace F) * M) :=
    add_nonneg zero_le_one (mul_nonneg (hCc c).le (mul_nonneg (pow_nonneg hB0 _) hM))
  refine ⟨(T.card:ℝ) * ∑ c ∈ T, (1 + Cc c * (B ^ Fintype.card (InfinitePlace F) * M)),
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun c _ => hterm c),?_⟩
  intro Y hY
  have hY0 : 0 ≤ Y := zero_le_one.trans hY
  have hMY : 0 ≤ M * Y := mul_nonneg hM hY0
  let L : ℝ := B * (M * Y) ^ (1 / (Fintype.card (InfinitePlace F) : ℝ))
  have hL : 0 ≤ L := mul_nonneg hB0 (Real.rpow_nonneg hMY _)
  have hLd : L ^ Fintype.card (InfinitePlace F) =
      B ^ Fintype.card (InfinitePlace F) * M * Y := by
    change (B * (M * Y) ^ (1 / (Fintype.card (InfinitePlace F) : ℝ))) ^
      Fintype.card (InfinitePlace F) = _
    rw [mul_pow,← Real.rpow_natCast ((M * Y) ^ (1 / (Fintype.card (InfinitePlace F) : ℝ))),
      ← Real.rpow_mul hMY,one_div_mul_cancel hd,Real.rpow_one,mul_assoc]
  choose s hs hcard using fun c : Ideal (𝓞 F) =>
    hbox c (fun _ => 0) (fun _ => L) (fun _ => hL)
  let mkD : ∀ a : Ideal (𝓞 F), a ≠ ⊥ → (Ideal (𝓞 F))⁰ :=
    fun a h => ⟨a,mem_nonZeroDivisors_iff_ne_zero.mpr h⟩
  let g : Ideal (𝓞 F) → Ideal (𝓞 F) × F := fun a =>
    if h : a ≠ ⊥ then (C (mkD a h),α (mkD a h)) else (⊥,0)
  have maps : ∀ a ∈ awayIdeals (F:=F) ∅ Y, g a ∈ T ×ˢ T.biUnion s := by
    intro a ha
    obtain ⟨h0,hn,_⟩ := (awayIdeals_mem a).mp ha
    have hC : C (mkD a h0) ∈ T := (hsel (mkD a h0)).1
    have hα : FractionalIdeal.spanSingleton (𝓞 F)⁰ (α (mkD a h0)) =
        ((C (mkD a h0) * a : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) := (hsel (mkD a h0)).2.1
    have e : g a = (C (mkD a h0),α (mkD a h0)) := dif_pos h0
    rw [e]
    refine mem_product.mpr ⟨hC,mem_biUnion.mpr ⟨_,hC,(hs _ _).mpr ⟨?_,?_⟩⟩⟩
    · have h1 : α (mkD a h0) ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (α (mkD a h0)) :=
        FractionalIdeal.mem_spanSingleton_self _ _
      rw [hα] at h1
      exact (FractionalIdeal.coeIdeal_le_coeIdeal F).mpr Ideal.mul_le_right h1
    · intro v
      have hp : 0 < arch IsTotallyReal.isReal (α (mkD a h0)) v := ((hsel (mkD a h0)).2.2 v).1
      have hu : arch IsTotallyReal.isReal (α (mkD a h0)) v ≤
          B * ((Ideal.absNorm (C (mkD a h0) * a):ℝ) ^
            (1 / (Fintype.card (InfinitePlace F) : ℝ))) := ((hsel (mkD a h0)).2.2 v).2.2
      refine ⟨hp.le,?_⟩
      change _ ≤ (0:ℝ) + L
      rw [zero_add]
      refine hu.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by positivity)) hB0)
      rw [map_mul,Nat.cast_mul]
      exact mul_le_mul (single_le_sum (f := fun c : Ideal (𝓞 F) => (Ideal.absNorm c : ℝ))
        (fun c _ => Nat.cast_nonneg _) hC) hn (Nat.cast_nonneg _) hM
  have inj : Set.InjOn g (awayIdeals (F:=F) ∅ Y : Set (Ideal (𝓞 F))) := by
    intro a ha b hb hab
    obtain ⟨ha0,_,_⟩ := (awayIdeals_mem a).mp (mem_coe.mp ha)
    obtain ⟨hb0,_,_⟩ := (awayIdeals_mem b).mp (mem_coe.mp hb)
    have ea : g a = (C (mkD a ha0),α (mkD a ha0)) := dif_pos ha0
    have eb : g b = (C (mkD b hb0),α (mkD b hb0)) := dif_pos hb0
    rw [ea,eb] at hab
    obtain ⟨h1,h2⟩ := Prod.mk.inj hab
    have ka : FractionalIdeal.spanSingleton (𝓞 F)⁰ (α (mkD a ha0)) =
        ((C (mkD a ha0) * a : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) := (hsel (mkD a ha0)).2.1
    have kb : FractionalIdeal.spanSingleton (𝓞 F)⁰ (α (mkD b hb0)) =
        ((C (mkD b hb0) * b : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) := (hsel (mkD b hb0)).2.1
    rw [h2] at ka
    have h4 : C (mkD a ha0) * a = C (mkD b hb0) * b :=
      FractionalIdeal.coeIdeal_injective (K := F) (ka.symm.trans kb)
    rw [h1] at h4
    exact mul_left_cancel₀ (hT _ (hsel (mkD b hb0)).1) h4
  have h1 : ((awayIdeals (F:=F) ∅ Y).card:ℝ) ≤ (T.card:ℝ) * ((T.biUnion s).card:ℝ) := by
    have h := Finset.card_le_card_of_injOn g maps inj
    rw [Finset.card_product] at h
    exact_mod_cast h
  have h2 : ((T.biUnion s).card : ℝ) ≤
      ∑ c ∈ T, (1 + Cc c * (B ^ Fintype.card (InfinitePlace F) * M)) * Y := by
    refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine sum_le_sum fun c _ => ?_
    have hc := hcard c
    simp only [prod_const,card_univ] at hc
    rw [hLd] at hc
    refine hc.trans ?_
    have hk : 0 ≤ Cc c * (B ^ Fintype.card (InfinitePlace F) * M) :=
      mul_nonneg (hCc c).le (mul_nonneg (pow_nonneg hB0 _) hM)
    have e : (1 + Cc c * (B ^ Fintype.card (InfinitePlace F) * M)) * Y =
        1 + Cc c * (B ^ Fintype.card (InfinitePlace F) * M * Y) + (Y - 1) := by ring
    rw [e]
    linarith
  refine h1.trans ?_
  rw [mul_assoc,sum_mul]
  exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

end QuadraticTwists.Hilbert.Hecke
