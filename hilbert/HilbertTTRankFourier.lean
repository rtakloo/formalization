import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-! §27 lines 6244–6249. The indicator of [0,L) on Z/(2L)
uses the positive frequency convention for its coefficients.
Reflect frequencies about zero before applying Jordan's inequality. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset ZMod AddChar Real
open scoped Classical
set_option maxHeartbeats 1300000

def ttRankCoeff (L : ℕ) [NeZero (2*L)] (j : ZMod (2*L)) : ℂ :=
  (∑ k ∈ range L, stdAddChar ((k : ZMod (2*L))*j)) / ((2*L:ℕ):ℂ)

theorem tt_rank_fourier (L : ℕ) [NeZero (2*L)] (x : ZMod (2*L)) :
    (∑ j, ttRankCoeff L j * stdAddChar (-(x*j))) = if x.val < L then 1 else 0 := by
  have h0 : 0 < 2*L := Nat.pos_of_ne_zero (NeZero.ne _)
  have h (t : ZMod (2*L)) : ∑ j, stdAddChar (t*j) =
      if t = 0 then ((2*L:ℕ):ℂ) else 0 := by
    split_ifs with he
    · simp only [he,zero_mul,map_zero_eq_one,sum_const,card_univ,ZMod.card,
        nsmul_eq_mul,mul_one]
    · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar _ he)
  have hk (k : ℕ) (hk : k ∈ range L) : (k:ZMod (2*L))-x = 0 ↔ k = x.val := by
    rw [sub_eq_zero]
    constructor
    · intro he
      have hlt : k < 2*L := by rw [mem_range] at hk; omega
      rw [← he,val_natCast_of_lt hlt]
    · rintro rfl
      exact natCast_zmod_val _
  simp only [ttRankCoeff,div_mul_eq_mul_div,← sum_div,sum_mul,← map_add_eq_mul,
    ← sub_eq_add_neg,← sub_mul]
  rw [sum_comm]
  simp_rw [h]
  rw [sum_congr (s₂:=range L) rfl (fun k hk' => if_congr (hk k hk') rfl rfl)]
  simp only [sum_ite_eq',mem_range]
  split <;> simp only [if_true,if_false,zero_div,div_self (show ((2*L:ℕ):ℂ) ≠ 0 by exact_mod_cast h0.ne')]

theorem tt_rank_chord {N : ℕ} [NeZero N] (j : ZMod N) (hj : 2*j.val ≤ N) :
    4*(j.val:ℝ) ≤ (N:ℝ)*‖stdAddChar j - 1‖ := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  let x := π*j.val/N
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ π/2 := by
    have h : 2*(j.val:ℝ) ≤ N := by exact_mod_cast hj
    unfold x
    rw [div_le_iff₀ hn]
    nlinarith [pi_pos]
  have he : stdAddChar j = Complex.exp (x*Complex.I+x*Complex.I) := by
    rw [stdAddChar_apply,toCircle_apply]
    unfold x
    push_cast
    congr 1
    ring
  have hsin : 2*|sin x| = ‖stdAddChar j-1‖ := by
    have e : (2:ℂ)*Complex.sin x =
        Complex.exp (-(x:ℂ)*Complex.I)*(1-stdAddChar j)*Complex.I := by
      rw [Complex.two_sin,he,mul_sub,mul_one,← Complex.exp_add]
      ring_nf
    have ee := congrArg norm e
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,← Complex.ofReal_neg,
      Complex.norm_exp_ofReal_mul_I,one_mul,norm_sub_rev,← Complex.ofReal_sin,
      Complex.norm_real,Real.norm_eq_abs] at ee
    simpa using ee
  rw [← hsin]
  have h := (Real.mul_le_sin hx hx').trans (le_abs_self _)
  have heq : 2/π*x = 2*j.val/N := by unfold x; field_simp; ring
  rw [heq,div_le_iff₀ hn] at h
  linarith

theorem tt_rank_geometric (L : ℕ) [NeZero (2*L)] (j : ZMod (2*L)) :
    ‖ttRankCoeff L j‖ * (((2*L:ℕ):ℝ) * ‖stdAddChar j - 1‖) ≤ 2 := by
  have hn : 0 < 2*L := Nat.pos_of_ne_zero (NeZero.ne _)
  have h (k : ℕ) : stdAddChar ((k:ZMod (2*L))*j) = stdAddChar j ^ k := by
    rw [← nsmul_eq_mul,map_nsmul_eq_pow]
  simp only [ttRankCoeff,h,norm_div,Complex.norm_natCast]
  rw [← mul_assoc,div_mul_cancel₀ _ (by exact_mod_cast hn.ne'),← norm_mul,geom_sum_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow,stdAddChar_apply,Circle.norm_coe,one_pow,norm_one]
  norm_num

theorem tt_rank_mirror {N : ℕ} [NeZero N] (j : ZMod N) :
    ‖stdAddChar (-j)-1‖ = ‖stdAddChar j-1‖ := by
  have h : ‖stdAddChar j‖ = 1 := Circle.norm_coe _
  rw [← mul_one ‖stdAddChar (-j)-1‖,← h,← norm_mul,sub_mul,
    ← map_add_eq_mul,neg_add_cancel,map_zero_eq_one,one_mul,norm_sub_rev]

theorem tt_rank_coeff_bound (L : ℕ) [NeZero (2*L)] (j : ZMod (2*L)) :
    ‖ttRankCoeff L j‖ ≤ ((j.val:ℝ)+1)⁻¹ + (((-j).val:ℝ)+1)⁻¹ := by
  by_cases hj : j = 0
  · subst j
    have hn : 0 < 2*L := Nat.pos_of_ne_zero (NeZero.ne _)
    simp only [ttRankCoeff,mul_zero,map_zero_eq_one,sum_const,card_range,nsmul_eq_mul,
      mul_one,norm_div,Complex.norm_natCast,val_zero,neg_zero,Nat.cast_zero,zero_add,inv_one]
    rw [div_le_iff₀ (by exact_mod_cast hn)]
    push_cast
    linarith
  have aux (k : ZMod (2*L)) (hk : k ≠ 0) (h : 2*k.val ≤ 2*L)
      (he : ‖stdAddChar k-1‖ = ‖stdAddChar j-1‖) :
      ‖ttRankCoeff L j‖ ≤ ((k.val:ℝ)+1)⁻¹ := by
    have h1 : 1 ≤ (k.val:ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt (ZMod.val_eq_zero k).mp hk)
    have hc := tt_rank_chord k h
    rw [he] at hc
    rw [← one_div,le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (show 2*((k.val:ℝ)+1) ≤
      ((2*L:ℕ):ℝ)*‖stdAddChar j-1‖ by linarith) (norm_nonneg (ttRankCoeff L j)),
      tt_rank_geometric L j]
  by_cases h : 2*j.val ≤ 2*L
  · exact (aux j hj h rfl).trans (le_add_of_nonneg_right (by positivity))
  haveI : NeZero j := ⟨hj⟩
  have h' : 2*(-j).val ≤ 2*L := by rw [ZMod.val_neg_of_ne_zero]; omega
  exact (aux _ (neg_ne_zero.mpr hj) h' (tt_rank_mirror j)).trans
    (le_add_of_nonneg_left (by positivity))

theorem tt_rank_l1 (L : ℕ) [NeZero (2*L)] :
    ∑ j, ‖ttRankCoeff L j‖ ≤ 2*(1+log ((2*L:ℕ):ℝ)) := by
  let f := fun j : ZMod (2*L) => ((j.val:ℝ)+1)⁻¹
  have h : (∑ j, f j) = (harmonic (2*L):ℝ) := by
    simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_add,Rat.cast_natCast,Rat.cast_one]
    apply sum_bij' (fun (j : ZMod (2*L)) _ => j.val) (fun k _ => (k:ZMod (2*L)))
    · exact fun j _ => mem_range.mpr (ZMod.val_lt _)
    · exact fun _ _ => mem_univ _
    · exact fun _ _ => natCast_zmod_val _
    · exact fun _ hk => val_natCast_of_lt (mem_range.mp hk)
    · intro j _
      simp [f]
  have hr : (∑ j, f (-j)) = ∑ j, f j :=
    Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
  refine (sum_le_sum (s:=univ) (fun j _ => tt_rank_coeff_bound L j)).trans ?_
  change (∑ j, (f j + f (-j))) ≤ _
  rw [sum_add_distrib,hr,h,two_mul (1+log ((2*L:ℕ):ℝ))]
  exact add_le_add (harmonic_le_one_add_log _) (harmonic_le_one_add_log _)

end QuadraticTwists.Hilbert.Hecke
