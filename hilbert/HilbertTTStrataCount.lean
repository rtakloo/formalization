import HilbertTTResidueFamily
import HilbertTTPrincipalShift
import Mathlib.Data.Nat.Log

/-! §27, v1 lines 6142–6146 and 6206–6209. Clear the fixed lattice
denominator before bounding prime orders. Count each coordinate
separately, then sum the estimates for the two independently filtered
coordinates without imposing any restriction on the sum coefficient. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Oscillation
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

theorem tt_exponent_log (w : FinitePlace F) (I : Ideal (𝓞 F)) (hi : I ≠ 0)
    (B : ℕ) (hb : Ideal.absNorm I ≤ B) :
    localExponent I w ≤ Nat.log 2 B := by
  have hd : w.maximalIdeal.asIdeal ^ localExponent I w ∣ I := by
    rw [← Associates.mk_le_mk_iff_dvd,Associates.mk_pow,
      Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hi)
        (Associates.irreducible_mk.mpr w.maximalIdeal.irreducible)]
    exact le_rfl
  have hn := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hi)
  have hp := Nat.le_of_dvd hn (map_dvd Ideal.absNorm hd)
  rw [map_pow] at hp
  have hq := NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  exact Nat.le_log_of_pow_le (by decide)
    ((Nat.pow_le_pow_left (show 2 ≤ Ideal.absNorm w.maximalIdeal.asIdeal by omega) _).trans
      (hp.trans hb))

theorem tt_cleared_order (w : FinitePlace F) (d x : F) (hd : d ≠ 0) (hx : x ≠ 0)
    (ha : ∃ a : 𝓞 F, (a:F) = d*x) (B : ℕ) (hb : (↑|Algebra.norm ℚ (d*x)| : ℝ) ≤ B) :
    ∃ j : Fin (Nat.log 2 B + 1), Valued.v (ttEmb w (d*x)) = ttVal (j.val:ℤ) := by
  obtain ⟨a,he⟩ := ha
  have hn : (a:F) ≠ 0 := he.symm ▸ mul_ne_zero hd hx
  have ha0 : a ≠ 0 := by intro h; exact hn (by simp [h])
  let I := Ideal.span ({a} : Set (𝓞 F))
  have hi : I ≠ 0 := mt Ideal.span_singleton_eq_bot.mp ha0
  have hI : Ideal.absNorm I ≤ B := by
    rw [← he,← Algebra.coe_norm_int] at hb
    rw [show I = Ideal.span ({a} : Set (𝓞 F)) from rfl,Ideal.absNorm_span_singleton]
    have h : |Algebra.norm ℤ a| ≤ (B:ℤ) := by exact_mod_cast hb
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  refine ⟨⟨_,Nat.lt_succ_of_le (tt_exponent_log w I hi B hI)⟩,?_⟩
  rw [← he,ttEmb,tt_principal_val w _ hn]
  have heI : FractionalIdeal.spanSingleton (𝓞 F)⁰ (a:F) =
      (I : FractionalIdeal (𝓞 F)⁰ F) := (FractionalIdeal.coeIdeal_span_singleton a).symm
  rw [heI,FractionalIdeal.count_coe F _ hi]
  rfl

variable (E : Finset (FinitePlace F))

abbrev ttOrders (B : ℕ) := E → Fin (Nat.log 2 B + 1)
abbrev ttColors (B : ℕ) (n : E → ℕ) := ttOrders E B × ttLabels E n
theorem tt_lattice_scales [IsTotallyReal F] (I : FractionalIdeal (𝓞 F)⁰ F) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ,
      ∃ d : ttOrders E B → ∀ w : E, fieldAt w.val,
        (∀ j w, d j w ≠ 0) ∧
        ∀ x ∈ groupOf I, x ≠ 0 →
          C * (∏ v, |arch IsTotallyReal.isReal x v|) ≤ B →
          ∃ j : ttOrders E B, ∀ w : E, ‖ttEmb w.val x / d j w‖ = 1 := by
  obtain ⟨a,ha,hi⟩ := clear_group I
  have hn : Algebra.norm ℚ a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
  refine ⟨(↑|Algebra.norm ℚ a| : ℝ),by positivity,?_⟩
  intro B
  have H (w : E) (i : Fin (Nat.log 2 B+1)) :
      ∃ p : fieldAt w.val, p ≠ 0 ∧ Valued.v p = ttVal (i.val:ℤ) := by
    letI : (Valued.v : Valuation (fieldAt w.val) (WithZero (Multiplicative ℤ))).IsDiscrete := by
      obtain ⟨p,hp⟩ := completion_generator w.val.maximalIdeal
      exact ⟨⟨p,hp⟩⟩
    obtain ⟨p,hp⟩ := Valuation.IsDiscrete.surj
      (Valued.v : Valuation (fieldAt w.val) (WithZero (Multiplicative ℤ))) (ttVal (i.val:ℤ))
    refine ⟨p,?_,hp⟩
    intro hz
    rw [hz,map_zero] at hp
    exact WithZero.coe_ne_zero hp.symm
  choose p hp hv using H
  have he (w : E) : ttEmb w.val a ≠ 0 := (map_ne_zero _).mpr ha
  refine ⟨fun j w => p w (j w) / ttEmb w.val a,fun j w => div_ne_zero (hp _ _) (he w),?_⟩
  intro x hx hx0 hb
  rw [arch_norm] at hb
  have hb' : (↑|Algebra.norm ℚ (a*x)| : ℝ) ≤ B := by
    rwa [map_mul,abs_mul,Rat.cast_mul]
  choose j hj using fun w : E => tt_cleared_order w.val a x ha hx0 (hi x hx) B hb'
  refine ⟨j,?_⟩
  intro w
  have hh : ‖ttEmb w.val (a*x)‖ = ‖p w (j w)‖ :=
    congrArg (fun u => ((WithZeroMulInt.toNNReal
      (NumberField.RingOfIntegers.HeightOneSpectrum.absNorm_ne_zero w.val.maximalIdeal) u):ℝ))
      ((hj w).trans (hv w (j w)).symm)
  rw [div_div_eq_mul_div,mul_comm,← map_mul,norm_div,hh,div_self (norm_ne_zero_iff.mpr (hp _ _))]


theorem tt_strata_count (B : ℕ) (n : E → ℕ) :
    Nat.card (ttColors E B n × ttColors E B n) =
      ((Nat.log 2 B + 1)^E.card * ∏ w : E, (Ideal.absNorm w.val.maximalIdeal.asIdeal)^(n w))^2 := by
  rw [Nat.card_prod,pow_two]
  unfold ttColors ttOrders ttLabels
  rw [Nat.card_prod,Nat.card_pi,Nat.card_pi]
  simp [ttResidue,ttO,tt_residue_card]

theorem tt_shift_loss (B : ℕ) (n : E → ℕ) [Finite (ttLabels E n)]
    (s : Finset (F × F)) (c : F → ttColors E B n)
    (A : F → ℂ) (g : F × F → ℂ) (M : ℝ)
    (bound : ∀ a b : ttColors E B n,
      ‖∑ p ∈ s.filter (fun p => c p.1 = a ∧ c p.2 = b), A (p.1+p.2) * g p‖ ≤ M) :
    ‖∑ p ∈ s, A (p.1+p.2) * g p‖ ≤
      ((((Nat.log 2 B + 1)^E.card * ∏ w : E,
        (Ideal.absNorm w.val.maximalIdeal.asIdeal)^(n w))^2 : ℕ) : ℝ) * M := by
  letI := Fintype.ofFinite (ttColors E B n × ttColors E B n)
  let l := fun p : F × F => (c p.1,c p.2)
  rw [← tt_strata_count, Nat.card_eq_fintype_card,
    ← sum_fiberwise_of_maps_to (s:=s) (g:=l) (t:=univ) (fun _ _ => mem_univ _)
      (fun p => A (p.1+p.2)*g p)]
  refine (norm_sum_le _ _).trans ?_
  have h := sum_le_sum (s:=univ) (fun (p : ttColors E B n × ttColors E B n) _ => bound p.1 p.2)
  simpa only [l,Prod.mk.injEq,Prod.ext_iff,sum_const,card_univ,nsmul_eq_mul] using h

end QuadraticTwists.Hilbert.Hecke
