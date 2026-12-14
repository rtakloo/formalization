import QuadraticTwists.MixedDiagonal
import QuadraticTwists.MixedSeries
import QuadraticTwists.FirstMoment
import Mathlib.NumberTheory.ArithmeticFunction

/-!
# The bounded prefix sums of §9 and the mixed diagonal

For two different primitive real characters, their lifts to the least
common multiple have nonprincipal product. We prove this by the kernel
criterion and the Chinese remainder theorem at noncoprime moduli. The
partial sum bound follows by removing complete residue blocks.
-/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace QuadraticTwists.Arithmetic.MixedCharacter
open TraceError MixedTrace DirichletCharacter


/-- Equality on common units forces the first character to
factor through the common divisor. The second character may be imprimitive. -/
theorem gcd_factor {a b : ℕ} [NeZero a] (X : DirichletCharacter ℂ a)
    (Y : DirichletCharacter ℂ b)
    (h : ∀ z : ℕ, z.Coprime a → z.Coprime b → X z = Y z) :
    X.FactorsThrough (Nat.gcd a b) := by
  apply (factorsThrough_iff_ker_unitsMap (Nat.gcd_dvd_left a b)).mpr
  intro u hu
  rw [MonoidHom.mem_ker] at hu ⊢
  let x := (u : ZMod a).val
  have hx : (x : ZMod a) = u := ZMod.natCast_zmod_val _
  have he : x ≡ 1 [MOD Nat.gcd a b] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have hd := congrArg Units.val hu
    rw [ZMod.unitsMap_val,← hx, ZMod.cast_natCast (Nat.gcd_dvd_left a b)] at hd
    simpa only [Units.val_one,Nat.cast_one] using hd
  obtain ⟨z,hza,hzb⟩ := Nat.chineseRemainder' he
  have ha := ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hza).trans hx
  have hb : (z : ZMod b) = 1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hzb
  have ua : z.Coprime a := (ZMod.isUnit_iff_coprime _ _).mp (ha.symm ▸ u.isUnit)
  have ub : z.Coprime b := (ZMod.isUnit_iff_coprime _ _).mp (hb.symm ▸ isUnit_one)
  apply Units.ext
  rw [MulChar.coe_toUnitHom,← ha,h z ua ub,hb,map_one,Units.val_one]

theorem conductor_le {a b : ℕ} [NeZero a] [NeZero b] (X : DirichletCharacter ℂ a)
    (Y : DirichletCharacter ℂ b) (hX : IsPrimitive X)
    (h : ∀ z : ℕ, z.Coprime a → z.Coprime b → X z = Y z) : a ≤ b := by
  have hd : X.conductor ≤ Nat.gcd a b :=
    Nat.sInf_le (show Nat.gcd a b ∈ X.conductorSet from gcd_factor X Y h)
  rw [(isPrimitive_def X).mp hX] at hd
  exact hd.trans (Nat.le_of_dvd (NeZero.pos _) (Nat.gcd_dvd_right a b))

/-- Primitive periodic characters are uniquely determined by their
restrictions to common units, including when one modulus is one. -/
theorem primitive_unique (D E : Twist)
    (h : ∀ z : ℕ, z.Coprime D.q → z.Coprime E.q → D.value z = E.value z) :
    D.value = E.value := by
  letI : NeZero D.q := ⟨D.positive.ne'⟩
  letI : NeZero E.q := ⟨E.positive.ne'⟩
  have hq := le_antisymm (conductor_le D.χ E.χ D.primitive h)
    (conductor_le E.χ D.χ E.primitive (fun z h₁ h₂ => (h z h₂ h₁).symm))
  funext z
  by_cases hz : z.Coprime D.q
  · exact h z hz (hq ▸ hz)
  have hz' : ¬ z.Coprime E.q := hq ▸ hz
  rw [Twist.value,Twist.value,D.χ.map_nonunit (mt (ZMod.isUnit_iff_coprime _ _).mp hz),
    E.χ.map_nonunit (mt (ZMod.isUnit_iff_coprime _ _).mp hz')]

theorem lcm_coprime {a b z : ℕ} (ha : z.Coprime a) (hb : z.Coprime b) :
    z.Coprime (Nat.lcm a b) :=
  Nat.Coprime.of_dvd_right (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
    (ha.mul_right hb)

theorem unit_cast {a b z : ℕ} (X : DirichletCharacter ℂ a)
    (hd : a ∣ b) (hu : IsUnit (z : ZMod b)) :
    (changeLevel hd X) (z : ZMod b) = X (z : ZMod a) := by
  have hh := changeLevel_eq_cast_of_dvd X hd hu.unit
  rwa [IsUnit.unit_spec,ZMod.cast_natCast hd] at hh

variable (P : Pair)

def character : DirichletCharacter ℂ (Q P) := DirichletCharacter.mul P.D₁.χ P.D₂.χ

theorem nonprincipal : character P ≠ 1 := by
  intro hh
  have he : changeLevel (Nat.dvd_lcm_left _ P.D₂.q) P.D₁.χ =
      changeLevel (Nat.dvd_lcm_right P.D₁.q _) P.D₂.χ := by
    have h := mul_eq_one_iff_eq_inv.mp (show
      changeLevel (Nat.dvd_lcm_left _ P.D₂.q) P.D₁.χ *
      changeLevel (Nat.dvd_lcm_right P.D₁.q _) P.D₂.χ = 1 from hh)
    rw [← map_inv, Gauss.involution P.D₂.χ P.D₂.quadratic] at h
    exact h
  apply P.distinct
  apply primitive_unique
  intro z h₁ h₂
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr (lcm_coprime h₁ h₂)
  unfold Twist.value
  rw [← unit_cast P.D₁.χ (Nat.dvd_lcm_left _ _) hu,he,
    unit_cast P.D₂.χ (Nat.dvd_lcm_right _ _) hu]


/-- On a nonunit at the common level at least one original factor
vanishes. The product therefore agrees on all residue classes. -/
theorem value (z : ℕ) : character P z = P.D₁.value z * P.D₂.value z := by
  by_cases h : IsUnit (z : ZMod (Q P))
  · unfold character DirichletCharacter.mul Twist.value
    change IsUnit (z : ZMod (Nat.lcm P.D₁.q P.D₂.q)) at h
    rw [MulChar.mul_apply]
    exact congrArg₂ (· * ·) (unit_cast P.D₁.χ (Nat.dvd_lcm_left _ _) h)
      (unit_cast P.D₂.χ (Nat.dvd_lcm_right _ _) h)
  rw [(character P).map_nonunit h]
  by_cases h₁ : IsUnit (z : ZMod P.D₁.q)
  · have h₂ : ¬ IsUnit (z : ZMod P.D₂.q) := fun h₂ =>
      h ((ZMod.isUnit_iff_coprime _ _).mpr (lcm_coprime
        ((ZMod.isUnit_iff_coprime _ _).mp h₁) ((ZMod.isUnit_iff_coprime _ _).mp h₂)))
    rw [Twist.value,Twist.value,P.D₂.χ.map_nonunit h₂,mul_zero]
  rw [Twist.value,P.D₁.χ.map_nonunit h₁,zero_mul]

theorem real_value (z : ℕ) : MixedDiagonal.ψ P z = (character P z).re :=
  congrArg Complex.re (value P z).symm

theorem point_bound (z : ℕ) : |MixedDiagonal.ψ P z| ≤ 1 := by
  rw [real_value]
  exact (Complex.abs_re_le_norm _).trans ((character P).norm_le_one _)

theorem periodic (z : ℕ) : MixedDiagonal.ψ P (Q P + z) = MixedDiagonal.ψ P z := by
  rw [real_value,real_value,Nat.cast_add,ZMod.natCast_self,zero_add]

/-- Any complete block has mean zero. -/
theorem complex_period (z : ℕ) :
    ∑ i ∈ range (Q P), P.D₁.value (i+z)*P.D₂.value (i+z) = 0 := by
  letI : NeZero (Q P) := ⟨(Q_pos P).ne'⟩
  let e : Fin (Q P) ≃ ZMod (Q P) :=
    (ZMod.finEquiv _).toEquiv.trans (Equiv.addRight (z : ZMod (Q P)))
  rw [← Fin.sum_univ_eq_sum_range (fun i => P.D₁.value (i+z)*P.D₂.value (i+z))]
  refine Eq.trans (Fintype.sum_equiv e _ (character P) ?_)
    (MulChar.sum_eq_zero_of_ne_one (nonprincipal P))
  intro i
  change _ = character P (ZMod.finEquiv (Q P) i + z)
  rw [← value,Nat.cast_add,Gauss.representative]

theorem block_zero (z : ℕ) : ∑ i ∈ range (Q P), MixedDiagonal.ψ P (i+z) = 0 := by
  unfold MixedDiagonal.ψ
  rw [← Complex.re_sum,complex_period,Complex.zero_re]

theorem period_sum :
    ∑ m ∈ Icc 1 (Q P), MixedDiagonal.ψ P m = 0 := by
  rw [← MixedDiagonal.shift]
  exact block_zero P 1

/-- Removing complete periods gives a bound in every translated interval. -/
theorem interval_bound (z N : ℕ) :
    |∑ i ∈ range N, MixedDiagonal.ψ P (i+z)| ≤ period P := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hq : N < Q P
    · refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum (fun i _ => point_bound P (i+z))).trans ?_
      rw [sum_const,card_range,nsmul_eq_mul,mul_one]
      exact Nat.cast_le.mpr hq.le
    let r := N - Q P
    have hr : r < N := Nat.sub_lt ((Q_pos P).trans_le (not_lt.mp hq)) (Q_pos P)
    have he : N = Q P + r := (Nat.add_sub_of_le (not_lt.mp hq)).symm
    rw [he,sum_range_add,block_zero,zero_add]
    simp_rw [Nat.add_assoc,periodic]
    exact ih r hr

theorem prefix_bound : MixedDiagonal.Prefix P (period P) := by
  intro N
  rw [← MixedDiagonal.shift]
  exact interval_bound P 1 N

theorem converges :
    Tendsto (partialL P) atTop (𝓝 (Lproduct P)) :=
  MixedDiagonal.converges P (prefix_bound P)


/-- Summation by parts gives an explicit remainder uniform in both
endpoints. Using translated intervals avoids a factor of two. -/
theorem finite_tail (z N : ℕ) :
    |partialL P (z+N) - partialL P z| ≤ period P / (z+1 : ℝ) := by
  let a (n : ℕ) := 1 / ((z:ℝ) + n + 1)
  let g (n : ℕ) := MixedDiagonal.ψ P (n+(z+1))
  have hpos (n : ℕ) : 0 ≤ a n := by unfold a; positivity
  have hdiff (i : ℕ) : |a (i+1) - a i| = a i - a (i+1) := by
    rw [abs_sub_comm,abs_of_nonneg]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by gcongr; omega))
  have hsum (i : ℕ) : |∑ j ∈ range i, g j| ≤ period P := interval_bound P (z+1) i
  have hs : partialL P (z+N) - partialL P z = ∑ i ∈ range N, a i * g i := by
    rw [partialL,partialL,← MixedDiagonal.shift,← MixedDiagonal.shift,
      sum_range_add,add_sub_cancel_left]
    refine sum_congr rfl fun i _ => ?_
    simp only [a,g,MixedDiagonal.ψ,Nat.cast_add,Nat.cast_one,show i+(z+1) = z+i+1 by omega]
    ring
  have he := Finset.sum_range_by_parts a g N
  simp only [smul_eq_mul] at he
  rw [hs,he]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (hpos _)]
  have hb : |∑ i ∈ range (N-1), (a (i+1)-a i)*(∑ j ∈ range (i+1),g j)| ≤
      (a 0-a (N-1))*period P := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp_rw [abs_mul]
    refine (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hsum (i+1)) (abs_nonneg _))).trans ?_
    simp_rw [hdiff]
    rw [← Finset.sum_mul,Finset.sum_range_sub']
  apply (add_le_add (mul_le_mul_of_nonneg_left (hsum N) (hpos _)) hb).trans
  rw [← add_mul,add_sub_cancel]
  simp [a,div_eq_mul_inv,mul_comm]

theorem tail_bound (x : ℝ) (hx : 1 ≤ x) :
    |MixedSeries.summatory (MixedDiagonal.ψ P) x - Lproduct P| ≤ period P / x := by
  let z := ⌊x⌋₊
  change |partialL P z - Lproduct P| ≤ period P / x
  rw [abs_sub_comm]
  have ht : Tendsto (fun n : ℕ => z + n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n z) tendsto_id
  apply le_of_tendsto (((converges P).comp ht).sub_const (partialL P z)).abs
  exact Eventually.of_forall (fun n => (finite_tail P z n).trans
    (div_le_div_of_nonneg_left (by unfold period; positivity) (by linarith)
      (Nat.lt_floor_add_one x).le))


open ArithmeticFunction
open scoped ArithmeticFunction

def signed : ArithmeticFunction ℝ :=
  ⟨fun n => (ArithmeticFunction.moebius n : ℝ) * MixedDiagonal.ψ P n, by simp⟩

theorem signed_value (n : ℕ) :
    signed P n = (ArithmeticFunction.moebius n : ℝ) * MixedDiagonal.ψ P n := rfl

theorem signed_bound (n : ℕ) : |signed P n| ≤ 1 := by
  rw [signed_value,abs_mul]
  exact mul_le_one₀ (by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n)))
    (abs_nonneg _) (point_bound P n)

theorem real_cast (n : ℕ) : character P n = ((MixedDiagonal.ψ P n : ℝ) : ℂ) := by
  rw [value,MixedDiagonal.ψ,FirstMoment.chi_real P.D₁ n,FirstMoment.chi_real P.D₂ n]
  simp

theorem signed_mult : (signed P).IsMultiplicative := by
  constructor
  · simp [signed_value,MixedDiagonal.ψ,Twist.value]
  · intro m n h
    have he : MixedDiagonal.ψ P (m*n) = MixedDiagonal.ψ P m * MixedDiagonal.ψ P n := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_mul,← real_cast,← real_cast,← real_cast,Nat.cast_mul,map_mul]
    rw [signed_value,signed_value,signed_value,isMultiplicative_moebius.map_mul_of_coprime h,
      Int.cast_mul,he]; ring

theorem positive_conv (n : ℕ) : 0 ≤ (signed P * ζ) n := by
  have hm := (signed_mult P).mul isMultiplicative_zeta.natCast
  refine Nat.recOnPosPrimePosCoprime ?_ ?_ ?_ ?_ n
  · intro p k hp hk
    rw [coe_mul_zeta_apply,Nat.sum_divisors_prime_pow hp,sum_range_succ',Nat.pow_zero,
      (signed_mult P).map_one]
    have he (i : ℕ) : signed P (p^(i+1)) = if i = 0 then signed P p else 0 := by
      rw [signed_value,moebius_apply_prime_pow hp (Nat.succ_ne_zero _)]
      by_cases hi : i = 0
      · simp [hi,signed_value,moebius_apply_prime hp]
      simp [hi]
    simp_rw [he]
    rw [sum_ite_eq',if_pos (mem_range.mpr hk)]
    linarith [(abs_le.mp (signed_bound P p)).1]
  · simp
  · rw [hm.map_one]; exact zero_le_one
  · intro a b _ _ hab ia ib
    rw [hm.map_mul_of_coprime hab]
    exact mul_nonneg ia ib


theorem coeff_nonneg (n : ℕ) : 0 ≤ MixedSeries.coeff (signed P) n := by
  have h := positive_conv P n
  rw [coe_mul_zeta_apply,Nat.divisors,Nat.Ico_succ_right] at h
  rw [MixedSeries.coeff,MixedSeries.cut,Nat.floor_natCast,← sum_filter]
  exact h

/-- The remaining inputs concern positivity and the three signed
estimates with Möbius coefficients. -/
theorem input {C : ℝ} (hC : period P ≤ C) (hL : 0 < Lproduct P)
    (h₀ : ∀ x : ℝ, 1 ≤ x → |MixedSeries.summatory (signed P) x| ≤ C)
    (h₁ : ∀ x : ℝ, 1 ≤ x →
      |Real.log x * (MixedSeries.summatory (signed P) x - 1 / Lproduct P)| ≤ C)
    (h₂ : ∀ x : ℝ, 1 ≤ x → |MixedSeries.logPrefix (signed P) x| ≤ C) :
    MixedSeries.Input (signed P) (MixedDiagonal.ψ P) (Lproduct P) C := by
  have hc : (1:ℝ) ≤ Q P := by exact_mod_cast (Q_pos P)
  exact ⟨hL,hc.trans hC,signed_bound P,fun n _ => coeff_nonneg P n,h₀,h₁,h₂,
    fun x hx => (tail_bound P x hx).trans (div_le_div_of_nonneg_right hC (by linarith))⟩

end QuadraticTwists.Arithmetic.MixedCharacter
