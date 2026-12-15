import QuadraticTwists.SimpleZeroShift

/-! §21.1. Splitting the local factor of the shifted divisor sum.
The inverse by gcd is the one used in Mathlib's
ArithmeticFunction.IsMultiplicative.mul. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve TraceError Filter Topology Finset Real Squarefree Typical HarmonicBox DiffTrace

theorem divisor_split {s r : ℕ} (h : s.Coprime r) (f : ℕ → ℕ → ℝ) :
    (∑ a ∈ (s*r).divisorsAntidiagonal, f a.1 a.2) =
      ∑ u ∈ s.divisorsAntidiagonal, ∑ v ∈ r.divisorsAntidiagonal, f (u.1*v.1) (u.2*v.2) := by
  rw [← sum_product']
  symm
  refine sum_bij' (fun a _ => (a.1.1 * a.2.1,a.1.2 * a.2.2))
    (fun b _ => ((b.1.gcd s,b.2.gcd s),(b.1.gcd r,b.2.gcd r))) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hu
    simp only [mem_product,Nat.mem_divisorsAntidiagonal] at hu ⊢
    exact ⟨by rw [← hu.1.1,← hu.2.1]; ring,mul_ne_zero hu.1.2 hu.2.2⟩
  · rintro ⟨a,b⟩ hu
    simp only [mem_product,Nat.mem_divisorsAntidiagonal] at hu ⊢
    exact ⟨⟨Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul h hu.1,left_ne_zero_of_mul hu.2⟩,
      ⟨Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul h.symm (hu.1.trans (mul_comm s r)),
        right_ne_zero_of_mul hu.2⟩⟩
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hu
    simp only [mem_product,Nat.mem_divisorsAntidiagonal] at hu
    rcases hu with ⟨⟨rfl,_⟩,⟨rfl,_⟩⟩
    have hc := h.coprime_mul_left.coprime_mul_right_right
    have hd := h.coprime_mul_right.coprime_mul_left_right
    simp only [Prod.mk.injEq]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · rw [Nat.gcd_mul_left,hc.symm.gcd_eq_one,mul_one]
    · rw [mul_comm a b,Nat.gcd_mul_left,hd.symm.gcd_eq_one,mul_one]
    · rw [mul_comm c d,Nat.gcd_mul_right,hd.gcd_eq_one,one_mul]
    · rw [Nat.gcd_mul_right,hc.gcd_eq_one,one_mul]
  · rintro ⟨a,b⟩ hu
    have he : a*b = s*r := (Nat.mem_divisorsAntidiagonal.mp hu).1
    dsimp only
    rw [← h.gcd_mul _,← h.gcd_mul _,← he,Nat.gcd_eq_left (dvd_mul_right a b),
      Nat.gcd_eq_left (dvd_mul_left b a)]

abbrev Kernel := ℝ → ℝ → ℝ

def actAt (I : Instance) (f : Kernel) (r : ℕ) :=
  alpha I.D r * ∑ d ∈ r.divisorsAntidiagonal, f (coordLog I d.1) (coordLog I d.2)

def translate (I : Instance) (u : ℕ × ℕ) (f : Kernel) : Kernel :=
  fun x y => f (x+coordLog I u.1) (y+coordLog I u.2)

theorem coord_mul (I : Instance) {s r : ℕ} (hs : 0 < s) (hr : 0 < r) :
    coordLog I (s*r) = coordLog I r + coordLog I s := by
  rw [coordLog,coordLog,coordLog,Nat.cast_mul,
    log_mul (by exact_mod_cast hs.ne') (by exact_mod_cast hr.ne'),add_div,add_comm]

theorem act_split (I : Instance) (f : Kernel) {s r : ℕ} (h : s.Coprime r) :
    actAt I f (s*r) =
      alpha I.D s * ∑ u ∈ s.divisorsAntidiagonal, actAt I (translate I u f) r := by
  rw [actAt,SecondStart.alpha_mul,divisor_split h (fun i j => f (coordLog I i) (coordLog I j)),
    mul_assoc,mul_sum]
  apply congrArg (alpha I.D s * ·)
  refine sum_congr rfl fun u hu => ?_
  rw [actAt]
  apply congrArg (alpha I.D r * ·)
  refine sum_congr rfl fun v hv => ?_
  have hu' : 0 < u.1*u.2 := (Nat.mem_divisorsAntidiagonal.mp hu).1.symm ▸
    Nat.pos_of_ne_zero (Nat.mem_divisorsAntidiagonal.mp hu).2
  have hv' : 0 < v.1*v.2 := (Nat.mem_divisorsAntidiagonal.mp hv).1.symm ▸
    Nat.pos_of_ne_zero (Nat.mem_divisorsAntidiagonal.mp hv).2
  rw [coord_mul I (Nat.pos_of_mul_pos_right hu') (Nat.pos_of_mul_pos_right hv'),
    coord_mul I (Nat.pos_of_mul_pos_left hu') (Nat.pos_of_mul_pos_left hv')]
  rfl

def pairFunctional (B : Box) (w v : ℝ → ℝ) : Kernel →ₗ[ℝ] ℝ where
  toFun f := pairTerm B (profileOf B w) (profileOf B v) 1 (actAt B.J f) /
    (factor B.J B.P * T B.J)
  map_add' f g := by
    simp only [pairTerm,actAt,Pi.add_apply,sum_add_distrib,mul_add,add_div]
  map_smul' c f := by
    simp only [pairTerm,actAt,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← mul_div_assoc]
    simp only [mul_sum]
    refine congrArg (fun z => z / (factor B.J B.P * T B.J)) ?_
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem shifted_sum (B : Box) (w v : ℝ → ℝ) (f : Kernel) {s : ℕ} (hs : LocalIndex B.P s) :
    pairTerm B (profileOf B w) (profileOf B v) s (actAt B.J f) =
      alpha B.J.D s * ∑ u ∈ s.divisorsAntidiagonal,
        pairTerm B (profileOf B w) (profileOf B v) 1 (actAt B.J (translate B.J u f)) := by
  simp only [pairTerm,one_mul]
  conv_rhs => rw [sum_comm,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  conv_rhs => rw [sum_comm,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨_,_,_,hc⟩ := SharpDiagonal.reduced (ix_pos B m) (ix_pos B n)
    (local_index_coprime B m hs.2) (local_index_coprime B n hs.2) hb
  rw [act_split _ f hc]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

def mixedDiagonal (I : Instance) (j k : ℕ) (r : ℕ) :=
  4*cq I.D*T I * actAt I (DiffTrace.eval j k (actual (K I) (T I) I.D.q j k) power) r

theorem diagonal_pair (I : Instance) (P : Finset ℕ) (a : ℝ) (w v : ℝ → ℝ)
    {s : ℕ} (hs : LocalIndex P s) (j k : ℕ) :
    diagPiece I P a w v s (mixedDiagonal I j k) =
      cq I.D * alpha I.D s / factor I P *
        ∑ u ∈ s.divisorsAntidiagonal,
          pairFunctional (boxAt I P a) w v
            (translate I u (DiffTrace.eval j k (actual (K I) (T I) I.D.q j k) power)) := by
  let B := boxAt I P a
  let f := DiffTrace.eval j k (actual (K I) (T I) I.D.q j k) power
  let d := 4*cq I.D*T I
  have ht : pairTerm B (profileOf B w) (profileOf B v) s (mixedDiagonal I j k) =
      d*pairTerm B (profileOf B w) (profileOf B v) s (actAt I f) := by
    simp only [pairTerm,mixedDiagonal,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
      unfold d f
      ring
  have hT : 0 < T I := log_pos ((weight_gt I).trans_le
    (le_mul_of_one_le_right (zero_lt_one.trans (weight_gt _)).le (conductor_ge _)))
  change pairTerm B _ _ _ _ / (denom I P)^2 = _
  rw [ht]
  erw [shifted_sum B w v f (show LocalIndex B.P s from hs)]
  change d*(alpha I.D s*(∑ u ∈ s.divisorsAntidiagonal,
    pairTerm B (profileOf B w) (profileOf B v) 1 (actAt I (translate I u f)))) /
    (denom I P)^2 = cq I.D * alpha I.D s / factor I P *
      ∑ u ∈ s.divisorsAntidiagonal,
        pairTerm B (profileOf B w) (profileOf B v) 1 (actAt I (translate I u f)) /
          (factor I P*T I)
  rw [← sum_div]
  by_cases h : factor I P = 0
  · simp [denom,h]
  unfold d denom
  field_simp
  ring

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
