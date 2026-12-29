import HilbertWeylEnvelope

/-! §23. The reflected translates sum to the Fricke sign and have
a common ℓ¹ bound, irrespective of the conductor shift. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke

def shiftedThree (a : ℤ → ℂ) (b d : ℂ) (i j k n : ℤ) : ℂ :=
  a (n+i) - b*a (n+j) + d*a (n+k)

theorem sum_shifted (a : ℤ → ℂ) (ha : Summable a) (b d : ℂ) (i j k : ℤ) :
    Summable (shiftedThree a b d i j k) ∧
    ∑' n, shiftedThree a b d i j k n = (1-b+d) * ∑' n, a n := by
  have hs (t : ℤ) : Summable (fun n => a (n+t)) := (Equiv.addRight t).summable_iff.mpr ha
  have he (t : ℤ) : ∑' n, a (n+t) = ∑' n, a n := (Equiv.addRight t).tsum_eq a
  refine ⟨((hs i).sub ((hs j).mul_left b)).add ((hs k).mul_left d),?_⟩
  unfold shiftedThree
  rw [Summable.tsum_add ((hs i).sub ((hs j).mul_left b)) ((hs k).mul_left d),
    Summable.tsum_sub (hs i) ((hs j).mul_left b),tsum_mul_left,tsum_mul_left,he i,he j,he k]
  ring

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {h : X} {c : ℕ} (T : NewvectorTable X h c)
def weylSequence (ε : ℂ) (n : ℤ) : ℂ :=
  ε * shiftedThree T.a (oldFirst T) (oldSecond T) c (c+1) (c+2) n

variable (H : TemperedTable T)
include H

theorem weyl_sum (ε : ℂ) :
    Summable (weylSequence T ε) ∧ ∑' n, weylSequence T ε n = ε := by
  have ha := Summable.of_norm_bounded _ (envelope_summable H.residue) (newvector_envelope T H)
  have he (n : ℤ) : shiftedThree T.a (oldFirst T) (oldSecond T) 0 (-1) (-2) n =
      if n = 0 then 1 else 0 := by
    simpa only [shiftedThree,add_zero,sub_eq_add_neg] using old_recurrence T n
  have h0 := (sum_shifted T.a ha (oldFirst T) (oldSecond T) 0 (-1) (-2)).2
  rw [tsum_eq_single (0:ℤ) (by intro n hn; rw [he,if_neg hn]),he,if_pos rfl] at h0
  obtain ⟨hs,hh⟩ := sum_shifted T.a ha (oldFirst T) (oldSecond T) c (c+1) (c+2)
  refine ⟨hs.mul_left ε,?_⟩
  rw [show weylSequence T ε = (fun n =>
    ε * shiftedThree T.a (oldFirst T) (oldSecond T) c (c+1) (c+2) n) from rfl,
    tsum_mul_left,hh,← h0,mul_one]

theorem weyl_budget (ε : ℂ) (he : ‖ε‖ = 1) :
    ∑' n, ‖weylSequence T ε n‖ ≤ 4 * ∑' n, newEnvelope T.q n := by
  let b := newEnvelope T.q
  have hb := envelope_summable H.residue
  have hs (i : ℤ) : Summable (fun n => b (n+i)) := ((Equiv.addRight i).summable_iff (f:=b)).mpr hb
  have hsum (i : ℤ) : ∑' n, b (n+i) = ∑' n, b n := (Equiv.addRight i).tsum_eq b
  let j : ℤ := c+1
  let k : ℤ := c+2
  have hl (n : ℤ) : ‖weylSequence T ε n‖ ≤ b (n+c) + 2*b (n+j) + b (n+k) := by
    rw [weylSequence,norm_mul,he,one_mul,shiftedThree]
    obtain ⟨h1,h2⟩ := old_bounds T H
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (newvector_envelope T H _) ?_)) ?_)
    · rw [norm_mul]
      exact mul_le_mul h1 (newvector_envelope T H _) (norm_nonneg _) (by norm_num)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans (newvector_envelope T H _)
  have hj := (hs j).mul_left 2
  refine ((weyl_sum T H ε).1.norm.tsum_le_tsum hl (((hs c).add hj).add (hs k))).trans_eq ?_
  rw [Summable.tsum_add ((hs c).add hj) (hs k),Summable.tsum_add (hs c) hj,
    tsum_mul_left,hsum c,hsum j,hsum k]
  change _ = 4 * ∑' n, b n
  ring

end QuadraticTwists.Hilbert.Hecke
