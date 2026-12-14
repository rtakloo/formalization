import QuadraticTwists.MixedReduction

/-! # Direct dual estimates in §§8–9

The leading term may be estimated after testing against a single bounded
function of the insertion index. Only the diagonal and the stationary
remainder require pointwise bounds. This permits complex Mellin factors
depending jointly on the two hyperbola variables.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.DualFinal
open Filter Topology Real Finset Sieve TraceError Aggregate

def SquareMain (η ε : ℝ) : Prop :=
  ∃ C K₀ : ℝ, 0 ≤ C ∧ ∀ J : Instance, K₀ ≤ K J → ∀ R : ℝ, InRange J η R →
    ∀ β : ℕ → ℝ, (∀ r, |β r| ≤ 1) →
      |Hyperbola.pairSum R β (Hyperbola.entry J (Hyperbola.model J))| ≤
        C * K J ^ (-(1/3:ℝ) + ε) * (J.D.q:ℝ)^(2/3:ℝ) * √R

def MixedMain (X Y : Twist) (ε : ℝ) : Prop :=
  ∃ C K₀ : ℝ, 0 ≤ C ∧ ∀ P : Pair, P.D₁ = X → P.D₂ = Y → K₀ ≤ K (left P) →
    ∀ R : ℝ, 1 ≤ R → R ≤ TraceError.period P ^ (-(4/3:ℝ)) * K (left P) ^ (2/3:ℝ) →
    ∀ β : ℕ → ℝ, (∀ r, |β r| ≤ 1) →
      |Hyperbola.pairSum R β (MixedReduction.entry P (MixedReduction.model P))| ≤
        C * K (left P) ^ (-(1/3:ℝ) + ε) * √R

/-- The same absolute bounds on the two errors work for both traces.
The cutoff inequality suffices for the summation. -/
theorem sum_bound {k q R A B T ε : ℝ} {E D : ℕ → ℝ} {S M : ℕ → ℕ → ℝ}
    (hk : 1 ≤ k) (hq : 1 ≤ q) (hr : 1 ≤ R) (h : q^(4/3:ℝ)*R ≤ k^(2/3:ℝ))
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hsplit : ∀ β, dual R β E =
      Aggregate.test R β D + Hyperbola.pairSum R β S + Hyperbola.pairSum R β M)
    (hd : ∀ r ∈ indices R, |D r| ≤ A*k^ε/k)
    (hs : ∀ u ∈ indices R, ∀ v ∈ indices (R/u),
      |S u v| ≤ B*k^ε * k^(-(3/2:ℝ)) * q^2 * (√(v:ℝ)/u))
    (hm : ∀ β : ℕ → ℝ, (∀ r, |β r| ≤ 1) → |Hyperbola.pairSum R β M| ≤ T) :
    weighted R E ≤ (A+B*Z) * k^(-(1/3:ℝ)+ε) * q^(2/3:ℝ) * √R + T := by
  have hk' := zero_lt_one.trans_le hk
  have hr' := zero_lt_one.trans_le hr
  have hsc := scale_pos hk' (zero_lt_one.trans_le hq) hr'
  apply duality
  intro β hβ
  rw [hsplit]
  have hdiag : |Aggregate.test R β D| ≤ A*k^ε * scale k q R := by
    calc
      _ ≤ ∑ _r ∈ indices R, A*k^ε/k :=
        (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun r hri => (bounded_factor (hβ r)).trans (hd r hri))
      _ ≤ R*(A*k^ε/k) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (card_indices hr'.le) (by positivity)
      _ = A*k^ε*(R/k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (diagonal_scale hk hq hr h) (by positivity)
  have hrem : |Hyperbola.pairSum R β S| ≤ B*k^ε * scale k q R * Z := by
    let L := B*k^ε * k^(-(3/2:ℝ)) * q^2
    have hl : 0 ≤ L := by unfold L; positivity
    calc
      _ ≤ L * (∑ u ∈ indices R, ∑ v ∈ indices (R/u), √(v:ℝ)/(u:ℝ)) := by
        rw [Finset.mul_sum]
        apply (abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum
        intro u hu
        rw [Finset.mul_sum]
        apply (abs_sum_le_sum_abs _ _).trans
        exact sum_le_sum fun v hv => (bounded_factor (hβ (u*v))).trans (hs u hu v hv)
      _ ≤ L * (R*√R*Z) := mul_le_mul_of_nonneg_left (saddle_sum hr') hl
      _ = B*k^ε * (k^(-(3/2:ℝ))*q^2*(R*√R)) * Z := by unfold L; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) Z_nonneg
        exact (saddle_scale hk hq hr h).trans
          (mul_le_of_le_one_right hsc.le (Real.rpow_le_one_of_one_le_of_nonpos hk (by norm_num)))
  refine add_le_add ?_ ((le_abs_self _).trans (hm β hβ))
  refine (add_le_add ((le_abs_self _).trans hdiag) ((le_abs_self _).trans hrem)).trans_eq ?_
  unfold scale
  rw [Real.rpow_add hk']
  ring


/-- Uniform passage from the tested main sum to (2.1), with the same
loss exponent and both original restrictions on the cutoff. -/
theorem equation_2_1 {η ε : ℝ} (hη : 0 < η) (he : 0 < ε)
    (E : SquareTrace.External) (h : Cost.DivisorBound)
    (hs : Reduction.ExpansionAt η) (hp : SquareMain η ε) :
    SquareConclusion η ε := by
  obtain ⟨A,K₁,hA,ha⟩ := Reduction.diagonal_estimate hη E
  obtain ⟨B,K₂,hB,hb⟩ := Reduction.remainder_estimate_of_expansion hη he h hs
  obtain ⟨C,K₃,hC,hc⟩ := hp
  have hz := Z_nonneg
  refine ⟨A+B*Z+C,max (max 6 K₁) (max K₂ K₃),by positivity,?_⟩
  intro J hj R hr
  obtain ⟨⟨hk,h₁⟩,h₂,h₃⟩ := (show (6 ≤ K J ∧ K₁ ≤ K J) ∧ K₂ ≤ K J ∧ K₃ ≤ K J by
    simpa only [max_le_iff] using hj)
  have hq := conductor_ge J.D
  have hd (r : ℕ) (hri : r ∈ indices R) : |Hyperbola.diagonal J r| ≤ A*K J^ε/K J := by
    have hr' : (r:ℝ) ≤ K J ^ (1-η) :=
      (le_index hri (zero_le_one.trans hr.2.1)).trans
        ((le_mul_of_one_le_left (zero_le_one.trans hr.2.1) (one_le_pow₀ hq)).trans hr.2.2.1)
    exact (ha J h₁ r (mem_Icc.mp hri).1 hr').trans
      (div_le_div_of_nonneg_right (le_mul_of_one_le_right hA.le
        (Real.one_le_rpow (weight_gt J).le he.le)) (by linarith))
  apply (sum_bound (weight_gt J).le hq hr.2.1 hr.2.2.2 hA.le hB.le
    (Hyperbola.split_dual J E hk hr.1 (zero_le_one.trans hr.2.1)) hd
    (fun u hu v hv => hb J h₂ hr.1 u v (mem_Icc.mp hu).1 (mem_Icc.mp hv).1
      (saddle_range hr hu hv)) (hc J h₃ R hr)).trans_eq
  ring

open MixedTrace

/-- For a fixed unequal pair, the prefix bound and the extra factor
in the stationary error both cost at most one common period. -/
theorem equation_2_4 {ε : ℝ} (he : 0 < ε) (E : MixedReduction.External)
    (h : Cost.DivisorBound) {X Y : Twist} (hlt : Y.q < X.q)
    (hs : MixedReduction.ExpansionAt X Y) (hp : MixedMain X Y ε) :
    MixedConclusion X Y ε := by
  obtain ⟨A,hA,ha⟩ := MixedDiagonal.pointwise E.first.contour
  obtain ⟨D,hD,hdv⟩ := h ε he
  obtain ⟨F,H,K₁,hF,hH,hf⟩ := hs
  obtain ⟨B,hB,hb⟩ := SaddleSum.entry_bound h he hF hH
  obtain ⟨C,K₂,hC,hc⟩ := hp
  let q := (Nat.lcm X.q Y.q:ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr (Nat.lcm_pos X.positive Y.positive)
  obtain ⟨K₃,hq'⟩ := eventually_atTop.mp ((tendsto_rpow_atTop
    (by norm_num : (0:ℝ) < 1/12)).eventually (eventually_ge_atTop (q^2)))
  have hz := Z_nonneg
  refine ⟨(A*q*D+B*q*Z)*q^(2/3:ℝ)+C,max (max 8 K₁) (max K₂ K₃),by positivity,?_⟩
  intro P hx hy hj R hr ht
  obtain ⟨⟨hk,h₁⟩,h₂,h₃⟩ := (show (8 ≤ K (left P) ∧ K₁ ≤ K (left P)) ∧
    K₂ ≤ K (left P) ∧ K₃ ≤ K (left P) by simpa only [max_le_iff] using hj)
  have hkj : 0 < K (left P) := by linarith
  have hperiod : TraceError.period P = q := by rw [TraceError.period,hx,hy]
  have ho : P.D₂.q < P.D₁.q := by rwa [hx,hy]
  obtain ⟨hl,hs'⟩ := MixedReduction.lengths P R ht (by rw [hperiod]; exact hq' _ h₃)
  have hr' : 0 ≤ R := by linarith
  have hrange : q^(4/3:ℝ)*R ≤ K (left P)^(2/3:ℝ) := by
    rw [hperiod,Real.rpow_neg hq.le,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm] at ht
    exact ht
  refine (sum_bound (weight_gt (left P)).le ((period_ge P).trans_eq hperiod) hr hrange
    (by positivity : 0 ≤ A*q*D) (by positivity : 0 ≤ B*q)
    (MixedReduction.split_dual P E (by linarith) ho hr') ?_ ?_ (hc P hx hy h₂ R hr ht)).trans_eq
      (by ring)
  · intro r hri
    have hrp : 0 < r := (mem_Icc.mp hri).1
    have hij := ha P hk _ (zero_le_one.trans (period_ge P)) (MixedCharacter.prefix_bound P) r hrp
    change |MixedTrace.error P r / √(r:ℝ)| ≤ _
    rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply hij.trans
    apply div_le_div_of_nonneg_right _ hkj.le
    rw [hperiod,mul_assoc (A*q)]
    exact mul_le_mul_of_nonneg_left ((hdv r hrp).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) ((le_index hri hr').trans hl) he.le) hD.le))
      (by positivity)
  · intro u hu v hv
    have hu' : 0 < u := (mem_Icc.mp hu).1
    have hv' : 0 < v := (mem_Icc.mp hv).1
    obtain ⟨hZ,hZ'⟩ := MixedReduction.frame P hr hs' hu hv
    have hphase : ‖Hyperbola.phase (left P)‖ = 1 := by simp [Hyperbola.phase]
    obtain ⟨I,hI⟩ := hf P hx hy h₁ u v hu' hv' hZ'
    have ht' := hb _ (show 2 ≤ K (left P) by linarith) (Q P) u v hu' hv' hZ
      (firstPeriod P) (secondPeriod P) (left P) (Joint.second P) I (MixedReduction.raw P u v)
      (P.D₁.value u) (Hyperbola.phase (left P)) (P.D₁.χ.norm_le_one _) hphase hI
    apply ht'.trans
    have hval := MixedReduction.amp_le P
    rw [← hperiod]
    change _ ≤ B * TraceError.period P * K (left P)^ε * K (left P) ^ (-(3/2:ℝ)) *
      (Q P:ℝ)^2 * (√(v:ℝ)/u)
    gcongr

theorem both_orders (P : Pair) {ε : ℝ} (he : 0 < ε) (E : MixedReduction.External)
    (h : Cost.DivisorBound) (hclass : Classification)
    (hs : ∀ X Y : Twist, Y.q < X.q → MixedReduction.ExpansionAt X Y)
    (hp : ∀ X Y : Twist, Y.q < X.q → MixedMain X Y ε) :
    MixedConclusion P.D₁ P.D₂ ε := by
  rcases lt_or_gt_of_ne (unequal P hclass) with hlt|hlt
  · exact swap_conclusion (equation_2_4 he E h hlt (hs _ _ hlt) (hp _ _ hlt))
  exact equation_2_4 he E h hlt (hs _ _ hlt) (hp _ _ hlt)

end QuadraticTwists.Arithmetic.DualFinal
