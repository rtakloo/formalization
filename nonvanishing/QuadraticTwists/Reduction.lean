import QuadraticTwists.Hyperbola

/-! # What remains of (2.1) after the trace calculation
Both Stationary and Separated are internal obligations of §§6–8. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Reduction
open Real Finset Sieve TraceError Transform Hyperbola Aggregate Poisson DoublePoisson

def integral (J : Instance) (u v : ℕ) (t : SaddleSum.Triple) : ℂ :=
  transform (t.1 * J.D.q) (Kernel.F J J u v t.1) t.2

/-- Analytical estimates of §6, before arithmetic summation. -/
def Stationary (η : ℝ) : Prop :=
  ∃ B H K₀ : ℝ, 0 < B ∧ 0 ≤ H ∧ ∀ J : Instance, K₀ ≤ K J →
    sign J.F J.D = 1 → ∀ u v : ℕ, 0 < u → 0 < v →
    (J.D.q:ℝ)^2*((u:ℝ)*v) ≤ K J ^ (1-η) →
    SaddleSum.Expansion J J B H (K J) (individual (datum J)) (individual (datum J))
      u v (integral J u v) (raw J u v)

/-- The tuple integrals may be taken over just the retained dyadic
pieces. The complete oscillatory sum is still the value to be estimated,
and both constants precede all instances and indices. -/
def ExpansionAt (η : ℝ) : Prop :=
  ∃ B H K₀ : ℝ, 0 < B ∧ 0 ≤ H ∧ ∀ J : Instance, K₀ ≤ K J →
    sign J.F J.D = 1 → ∀ u v : ℕ, 0 < u → 0 < v →
    (J.D.q:ℝ)^2*((u:ℝ)*v) ≤ K J ^ (1-η) →
    ∃ I : SaddleSum.Triple → ℂ,
      SaddleSum.Expansion J J B H (K J) (individual (datum J)) (individual (datum J))
        u v I (raw J u v)

theorem Stationary.toExpansionAt {η : ℝ} (h : Stationary η) : ExpansionAt η := by
  obtain ⟨B,H,K₀,hB,hH,hh⟩ := h
  refine ⟨B,H,K₀,hB,hH,?_⟩
  intro J hk hs u v hu hv hr
  exact ⟨integral J u v, hh J hk hs u v hu hv hr⟩

/-- Only the explicit finite sum of stationary terms occurs here. -/
structure Packets (J : Instance) (R B : ℝ) (D : Aggregate.Expansion) : Prop where
  identity : ∀ β : ℕ → ℝ, (∀ r, |β r| ≤ 1) →
    pairSum R β (entry J (model J)) = leading D (K J) R β
  count : (D.divisors.card:ℝ) ≤ B
  moduli : ∀ g ∈ D.divisors, 0 < D.Q g ∧ D.Q g ≤ (J.D.q:ℝ)^2
  boxes : ∀ g ∈ D.divisors, ∀ u ∈ indices R, ∀ e ∈ indices R,
    BoxEstimates (D.packets g u e) (K J) (D.Q g) R B u e

def Separated (η δ : ℝ) : Prop :=
  ∃ C K₀ : ℝ, 1 ≤ C ∧ ∀ J : Instance, K₀ ≤ K J → ∀ R : ℝ, InRange J η R →
    ∃ D, Packets J R (C*K J^δ) D

theorem amp (J : Instance) :
    SaddleSum.amp (datum J).q (datum J) (datum J) = 1 := by
  have h : 0 < ((datum J).q:ℝ) := by exact_mod_cast (datum J).pos
  rw [SaddleSum.amp,← sq,Real.sqrt_sq h.le,div_self h.ne']

theorem range {η : ℝ} (hη : 0 < η) (J : Instance) {u v : ℕ} (hu : 0 < u)
    (h : (J.D.q:ℝ)^2*((u:ℝ)*v) ≤ K J ^ (1-η)) :
    ((J.D.q^2*v:ℕ):ℝ) ≤ K J := by
  have hh : (1:ℝ) ≤ u := by exact_mod_cast hu
  rw [Nat.cast_mul,Nat.cast_pow]
  apply le_trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
    (Nat.cast_nonneg v) hh) (sq_nonneg _))
  exact h.trans ((Real.rpow_le_rpow_of_exponent_le (weight_gt J).le
    (by linarith : 1-η ≤ 1)).trans_eq (Real.rpow_one _))

theorem remainder_estimate_of_expansion {η δ : ℝ} (hη : 0 < η) (hd : 0 < δ)
    (h : Cost.DivisorBound) (hs : ExpansionAt η) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → sign J.F J.D = 1 →
      ∀ u v : ℕ, 0 < u → 0 < v → (J.D.q:ℝ)^2*((u:ℝ)*v) ≤ K J ^ (1-η) →
      |residual J u v| ≤ (C*K J^δ) * K J ^ (-(3/2:ℝ)) * (J.D.q:ℝ)^2 * (√(v:ℝ)/u) := by
  obtain ⟨B,H,K₁,hB,hH,hh⟩ := hs
  obtain ⟨C,hC,hc⟩ := SaddleSum.entry_bound h hd hB hH
  refine ⟨C,max 2 K₁,hC,?_⟩
  intro J hj ha u v hu hv hr
  have ht := max_le_iff.mp hj
  have hphase : ‖Hyperbola.phase J‖ = 1 := by simp [Hyperbola.phase]
  obtain ⟨I,hI⟩ := hh J ht.2 ha u v hu hv hr
  have he := hc (K J) ht.1 J.D.q u v hu hv (range hη J hu hr)
    (individual (datum J)) (individual (datum J)) J J I (raw J u v)
    (J.D.value u) (Hyperbola.phase J) (J.D.χ.norm_le_one _) hphase hI
  have ham : SaddleSum.amp J.D.q (datum J) (datum J) = 1 := amp J
  rw [ham,mul_one] at he
  exact he

theorem remainder_estimate {η δ : ℝ} (hη : 0 < η) (hd : 0 < δ)
    (h : Cost.DivisorBound) (hs : Stationary η) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → sign J.F J.D = 1 →
      ∀ u v : ℕ, 0 < u → 0 < v → (J.D.q:ℝ)^2*((u:ℝ)*v) ≤ K J ^ (1-η) →
      |residual J u v| ≤ (C*K J^δ) * K J ^ (-(3/2:ℝ)) * (J.D.q:ℝ)^2 * (√(v:ℝ)/u) :=
  remainder_estimate_of_expansion hη hd h hs.toExpansionAt

theorem diagonal_estimate {η : ℝ} (hη : 0 < η) (H : SquareTrace.External) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → ∀ r : ℕ, 0 < r →
      (r:ℝ) ≤ K J ^ (1-η) → |diagonal J r| ≤ C / K J := by
  obtain ⟨C,K₁,hC,h⟩ := Diagonal.uniform hη (show (0:ℝ) < 1 by norm_num)
    H.first.contour H.progression H.mellin
  refine ⟨C,K₁,hC,?_⟩
  intro J hj r hr hr'
  have hh := h J hj r hr'
  rw [Real.rpow_neg (zero_lt_one.trans (weight_gt _)).le,Real.rpow_one,← div_eq_mul_inv] at hh
  rw [diagonal,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (div_le_self (abs_nonneg _) (Real.one_le_sqrt.mpr (by exact_mod_cast hr))).trans hh

theorem enlarge {p : Packet} {K Q R B B' : ℝ} {u e : ℕ}
    (b : BoxEstimates p K Q R B u e) (h : B ≤ B') :
    BoxEstimates p K Q R B' u e :=
  ⟨b.cost.trans h,b.mass_nonneg,b.size,b.differencing,b.separated⟩


theorem construct_of_expansion {η δ : ℝ} (hη : 0 < η) (hd : 0 < δ) (E : SquareTrace.External)
    (h : Cost.DivisorBound) (hs : ExpansionAt η) (hp : Separated η δ) :
    SquareConstruction η δ := by
  obtain ⟨A,K₁,hA,ha⟩ := diagonal_estimate hη E
  obtain ⟨B,K₂,hB,hb⟩ := remainder_estimate_of_expansion hη hd h hs
  obtain ⟨C,K₃,hC,hc⟩ := hp
  let L := A+B+C
  have hL : 1 ≤ L := by unfold L; linarith
  refine ⟨L,max (max 6 K₁) (max K₂ K₃),hL,?_⟩
  intro J hj R hr
  obtain ⟨⟨hk,h₁⟩,h₂,h₃⟩ := (show (6 ≤ K J ∧ K₁ ≤ K J) ∧ K₂ ≤ K J ∧ K₃ ≤ K J by
    simpa only [max_le_iff] using hj)
  have ht : 1 ≤ K J ^ δ := Real.one_le_rpow (weight_gt J).le hd.le
  have ht' := zero_le_one.trans ht
  have hc' := mul_le_mul_of_nonneg_right (show C ≤ L by unfold L; linarith) ht'
  obtain ⟨D,d⟩ := hc J h₃ R hr
  let X : Aggregate.Expansion := {D with diag := diagonal J, saddle := residual J}
  refine ⟨X,?_,?_,?_,d.count.trans hc',d.moduli,?_⟩
  · intro β hβ
    rw [split_dual J E hk hr.1 (zero_le_one.trans hr.2.1) β,d.identity β hβ]
    rfl
  · intro r hri
    have hq := conductor_ge J.D
    have hr' : (r:ℝ) ≤ K J ^ (1-η) :=
      (le_index hri (zero_le_one.trans hr.2.1)).trans
        ((le_mul_of_one_le_left (zero_le_one.trans hr.2.1) (one_le_pow₀ hq)).trans hr.2.2.1)
    exact (ha J h₁ r (mem_Icc.mp hri).1 hr').trans
      (div_le_div_of_nonneg_right ((show A ≤ L by unfold L; linarith).trans
        (le_mul_of_one_le_right (zero_le_one.trans hL) ht)) (by linarith))
  · intro u hu v hv
    have hl := hb J h₂ hr.1 u v (mem_Icc.mp hu).1 (mem_Icc.mp hv).1
      (saddle_range hr hu hv)
    refine hl.trans ?_
    have hkj : 0 < K J := by linarith
    have hm : B ≤ L := by unfold L; linarith
    gcongr
  · intro g hg u hu e he
    exact enlarge (d.boxes g hg u hu e he) hc'

theorem construct {η δ : ℝ} (hη : 0 < η) (hd : 0 < δ) (E : SquareTrace.External)
    (h : Cost.DivisorBound) (hs : Stationary η) (hp : Separated η δ) :
    SquareConstruction η δ :=
  construct_of_expansion hη hd E h hs.toExpansionAt hp

theorem equation_2_1_of_expansion {η ε : ℝ} (hη : 0 < η) (he : 0 < ε)
    (E : SquareTrace.External) (h : Cost.DivisorBound)
    (hs : ExpansionAt η) (hp : Separated η (ε/2)) :
    SquareConclusion η ε :=
  square_deduction he (construct_of_expansion hη (by positivity) E h hs hp)

theorem equation_2_1 {η ε : ℝ} (hη : 0 < η) (he : 0 < ε)
    (E : SquareTrace.External) (h : Cost.DivisorBound)
    (hs : Stationary η) (hp : Separated η (ε/2)) :
    SquareConclusion η ε :=
  equation_2_1_of_expansion hη he E h hs.toExpansionAt hp

end QuadraticTwists.Arithmetic.Reduction
