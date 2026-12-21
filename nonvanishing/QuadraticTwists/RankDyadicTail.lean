import QuadraticTwists.RankMild

/-!
# The discarded windows of §21.1

The tail estimate of `DyadicTail` for the two differentiated weights.
The weight-free part of §§6-7 — the radial modulus of the Bessel factor,
the gain of a discarded window, the counting of the dyadic boxes and the
telescoping of the radial profile — is used unchanged; what changes is
the envelope of the weight, so the majorant is the radial profile of the
quadrant with the small power of `RankMild` on each coordinate.  At the
lattice points that power is at most one, and over the quadrant it costs
the absolute factor nine.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankDyadicTail
open Real Finset Filter Topology MeasureTheory
open Petersson (potential diff diff_eq)
open Arithmetic.DyadicTail Arithmetic.RankMild Arithmetic.RankUniform
open Arithmetic.RankEnvelope (entry)
open Arithmetic.Joint.LogTilt.RankProfile

variable {I : Instance} {j l u v : ℕ} {S ξ R C : ℝ} {w : ℕ → ℝ × ℝ → ℂ}

/-- The data of one discarded window for the differentiated weights. -/
structure Data (I : Instance) (j l : ℕ) (u v : ℕ) (S ξ R C : ℝ) : Prop where
  k : 4 ≤ Sieve.K I
  tilt : 2 ≤ T I
  u_pos : 0 < u
  v_pos : 0 < v
  v_le : (v:ℝ) ≤ Sieve.K I
  scale : Sieve.K I * (I.D.q:ℝ) ≤ S
  maxscale : S ≤ Sieve.K I^2
  cost : 0 < C
  exponent : 0 < ξ
  saving : 0 < R
  power : (1/2:ℝ)^(Sieve.K I-3) ≤ Sieve.K I^(-R)
  left : Decay I j C (R/ξ)
  right : Decay I l C (R/ξ)

/-- The discarded mass of one modulus. -/
def dropped (I : Instance) (j l u v : ℕ) (w : ℕ → ℝ × ℝ → ℂ) (k : ℕ) (p : ℝ × ℝ) : ℝ :=
  ‖w k p * RankKernel.F I j l u v (k+1) p‖

theorem Data.one_le (d : Data I j l u v S ξ R C) : 1 ≤ S := by
  have hq : (1:ℝ) ≤ (I.D.q:ℝ) := by exact_mod_cast I.D.positive
  have h := d.scale
  nlinarith [d.k]

theorem Data.pos (d : Data I j l u v S ξ R C) : 0 < S := by
  linarith [d.one_le]

theorem Data.u_one (d : Data I j l u v S ξ R C) : 1 ≤ (u:ℝ) := by
  exact_mod_cast d.u_pos

/-- **The discarded mass of one point.**  The §5 telescoping of the
Bessel profile, against the envelope with the small power. -/
theorem section_bound (d : Data I j l u v S ξ R C) (hw : Guard I v S ξ w)
    (p : ℝ × ℝ) (N : ℕ) :
    (∑ k ∈ range N, dropped I j l u v w k p) ≤ budget I C R * mildProduct I S p := by
  have hn : 0 ≤ mildProduct I S p := mildProduct_nonneg I S p
  have hT1 : 1 ≤ T I := by linarith [d.tilt]
  by_cases h : 0 < p.1 ∧ 0 < p.2
  · let h₀ := heightR I v p.1 p.2
    have hh : 0 < h₀ := heightR_pos I d.v_pos h.1 h.2
    let a := C^2 * (p.1^(-(1/T I)) * p.2^(-(1/T I))) * product S p * Sieve.K I^(-R) /
      √(p.1*p.2)
    have hk := zero_lt_one.trans (Sieve.weight_gt I)
    have ha : 0 ≤ a := by
      unfold a
      have h1 : (0:ℝ) ≤ p.1^(-(1/T I)) := Real.rpow_nonneg h.1.le _
      have h2 : (0:ℝ) ≤ p.2^(-(1/T I)) := Real.rpow_nonneg h.2.le _
      have h3 : (0:ℝ) ≤ product S p :=
        mul_nonneg (radial_nonneg _ _) (radial_nonneg _ _)
      positivity
    calc (∑ k ∈ range N, dropped I j l u v w k p)
        ≤ ∑ k ∈ range N, a * Petersson.diff h₀ k := by
          refine sum_le_sum fun k _ => ?_
          by_cases hzero : w k p = 0
          · rw [dropped,hzero,zero_mul,norm_zero,Petersson.diff_eq hh]
            positivity
          rw [dropped,norm_mul]
          refine (mul_le_of_le_one_left (norm_nonneg _) (hw k p).1).trans ?_
          have he := entry (I := I) (j := j) (l := l) d.u_one d.v_pos d.k hT1 d.scale
            d.pos d.cost.le d.saving d.exponent d.power d.left d.right h.1 h.2 k
            ((hw k p).2 h.1 h.2 hzero)
          exact he
      _ = a * (potential h₀ 0 - potential h₀ N) := by
          rw [← Finset.mul_sum]
          exact congrArg _ (sum_range_sub' (potential h₀) N)
      _ ≤ a * (4*h₀) := by
          rw [show potential h₀ 0 = 4*h₀ by
            simp only [potential,Nat.cast_zero,add_zero]; field_simp; ring]
          exact mul_le_mul_of_nonneg_left (sub_le_self _ (by unfold potential; positivity)) ha
      _ = budget I C R * mildProduct I S p * (√(v:ℝ)/Sieve.K I) := by
          have hp : 0 < √(p.1*p.2) := Real.sqrt_pos.mpr (mul_pos h.1 h.2)
          unfold a h₀ heightR budget mildProduct mild
          rw [if_pos h.1, if_pos h.2, mul_assoc (v:ℝ), Real.sqrt_mul (Nat.cast_nonneg _)]
          field_simp
          ring
      _ ≤ _ := by
          have h₁ : √(v:ℝ) ≤ Sieve.K I :=
            Real.sqrt_le_iff.mpr ⟨hk.le,d.v_le.trans (le_self_pow₀ (Sieve.weight_gt I).le
              (by decide))⟩
          exact mul_le_of_le_one_right (mul_nonneg (budget_pos _ _ _) hn)
            ((div_le_one hk).mpr h₁)
  · simpa [dropped,RankKernel.F,h] using mul_nonneg (budget_pos I C R) hn

/-- **The discarded mass of one point converges.** -/
theorem discarded (d : Data I j l u v S ξ R C) (hw : Guard I v S ξ w) (p : ℝ × ℝ) :
    Summable (fun k => dropped I j l u v w k p) ∧
    (∑' k, dropped I j l u v w k p) ≤ budget I C R * mildProduct I S p := by
  have h := section_bound d hw p
  have hs := summable_of_sum_range_le (fun k => norm_nonneg _) h
  exact ⟨hs,hs.tsum_le_of_sum_range_le h⟩

/-- **The lattice of discarded windows.**  The small power is at most
one at the lattice points, so the §5 counting applies unchanged. -/
theorem lattice (d : Data I j l u v S ξ R C) (hw : Guard I v S ξ w) :
    Summable (fun z : ℕ × ℕ × ℕ => dropped I j l u v w z.1 (z.2.1,z.2.2)) ∧
    (∑' k : ℕ, ∑' z : ℕ × ℕ, dropped I j l u v w k (z.1,z.2))
      ≤ budget I C R * S^2 := by
  have hT1 : 1 ≤ T I := by linarith [d.tilt]
  refine array (fun k p => dropped I j l u v w k (p.1,p.2)) (budget_pos _ _ _) d.pos
    (fun k p => norm_nonneg _) fun p => ⟨(discarded d hw (p.1,p.2)).1, ?_⟩
  refine (discarded d hw ((p.1:ℝ),(p.2:ℝ))).2.trans ?_
  exact mul_le_mul_of_nonneg_left (mildProduct_nat_le hT1 p.1 p.2) (budget_pos _ _ _)

/-- **The quadrant of discarded windows.**  Over the quadrant the small
power costs the absolute factor nine. -/
theorem quadrant (hs : DiffTrace.GaussianShift) (hK2 : 2 < Sieve.K I)
    (hell : 2 ≤ MellinBounds.ell I) (hTI : 2 < T I)
    (d : Data I j l u v S ξ R C) (hw : Guard I v S ξ w)
    (hw' : ∀ k, Measurable (w k)) :
    Summable (fun k => ∫ p, dropped I j l u v w k p) ∧
    (∑' k, ∫ p, dropped I j l u v w k p) ≤ budget I C R * (9*S^2) := by
  have hT1 : (1:ℝ) ≤ T I := by linarith
  have hi (k : ℕ) : Integrable (dropped I j l u v w k) := by
    apply (RankKernel.integrable hs I hTI hK2 hell j l d.u_pos d.v_pos (k+1)).norm.mono'
      (((hw' k).mul (RankKernel.measurable I hT1 j l d.u_pos d.v_pos (k+1))).norm.aestronglyMeasurable)
    refine Filter.Eventually.of_forall fun p => ?_
    simp only [dropped,norm_norm,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw k p).1
  have h (N : ℕ) : (∑ k ∈ range N, ∫ p, dropped I j l u v w k p)
      ≤ budget I C R * (9*S^2) := by
    have h1 : (∑ k ∈ range N, ∫ p, dropped I j l u v w k p)
        ≤ ∫ p, budget I C R * mildProduct I S p := by
      rw [← integral_finset_sum (range N) (fun k _ => hi k)]
      exact integral_mono (integrable_finset_sum _ (fun k _ => hi k))
        ((mildProduct_integrable d.pos (le_of_lt hTI)).const_mul _)
        (fun p => section_bound d hw p N)
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (mildProduct_integral d.one_le (le_of_lt hTI)) (budget_pos _ _ _))
  have hs' := summable_of_sum_range_le
    (fun k => integral_nonneg (fun _ => norm_nonneg _)) h
  exact ⟨hs',hs'.tsum_le_of_sum_range_le h⟩

theorem decay_mono {C' : ℝ} {M : ℝ} (h : Decay I j C M) (hC : C ≤ C') : Decay I j C' M := by
  intro x hx
  refine (h x hx).trans ?_
  have h1 : (0:ℝ) ≤ x^(-(1/T I)) := Real.rpow_nonneg hx.le _
  have hk := zero_lt_one.trans (Sieve.weight_gt I)
  have hq : (0:ℝ) < (I.D.q:ℝ) := by exact_mod_cast I.D.positive
  have h2 : (0:ℝ) ≤ (1+x/(Sieve.K I * (I.D.q:ℝ)))^(-(M+2)) :=
    Real.rpow_nonneg (by positivity) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC h1) h2

theorem budget_le (d : Data I j l u v S ξ R C) :
    budget I C R * S^2 ≤ (4*Petersson.B*C^2) * Sieve.K I ^ (4-R) := by
  have h := d.maxscale
  have hp := d.pos
  have hk := zero_lt_one.trans (Sieve.weight_gt I)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le h 2) (budget_pos I C R)).trans_eq
  rw [budget,mul_assoc (4*Petersson.B*C^2),← pow_mul,show (2:ℕ)*2 = 4 by decide,
    ← Real.rpow_natCast (Sieve.K I) 4,← Real.rpow_add hk]
  push_cast
  ring_nf

/-- **The data of §21 holds uniformly.** -/
theorem setup (st : DiffTrace.StirlingRatio) (hs : DiffTrace.GaussianShift) (j l : ℕ)
    {ξ A : ℝ} (hξ : 0 < ξ) (hA : 0 < A) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ I : Instance, K₀ ≤ Sieve.K I → 2 ≤ T I →
      2 ≤ MellinBounds.ell I → ((⌈(A+4)/ξ+2⌉₊:ℝ)+1) ≤ MellinBounds.ell I →
      ∀ u v : ℕ, 0 < u → 0 < v → (v:ℝ) ≤ Sieve.K I →
      ∀ S : ℝ, Sieve.K I * (I.D.q:ℝ) ≤ S → S ≤ Sieve.K I^2 →
      Data I j l u v S ξ (A+4) C := by
  obtain ⟨C₁,K₁,hC₁,h₁⟩ := decay_uniform st hs j (M := (A+4)/ξ) (by positivity)
  obtain ⟨C₂,K₂,hC₂,h₂⟩ := decay_uniform st hs l (M := (A+4)/ξ) (by positivity)
  obtain ⟨K₃,h₃⟩ := eventually_atTop.mp (exponential (A+4))
  refine ⟨max C₁ C₂ + 1,max (max K₁ K₂) (max K₃ 4),by positivity,?_⟩
  intro I hk hT hell hell' u v hu hv hv' S hS hS'
  obtain ⟨hab,hcd⟩ := max_le_iff.mp hk
  obtain ⟨ha,hb⟩ := max_le_iff.mp hab
  obtain ⟨hc,hd⟩ := max_le_iff.mp hcd
  have hT1 : (1:ℝ) ≤ T I := by linarith
  exact ⟨hd,hT,hu,hv,hv',hS,hS',by positivity,hξ,by positivity,h₃ _ hc,
    decay_mono (h₁ I ha hT1 hell hell') (by linarith [le_max_left C₁ C₂]),
    decay_mono (h₂ I hb hT1 hell hell') (by linarith [le_max_right C₁ C₂])⟩

/-- **The discarded windows of §21 cost a power of the weight.** -/
theorem uniform (st : DiffTrace.StirlingRatio) (hs : DiffTrace.GaussianShift) (j l : ℕ)
    {ξ A : ℝ} (hξ : 0 < ξ) (hA : 0 < A) :
    ∃ D K₀ : ℝ, 0 < D ∧ ∀ I : Instance, K₀ ≤ Sieve.K I → 2 < T I → 2 < Sieve.K I →
      2 ≤ MellinBounds.ell I → ((⌈(A+4)/ξ+2⌉₊:ℝ)+1) ≤ MellinBounds.ell I →
      ∀ u v : ℕ, 0 < u → 0 < v → (v:ℝ) ≤ Sieve.K I →
      ∀ S : ℝ, Sieve.K I * (I.D.q:ℝ) ≤ S → S ≤ Sieve.K I^2 →
      ∀ w : ℕ → ℝ × ℝ → ℂ, Guard I v S ξ w → (∀ k, Measurable (w k)) →
      (Summable (fun z : ℕ × ℕ × ℕ => dropped I j l u v w z.1 (z.2.1,z.2.2)) ∧
       (∑' k : ℕ, ∑' z : ℕ × ℕ, dropped I j l u v w k (z.1,z.2))
         ≤ D * Sieve.K I^(-A)) ∧
      (Summable (fun k => ∫ p, dropped I j l u v w k p) ∧
       (∑' k, ∫ p, dropped I j l u v w k p) ≤ D * Sieve.K I^(-A)) := by
  obtain ⟨C,K₀,hC,h⟩ := setup st hs j l hξ hA
  have hb := Petersson.B_pos
  refine ⟨36*Petersson.B*C^2,K₀,by positivity,?_⟩
  intro I hk hTI hK hell hell' u v hu hv hv' S hS hS' w hw hw'
  have d := h I hk (le_of_lt hTI) hell hell' u v hu hv hv' S hS hS'
  have hkk := zero_lt_one.trans (Sieve.weight_gt I)
  have hpow : (0:ℝ) < Sieve.K I^(-A) := Real.rpow_pos_of_pos hkk _
  have h₃ := budget_le d
  rw [show 4-(A+4) = -A by ring] at h₃
  have h₁ := lattice d hw
  have h₂ := quadrant hs hK hell hTI d hw hw'
  have hmon : (0:ℝ) < Petersson.B*C^2*Sieve.K I^(-A) := by positivity
  refine ⟨⟨h₁.1,h₁.2.trans (h₃.trans ?_)⟩,⟨h₂.1,h₂.2.trans ?_⟩⟩
  · nlinarith [hmon]
  · have he : budget I C (A+4) * (9*S^2) = 9*(budget I C (A+4) * S^2) := by ring
    rw [he]
    nlinarith [hmon,mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 9)]

end QuadraticTwists.Arithmetic.RankDyadicTail
