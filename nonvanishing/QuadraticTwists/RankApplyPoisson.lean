import QuadraticTwists.ApplyPoisson
import QuadraticTwists.RankKernel

/-!
# The compact pieces of the differentiated kernel in §21

The double Poisson formula of §5 is stated for an arbitrary smooth
compactly supported function on the quadrant, so only the pieces specific
to the differentiated kernel are repeated here: that each compact piece
of it is smooth and compactly supported, that the pieces reassemble the
integral and the zero frequency, and that the inner Fourier series may be
evaluated piece by piece.
-/
noncomputable section
namespace QuadraticTwists.DoublePoisson.Rank
open Arithmetic Poisson Filter MeasureTheory Finset
open Arithmetic.Joint.LogTilt.RankProfile
open scoped ContDiff
variable {ι : Type} (S : Partition ι) {D E : Primitive} {Q c : ℕ}
  (J : Instance) {u v : ℕ}

theorem support_kernel (J : Instance) (j l u v c : ℕ) (p : ℝ × ℝ)
    (hp : RankKernel.F J j l u v c p ≠ 0) : 0 < p.1 ∧ 0 < p.2 := by
  by_contra h
  exact hp (if_neg h)

/-- **Each compact piece of the differentiated kernel is admissible.** -/
theorem regular (S : Partition ι) (J : Instance) (hT : 1 ≤ T J) (j l : ℕ)
    (hu : 0 < u) (hv : 0 < v) (c : ℕ) (b : ι) :
    ContDiff ℝ ∞ (cut S (RankKernel.F J j l u v c) b) ∧
      HasCompactSupport (cut S (RankKernel.F J j l u v c) b) ∧
      ∀ p, cut S (RankKernel.F J j l u v c) b p ≠ 0 → 0 < p.1 ∧ 0 < p.2 := by
  have hsm : ContDiff ℝ ∞ (fun p => (S.W b p:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (S.smooth b)
  have ht : tsupport (fun p => (S.W b p:ℂ)) ⊆ tsupport (S.W b) := by
    apply closure_mono
    exact fun p hp h => hp (by simp [h])
  exact RankKernel.smooth_cut J hT j l hu hv c _ hsm
    ((S.compact b).of_isClosed_subset (isClosed_tsupport _) ht) (ht.trans (S.quadrant b))

variable [Countable ι]

/-- **The pieces reassemble the integral of the differentiated kernel.** -/
theorem integral_sum (hgs : DiffTrace.GaussianShift) (hT : 2 < T J)
    (hK : 2 < Sieve.K J) (hell : 2 ≤ MellinBounds.ell J) (j l : ℕ)
    (hu : 0 < u) (hv : 0 < v) (c : ℕ) :
    HasSum (fun b => ∫ p, cut S (RankKernel.F J j l u v c) b p)
      (∫ p, RankKernel.F J j l u v c p) := by
  have hT1 : (1:ℝ) ≤ T J := by linarith
  let f := RankKernel.F J j l u v c
  have hs (p : ℝ × ℝ) := unit_sum S (support_kernel J j l u v c p)
  refine hasSum_integral_of_dominated_convergence (fun b p => ‖cut S f b p‖)
    (fun b => (regular S J hT1 j l hu hv c b).1.continuous.aestronglyMeasurable)
    (fun _ => Eventually.of_forall (fun _ => le_rfl))
    (Eventually.of_forall fun p => (hs p).2.summable) ?_
    (Eventually.of_forall fun p => (hs p).1)
  exact (RankKernel.integrable hgs J hT hK hell j l hu hv c).norm.congr
    (Eventually.of_forall fun p => (hs p).2.tsum_eq.symm)

/-- **The pieces reassemble the zero frequency.** -/
theorem zero_sum (hgs : DiffTrace.GaussianShift) (hT : 2 < T J)
    (hK : 2 < Sieve.K J) (hell : 2 ≤ MellinBounds.ell J) (j l : ℕ)
    (hu : 0 < u) (hv : 0 < v) (c N : ℕ) :
    HasSum (fun b => transform N (cut S (RankKernel.F J j l u v c) b) 0)
      (transform N (RankKernel.F J j l u v c) 0) := by
  have hT1 : (1:ℝ) ≤ T J := by linarith
  rw [zero_value _ (RankKernel.integrable hgs J hT hK hell j l hu hv c)]
  apply (integral_sum S J hgs hT hK hell j l hu hv c).congr_fun
  intro b
  obtain ⟨hd,hc,_⟩ := regular S J hT1 j l hu hv c b
  exact zero_value _ (hd.continuous.integrable_of_hasCompactSupport hc) _

omit [Countable ι] in
/-- **The pieces reassemble the original series.** -/
theorem original_sum (S : Partition ι) (J : Instance) (D E : Primitive) (j l : ℕ)
    (u v c : ℕ) (ha : Summable (original D E v c (RankKernel.F J j l u v c))) :
    HasSum (fun b => ∑' p, original D E v c (cut S (RankKernel.F J j l u v c) b) p)
      (∑' p, original D E v c (RankKernel.F J j l u v c) p) := by
  have hd := discrete S (fun p : ℕ × ℕ => ((p.1:ℝ),(p.2:ℝ))) _ ha
    (fun p h => support_kernel J j l u v c _ (right_ne_zero_of_mul h))
  apply hd.2.congr_fun
  intro b
  exact tsum_congr fun p => by dsimp only [original,cut]; ring

/-- The characters and the normalized Kloosterman sum are bounded by one. -/
theorem norm_original_le (D E : Primitive) (J : Instance) (j l u v c m n : ℕ) :
    ‖original D E v c (RankKernel.F J j l u v c) (m,n)‖
      ≤ ‖RankKernel.F J j l u v c ((m:ℝ),(n:ℝ))‖ := by
  rw [original, norm_mul, norm_mul, norm_mul]
  have hk : ‖(Petersson.kloosterman (v*m) n c / (c:ℂ))‖ ≤ 1 := by
    rcases Nat.eq_zero_or_pos c with hc|hc
    · simp [hc]
    · rw [norm_div, Complex.norm_natCast]
      exact (div_le_one (by exact_mod_cast hc)).mpr (Petersson.kloosterman_bound _ _ _)
  have h1 : ‖D.χ (m:ℤ)‖ * ‖E.χ (n:ℤ)‖
      * ‖(Petersson.kloosterman (v*m) n c / (c:ℂ))‖ ≤ 1 :=
    mul_le_one₀ (mul_le_one₀ (D.bound _) (norm_nonneg _) (E.bound _)) (norm_nonneg _) hk
  exact le_trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (le_of_eq (one_mul _))

/-- Away from the axes the kernel is bounded by the two weights against
the half power of the measure. -/
theorem norm_kernel_le (J : Instance) (j l u v c : ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {M N : ℝ} (hM : |RankKernel.V J j ((u*m : ℕ):ℝ)| ≤ M / (m:ℝ)^2)
    (hN : |RankKernel.V J l (n:ℝ)| ≤ N / (n:ℝ)^2) :
    ‖RankKernel.F J j l u v c ((m:ℝ),(n:ℝ))‖ ≤ M*N * ((1/(m:ℝ)^2) * (1/(n:ℝ)^2)) := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : (1:ℝ) ≤ √(m:ℝ) * √(n:ℝ) := by
    have h1 : (1:ℝ) ≤ √(m:ℝ) := by
      rw [show (1:ℝ) = √1 by simp]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hm)
    have h2 : (1:ℝ) ≤ √(n:ℝ) := by
      rw [show (1:ℝ) = √1 by simp]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    nlinarith
  rw [RankKernel.F_nat, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div, abs_mul,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ √(m:ℝ) * √(n:ℝ))]
  have hb' := Petersson.bessel_unit (Petersson.order J) (Petersson.argument (v*m) n c)
  calc |RankKernel.V J j ((u*m : ℕ):ℝ)| * |RankKernel.V J l (n:ℝ)| / (√(m:ℝ) * √(n:ℝ))
        * |Petersson.bessel (Petersson.order J) (Petersson.argument (v*m) n c)|
      ≤ |RankKernel.V J j ((u*m : ℕ):ℝ)| * |RankKernel.V J l (n:ℝ)| / (√(m:ℝ) * √(n:ℝ))
          * 1 := mul_le_mul_of_nonneg_left hb' (by positivity)
    _ = |RankKernel.V J j ((u*m : ℕ):ℝ)| * |RankKernel.V J l (n:ℝ)| / (√(m:ℝ) * √(n:ℝ)) :=
        mul_one _
    _ ≤ |RankKernel.V J j ((u*m : ℕ):ℝ)| * |RankKernel.V J l (n:ℝ)| / 1 :=
        div_le_div_of_nonneg_left (by positivity) one_pos hsq
    _ = |RankKernel.V J j ((u*m : ℕ):ℝ)| * |RankKernel.V J l (n:ℝ)| := div_one _
    _ ≤ (M / (m:ℝ)^2) * (N / (n:ℝ)^2) :=
        mul_le_mul hM hN (abs_nonneg _) (le_trans (abs_nonneg _) hM)
    _ = M*N * ((1/(m:ℝ)^2) * (1/(n:ℝ)^2)) := by ring

/-- On the axes the kernel vanishes. -/
theorem kernel_axis (J : Instance) (j l u v c : ℕ) {m n : ℕ} (h : m = 0 ∨ n = 0) :
    RankKernel.F J j l u v c ((m:ℝ),(n:ℝ)) = 0 := by
  rw [RankKernel.F_nat]
  rcases h with h|h <;> simp [h]

/-- The two weights decay by two powers each. -/
theorem weight_two_powers (hgs : DiffTrace.GaussianShift) (J : Instance) (hT : 1 ≤ T J)
    (hell : 2 ≤ MellinBounds.ell J) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℕ, 0 < r → |RankKernel.V J j (r:ℝ)| ≤ M / (r:ℝ)^2 := by
  obtain ⟨M,hM,hbM⟩ := RankKernel.V_far hgs J hT (m := 2)
    (by norm_num) (by push_cast; linarith) j
  refine ⟨M,hM,fun r hr => ?_⟩
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have h := hbM r hr'
  rwa [Real.rpow_neg hr'.le, Real.rpow_natCast, ← div_eq_mul_inv] at h

set_option maxHeartbeats 1000000 in
/-- **The lattice series of the differentiated kernel converges
absolutely.**  Two powers of decay from each weight outrun the half power
of the measure, the characters and the normalized Kloosterman sum being
bounded by one. -/
theorem original_absolute (hgs : DiffTrace.GaussianShift) (J : Instance) (hT : 1 ≤ T J)
    (hell : 2 ≤ MellinBounds.ell J) (D E : Primitive) (j l : ℕ) {u : ℕ} (hu : 0 < u)
    (v c : ℕ) : Summable (original D E v c (RankKernel.F J j l u v c)) := by
  obtain ⟨M,hM,hbM⟩ := weight_two_powers hgs J hT hell j
  obtain ⟨N,hN,hbN⟩ := weight_two_powers hgs J hT hell l
  have hA : Summable (fun k : ℕ => 1/(k:ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have hsum : Summable (fun p : ℕ × ℕ => (1/(p.1:ℝ)^2) * (1/(p.2:ℝ)^2)) :=
    hA.mul_of_nonneg hA (fun _ => by positivity) (fun _ => by positivity)
  refine Summable.of_norm_bounded _ (hsum.mul_left (M*N)) ?_
  rintro ⟨m,n⟩
  refine le_trans (norm_original_le D E J j l u v c m n) ?_
  rcases Nat.eq_zero_or_pos m with hm|hm
  · rw [kernel_axis J j l u v c (Or.inl hm), norm_zero]
    positivity
  rcases Nat.eq_zero_or_pos n with hn|hn
  · rw [kernel_axis J j l u v c (Or.inr hn), norm_zero]
    positivity
  have hVm : |RankKernel.V J j ((u*m : ℕ):ℝ)| ≤ M / (m:ℝ)^2 := by
    refine le_trans (hbM (u*m) (Nat.mul_pos hu hm)) ?_
    refine div_le_div_of_nonneg_left hM (by positivity) ?_
    have hle : (m:ℝ) ≤ ((u*m : ℕ):ℝ) := by
      have h1 : (1:ℝ) ≤ (u:ℝ) := by exact_mod_cast hu
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  exact norm_kernel_le J j l u v c hm hn hVm (hbN n hn)

/-- The inner Fourier series of a compact piece, with the zero frequency
removed. -/
def packet (S : Partition ι) (J : Instance) (i : Period Q D) (k : Period Q E)
    (j l u v c : ℕ) [NeZero c] (b : ι) (z : ℤ × ℤ) :=
  if z = 0 then (0:ℂ) else
    P c i k v z.1 z.2 * transform (c*Q) (cut S (RankKernel.F J j l u v c) b) z

variable [NeZero c]

omit [Countable ι] in
theorem packet_sum (A : Formula) (i : Period Q D) (k : Period Q E) (hT : 1 ≤ T J)
    (j l : ℕ) (hu : 0 < u) (hv : 0 < v) (b : ι) :
    HasSum (packet S J i k j l u v c b)
      ((∑' p, original D E v c (cut S (RankKernel.F J j l u v c) b) p) -
       P c i k v 0 0 * transform (c*Q) (cut S (RankKernel.F J j l u v c) b) 0) := by
  obtain ⟨ha,hb,hc⟩ := regular S J hT j l hu hv c b
  exact nonzero A i k v _ ha hb hc

/-- **The compact pieces of the differentiated kernel add up.** -/
theorem boxes (hgs : DiffTrace.GaussianShift) (A : Formula) (i : Period Q D)
    (k : Period Q E) (hT : 2 < T J) (hK : 2 < Sieve.K J)
    (hell : 2 ≤ MellinBounds.ell J) (j l : ℕ) (hu : 0 < u) (hv : 0 < v)
    (ha : Summable (original D E v c (RankKernel.F J j l u v c))) :
    HasSum (fun b => ∑' z, packet S J i k j l u v c b z)
      ((∑' p, original D E v c (RankKernel.F J j l u v c) p) -
       P c i k v 0 0 * transform (c*Q) (RankKernel.F J j l u v c) 0) := by
  have hT1 : (1:ℝ) ≤ T J := by linarith
  apply ((original_sum S J D E j l u v c ha).sub
    ((zero_sum S J hgs hT hK hell j l hu hv c (c*Q)).mul_left (P c i k v 0 0))).congr_fun
  exact fun b => (packet_sum S J A i k hT1 j l hu hv b).tsum_eq

/-- **The compact pieces add up unconditionally.**  The absolute
convergence the reassembly needs is the convergence of the lattice series
proved above, so no hypothesis on the series remains. -/
theorem boxes_full (hgs : DiffTrace.GaussianShift) (A : Formula) (i : Period Q D)
    (k : Period Q E) (hT : 2 < T J) (hK : 2 < Sieve.K J)
    (hell : 2 ≤ MellinBounds.ell J) (j l : ℕ) (hu : 0 < u) (hv : 0 < v) :
    HasSum (fun b => ∑' z, packet S J i k j l u v c b z)
      ((∑' p, original D E v c (RankKernel.F J j l u v c) p) -
       P c i k v 0 0 * transform (c*Q) (RankKernel.F J j l u v c) 0) :=
  boxes S J hgs A i k hT hK hell j l hu hv
    (original_absolute hgs J (by linarith) hell D E j l hu v c)

theorem square_integral (J : Instance) (j l u v N : ℕ) :
    transform N (RankKernel.F J j l u v J.D.q) 0 = (RankKernel.I₀ J j l u v:ℂ) := by
  rw [transform_zero,RankKernel.zero]

theorem square_integral_of (J : Instance) (j l u v : ℕ) {d : ℕ} (hd : d = J.D.q)
    (N : ℕ) : transform N (RankKernel.F J j l u v d) 0
      = (RankKernel.I₀ J j l u v:ℂ) := by
  subst hd
  exact square_integral J j l u v N

/-- **One modulus for a single twist.**  Both weights sit on the same
twist, so the zero frequency survives at the unique modulus `q`, where it
is the full quadrant integral of the kernel. -/
theorem square_boxes (hgs : DiffTrace.GaussianShift) (A : Formula) (i : Period Q D)
    (hq : D.q = J.D.q) (hT : 2 < T J) (hK : 2 < Sieve.K J)
    (hell : 2 ≤ MellinBounds.ell J) (j l : ℕ) (hu : 0 < u) (hv : 0 < v) :
    HasSum (fun b => ∑' z, packet S J i i j l u v c b z)
      ((∑' p, original D D v c (RankKernel.F J j l u v c) p) -
       P c i i v 0 0 * (RankKernel.I₀ J j l u v:ℂ)) := by
  have h := boxes_full (c := c) S J hgs A i i hT hK hell j l hu hv
  by_cases he : c = D.q
  · have eq := square_integral_of J j l u v (he.trans hq) (c*Q)
    rwa [eq] at h
  · rw [other_moduli i i v he,zero_mul] at h ⊢
    exact h

end QuadraticTwists.DoublePoisson.Rank
