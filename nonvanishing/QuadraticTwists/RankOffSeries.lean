import QuadraticTwists.RankApplyPoisson
import QuadraticTwists.Original

/-!
# The differentiated lattice expression of §21

The Petersson error of each pair of indices is expanded as in §5, with
the differentiated weights in place of the original ones. The identity
between a lattice term and a Petersson term is the same computation as
`OffSeries.mixed_summand`; only the weights differ. The quadratic
vanishing of the Bessel factor at the origin gives the decay in the
modulus of the cusp that the triple series needs.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankOffSeries
open Filter Topology Real Finset Sieve TraceError Functional SecondStart
open Arithmetic.Joint.LogTilt.RankProfile
open DoublePoisson

/-- The first weight against its coefficient. -/
def piece (J : Instance) (j u m : ℕ) := alpha J.D m * RankKernel.V J j ((u*m : ℕ):ℝ)

/-- **A lattice term is a Petersson term.**  The same computation as in
§5, with the differentiated weights. -/
theorem summand (J : Instance) (j l : ℕ) (D E : Poisson.Primitive)
    (hχ : ∀ n : ℕ, D.χ n = J.D.value n) (hψ : ∀ n : ℕ, E.χ n = J.D.value n)
    (u v c m n : ℕ) :
    ((piece J j u m * (alpha J.D n * RankKernel.V J l n) : ℝ):ℂ)
        * Petersson.term J (v*m) n c =
      OffSeries.outer J * original D E v c (RankKernel.F J j l u v c) (m,n) := by
  have hDE : E.χ (n:ℤ) = D.χ (n:ℤ) := (hψ n).trans (hχ n).symm
  dsimp only [piece,Petersson.term,OffSeries.outer,original]
  rw [RankKernel.F_nat,hDE]
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat,
    OffSeries.char_eq J D hχ,div_eq_mul_inv,mul_inv_rev,Complex.ofReal_inv]
  ring

/-- Three halves of a power, written without a real exponent. -/
theorem root_power (m : ℕ) : (m:ℝ)*√(m:ℝ) = (m:ℝ)^((3:ℝ)/2) := by
  rcases Nat.eq_zero_or_pos m with hm|hm
  · simp [hm, Real.zero_rpow (by norm_num : (3:ℝ)/2 ≠ 0)]
  · have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
    rw [Real.sqrt_eq_rpow]
    nth_rewrite 1 [← Real.rpow_one (m:ℝ)]
    rw [← Real.rpow_add hm']
    norm_num

theorem root_summable : Summable (fun m : ℕ => 1/((m:ℝ)*√(m:ℝ))) := by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2)).congr fun m => ?_
  rw [root_power]

/-- Away from the axes the differentiated kernel gains the square of the
inverse modulus of the cusp from the Bessel factor. -/
theorem kernel_quad (J : Instance) (j l : ℕ) (hK : 4 ≤ Sieve.K J) (u : ℕ) {v m n c : ℕ}
    (hv : 0 < v) (hm : 0 < m) (hn : 0 < n) (hc : 0 < c) {M N : ℝ}
    (hM : |RankKernel.V J j ((u*m : ℕ):ℝ)| ≤ M / (m:ℝ)^2)
    (hN : |RankKernel.V J l (n:ℝ)| ≤ N / (n:ℝ)^2) :
    ‖RankKernel.F J j l u v c ((m:ℝ),(n:ℝ))‖ ≤
      M*N*(4*π)^2*v * ((1/(c:ℝ)^2) *
        ((1/((m:ℝ)*√(m:ℝ))) * (1/((n:ℝ)*√(n:ℝ))))) := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hc' : (0:ℝ) < c := Nat.cast_pos.mpr hc
  have hvm : (0:ℝ) < ((v*m : ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hv hm)
  have hpos : ∀ X : ℝ, ∀ r : ℕ, 0 < (r:ℝ) → (0:ℝ) ≤ X / (r:ℝ)^2 → 0 ≤ X := by
    intro X r hr h
    have hp : (0:ℝ) < (r:ℝ)^2 := by positivity
    rcases div_nonneg_iff.mp h with ⟨h1,_⟩|⟨_,h2⟩
    · exact h1
    · exact absurd h2 (not_le.mpr hp)
  have hM0 : 0 ≤ M := hpos M m hm' (le_trans (abs_nonneg _) hM)
  have hN0 : 0 ≤ N := hpos N n hn' (le_trans (abs_nonneg _) hN)
  have harg : 0 < Petersson.argument (v*m) n c := by
    unfold Petersson.argument
    have hp : (0:ℝ) < ((v*m : ℕ):ℝ)*(n:ℝ) := by positivity
    positivity
  have hb : |Petersson.bessel (Petersson.order J) (Petersson.argument (v*m) n c)|
      ≤ (4*π)^2*(((v*m : ℕ):ℝ)*(n:ℝ))/(c:ℝ)^2 := by
    refine le_trans (Kernel.quadratic J hK harg) (le_of_eq ?_)
    rw [Petersson.argument, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  rw [RankKernel.F_nat, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div, abs_mul,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ √(m:ℝ) * √(n:ℝ))]
  have hsm : (0:ℝ) < √(m:ℝ) := Real.sqrt_pos.mpr hm'
  have hsn : (0:ℝ) < √(n:ℝ) := Real.sqrt_pos.mpr hn'
  calc |RankKernel.V J j ((u*m : ℕ):ℝ)| * |RankKernel.V J l (n:ℝ)| / (√(m:ℝ) * √(n:ℝ))
        * |Petersson.bessel (Petersson.order J) (Petersson.argument (v*m) n c)|
      ≤ (M/(m:ℝ)^2) * (N/(n:ℝ)^2) / (√(m:ℝ) * √(n:ℝ))
          * ((4*π)^2*(((v*m : ℕ):ℝ)*(n:ℝ))/(c:ℝ)^2) := by
        refine mul_le_mul ?_ hb (abs_nonneg _) (by positivity)
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul hM hN (abs_nonneg _) (by positivity)
    _ = M*N*(4*π)^2*v * ((1/(c:ℝ)^2) *
          ((1/((m:ℝ)*√(m:ℝ))) * (1/((n:ℝ)*√(n:ℝ))))) := by
        push_cast
        rw [show (m:ℝ)^2 = (m:ℝ)*(m:ℝ) from sq (m:ℝ),
          show (n:ℝ)^2 = (n:ℝ)*(n:ℝ) from sq (n:ℝ)]
        field_simp
        ring

/-- The lattice series over the cusps and the two indices. -/
def originalSum (J : Instance) (j l : ℕ) (D E : Poisson.Primitive) (u v : ℕ)
    (p : ℕ × ℕ × ℕ) :=
  original D E v (p.1+1) (RankKernel.F J j l u v (p.1+1)) p.2

def full (J : Instance) (j l : ℕ) (D E : Poisson.Primitive) (u v : ℕ)
    (p : ℕ × ℕ × ℕ) :=
  OffSeries.outer J * originalSum J j l D E u v p

/-- The differentiated Petersson error against the two weights. -/
def tracePiece (J : Instance) (j l u v : ℕ) (p : ℕ × ℕ) : ℂ :=
  ((piece J j u p.1 * (alpha J.D p.2 * RankKernel.V J l p.2) *
    off J (v*p.1) p.2 : ℝ) : ℂ)

def modTrace (J : Instance) (j l : ℕ) (D E : Poisson.Primitive) (u v : ℕ) :=
  ∑' k : ℕ, ∑' p : ℕ × ℕ, full J j l D E u v (k,p)

/-- The majorant of the triple series. -/
def majorant (p : ℕ × ℕ × ℕ) :=
  (1/((p.1+1:ℕ):ℝ)^2) * ((1/((p.2.1:ℝ)*√(p.2.1:ℝ))) * (1/((p.2.2:ℝ)*√(p.2.2:ℝ))))

set_option maxHeartbeats 1000000 in
theorem majorant_summable : Summable majorant := by
  have hc2 : Summable (fun k : ℕ => 1/((k+1:ℕ):ℝ)^2) :=
    (summable_nat_add_iff (f := fun k : ℕ => 1/(k:ℝ)^2) 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide))
  have hpair : Summable (fun q : ℕ × ℕ =>
      (1/((q.1:ℝ)*√(q.1:ℝ))) * (1/((q.2:ℝ)*√(q.2:ℝ)))) :=
    root_summable.mul_of_nonneg root_summable (fun _ => by positivity)
      (fun _ => by positivity)
  exact hc2.mul_of_nonneg hpair (fun _ => by positivity) (fun _ => by positivity)

set_option maxHeartbeats 1000000 in
/-- **The triple lattice series converges absolutely.**  Two powers of
decay from each weight and the quadratic vanishing of the Bessel factor
at the origin give a summable majorant in all three variables. -/
theorem absolute (hgs : DiffTrace.GaussianShift) (J : Instance) (j l : ℕ)
    (hT : 1 ≤ T J) (hK : 4 ≤ Sieve.K J) (hell : 2 ≤ MellinBounds.ell J)
    (D E : Poisson.Primitive) {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    Summable (originalSum J j l D E u v) := by
  obtain ⟨M,hM,hbM⟩ := DoublePoisson.Rank.weight_two_powers hgs J hT hell j
  obtain ⟨N,hN,hbN⟩ := DoublePoisson.Rank.weight_two_powers hgs J hT hell l
  refine Summable.of_norm_bounded _ (majorant_summable.mul_left (M*N*(4*π)^2*v)) ?_
  rintro ⟨k,m,n⟩
  refine le_trans (DoublePoisson.Rank.norm_original_le D E J j l u v (k+1) m n) ?_
  rcases Nat.eq_zero_or_pos m with hm|hm
  · rw [DoublePoisson.Rank.kernel_axis J j l u v (k+1) (Or.inl hm), norm_zero]
    unfold majorant
    positivity
  rcases Nat.eq_zero_or_pos n with hn|hn
  · rw [DoublePoisson.Rank.kernel_axis J j l u v (k+1) (Or.inr hn), norm_zero]
    unfold majorant
    positivity
  have hVm : |RankKernel.V J j ((u*m : ℕ):ℝ)| ≤ M / (m:ℝ)^2 := by
    refine le_trans (hbM (u*m) (Nat.mul_pos hu hm)) ?_
    refine div_le_div_of_nonneg_left hM (by positivity) ?_
    have h1 : (1:ℝ) ≤ (u:ℝ) := by exact_mod_cast hu
    have hle : (m:ℝ) ≤ ((u*m : ℕ):ℝ) := by
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  exact kernel_quad J j l hK u hv hm hn (Nat.succ_pos k) hVm (hbN n hn)

set_option maxHeartbeats 1000000 in
/-- **Each pair of indices contributes its Petersson error.** -/
theorem per_indices (hgs : DiffTrace.GaussianShift) (J : Instance) (j l : ℕ)
    (hT : 1 ≤ T J) (hK : 4 ≤ Sieve.K J) (hell : 2 ≤ MellinBounds.ell J)
    (hp : Petersson.Inputs) (D E : Poisson.Primitive)
    (hχ : ∀ n : ℕ, D.χ n = J.D.value n) (hψ : ∀ n : ℕ, E.χ n = J.D.value n)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (p : ℕ × ℕ) :
    (∑' k, full J j l D E u v (k,p)) = tracePiece J j l u v p := by
  obtain ⟨m,n⟩ := p
  have hsum (k : ℕ) : full J j l D E u v (k,m,n) =
      ((piece J j u m * (alpha J.D n * RankKernel.V J l n) : ℝ):ℂ) *
        Petersson.term J (v*m) n (k+1) :=
    (summand J j l D E hχ hψ u v (k+1) m n).symm
  have habs : Summable (full J j l D E u v) :=
    (absolute hgs J j l hT hK hell D E hu hv).mul_left (OffSeries.outer J)
  by_cases hm : m = 0
  · subst hm
    have hz : piece J j u 0 = 0 := by simp [piece, alpha]
    simp [tracePiece, hsum, hz]
  by_cases hn : n = 0
  · subst hn
    have hz : alpha J.D 0 = 0 := by simp [alpha]
    simp [tracePiece, hsum, hz]
  have hs := habs.prod_symm.prod_factor (m,n)
  apply tendsto_nhds_unique hs.hasSum.tendsto_sum_nat
  have h := hp.formula J (by linarith) (v*m) n
    (Nat.mul_pos hv (Nat.pos_of_ne_zero hm)) (Nat.pos_of_ne_zero hn)
  simpa only [tracePiece,Prod.swap_prod_mk,hsum,Complex.ofReal_mul,Finset.mul_sum] using
    h.const_mul ((piece J j u m * (alpha J.D n * RankKernel.V J l n) : ℝ):ℂ)

end QuadraticTwists.Arithmetic.RankOffSeries
