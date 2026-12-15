import QuadraticTwists.VarySquareTrace

/-! # Linear mollified moments along varying twists in §20.3, adapting MovingLinear -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VarySquare
open LogTilt Sieve Finset Real Filter Topology TraceError PrimeMoment ShortGaussian Transfer Gaussian
open LinearGaussian MeasureTheory

variable (J : ℕ → Instance) (P : Finset ℕ) {δ M a : ℝ}
    (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (hd : 0 ≤ δ) (hm : 0 < M) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) (ha : 0 < a)
    (ha' : a < (1-2*δ)/3) (hsig : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
include E hp hd hm hw hq ha ha' hsig

/-- The only row-specific input needed is the normalized return limit. -/
def ReturnLimit (T : ℕ → Finset ℕ) (x y : ℕ → ℕ → ℝ) : Prop :=
  ∀ i j : ℕ, Tendsto (fun k => mixed (T k) (x k) (y k) i j 1) atTop (𝓝 (wick i * wick j))

theorem linear_basis (H : FirstMoment.External) (hh : SecondStart.Hecke)
    {x y : ℕ → ℕ → ℝ} (hy' : RowBound x y)
    (hr : ReturnLimit (shortSet J P a) x y)
    (i j s : ℕ) (hs : LocalIndex P s) :
    Tendsto (fun k => mean (J k).F (fun t => eigen (J k).F t s *
      ((box (J k) P a).value t * monomial J (shortSet J P a) x y i j k t))) atTop
        (𝓝 (if s = 1 then wick i * wick j else 0)) := by
  have hlim := hr i j
  obtain ⟨L,hL,hbase⟩ := moving_base J P E hp hd hm hw hq ha ha' hsig H hh hs (i+j)
  let z : ℝ := if s = 1 then 1 else 0
  have hmain := hlim.const_mul z
  have hval : z * (wick i * wick j) = if s = 1 then wick i * wick j else 0 := by
    unfold z; split <;> simp
  rw [← hval]
  refine hmain.congr_dist ?_
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (error_decay J P hw E hp (i+j) L)
  filter_upwards [hbase,hy',
    hw.eventually (Y_top.eventually (eventually_ge_atTop 1))] with k hk hb hy
  let S := shortSet J P a k
  have hsub : S ⊆ sets J P k := by
    intro p h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    obtain ⟨hp',ho⟩ := mem_sdiff.mp h₁
    exact mem_sdiff.mpr ⟨Typical.ProductRule.prime_mem (mem_filter.mp hp').2 h₂,
      fun hh => ho (mem_union_left _ hh)⟩
  have hs' (p : ℕ) (h : p ∈ S) : (p:ℝ) ≤ Y (K (J k)) := (mem_filter.mp h).2
  have he := expansion (fun p h => (Typical.Compare.small_mem h).1) hy hs' hh (a := x k) (b := y k)
    (fun p _ => (hb p).1) (fun p _ => (hb p).2)
    (mul_nonneg hL.le (exp_pos _).le) (J k).F
    (fun t => eigen (J k).F t s * (box (J k) P a).value t) z i j hk
  rw [Real.dist_eq,abs_sub_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by positivity : 0 ≤ (∑ p ∈ S, 1/(p:ℝ)) + ((i+j:ℕ):ℝ))
    (add_le_add (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) le_rfl)
    (i+j)) (mul_nonneg hL.le (exp_pos _).le))
  simpa only [monomial,mul_assoc] using he

end QuadraticTwists.Arithmetic.Joint.VarySquare
