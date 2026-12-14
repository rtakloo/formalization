import QuadraticTwists.OffSeries
import QuadraticTwists.DoubleBasic
import QuadraticTwists.Kernel

/-! # The original lattice expression in both Poisson transformations -/
noncomputable section
namespace QuadraticTwists.Arithmetic.OffSeries
open Filter Topology Real Finset Sieve TraceError Functional SecondStart
open DoublePoisson

variable (J : Instance)

def outer : ℂ := 2*(π:ℂ)*(-1:ℂ)^J.F.halfWeight

theorem outer_ne : outer J ≠ 0 := by
  unfold outer
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    (pow_ne_zero _ (by norm_num))

theorem char_eq (D : Poisson.Primitive) (hχ : ∀ n : ℕ, D.χ n = J.D.value n) (m : ℕ) :
    (alpha J.D m : ℂ) = D.χ m / (√(m:ℝ):ℂ) := by
  rw [hχ,FirstMoment.chi_real,alpha,Complex.ofReal_div]

theorem mixed_summand (L : Instance) (D E : Poisson.Primitive)
    (hχ : ∀ n : ℕ, D.χ n = J.D.value n) (hψ : ∀ n : ℕ, E.χ n = L.D.value n)
    (u v c m n : ℕ) :
    ((piece J u m * (alpha L.D n * V L n) : ℝ):ℂ) * Petersson.term J (v*m) n c =
      outer J * original D E v c (Kernel.F J L u v c) (m,n) := by
  dsimp only [piece,Petersson.term,outer,original]
  rw [Kernel.F_nat]
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat,
    char_eq J D hχ,char_eq L E hψ,div_eq_mul_inv,mul_inv_rev,Complex.ofReal_inv]
  ring

theorem kernel_original (D : Poisson.Primitive) (hχ : ∀ n : ℕ, D.χ n = J.D.value n)
    (u v c : ℕ) :
    kernel J u v c = outer J * ∑' p, original D D v c (Kernel.F J J u v c) p := by
  rw [kernel,← tsum_mul_left]
  apply tsum_congr
  rintro ⟨m,n⟩
  exact mixed_summand J J D D hχ hχ u v c m n

theorem original_absolute (D : Poisson.Primitive) (hχ : ∀ n : ℕ, D.χ n = J.D.value n)
    (H : MellinBounds.Inputs) (hk : 6 ≤ K J) {u v : ℕ}
    (hu : 0 < u) (hv : 0 < v) :
    Summable (fun p : ℕ × ℕ × ℕ =>
      original D D v (p.1+1) (Kernel.F J J u v (p.1+1)) p.2) := by
  apply ((absolute J H hk hu hv).mul_left (outer J)⁻¹).congr
  rintro ⟨k,m,n⟩
  simp only [full,summand,mixed_summand J J D D hχ hχ,inv_mul_cancel_left₀ (outer_ne J)]



theorem mixed_absolute (L : Instance) (D E : Poisson.Primitive)
    (hχ : ∀ n : ℕ, D.χ n = J.D.value n) (hψ : ∀ n : ℕ, E.χ n = L.D.value n)
    (H : MellinBounds.Inputs) (hk : 6 ≤ K J) (hl : 6 ≤ K L) {u v : ℕ}
    (hu : 0 < u) (hv : 0 < v) :
    Summable (fun p : ℕ × ℕ × ℕ =>
      original D E v (p.1+1) (Kernel.F J L u v (p.1+1)) p.2) := by
  have hs := (scales J H hk hu).mul_of_nonneg (scales L H hl one_pos) (nonneg J u) (nonneg L 1)
  have hnn : 0 ≤ fun p : ℕ × ℕ => scale J u p.1 * scale L 1 p.2 :=
    fun p => mul_nonneg (nonneg J u p.1) (nonneg L 1 p.2)
  have hc : Summable (fun k : ℕ => 1 / (↑(k+1:ℕ):ℝ)^2) :=
    (summable_nat_add_iff (f := fun k : ℕ => 1/(k:ℝ)^2) 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide))
  have hn : 0 ≤ fun k : ℕ => 1 / (↑(k+1:ℕ):ℝ)^2 := fun _ => by
    simp only [Pi.zero_apply]
    positivity
  let f := fun p : ℕ × ℕ × ℕ => original D E v (p.1+1) (Kernel.F J L u v (p.1+1)) p.2
  suffices h : Summable (fun p => outer J * f p) from
    (h.mul_left (outer J)⁻¹).congr (fun _ => inv_mul_cancel_left₀ (outer_ne J) _)
  refine Summable.of_norm_bounded _ ((hc.mul_of_nonneg hs hn hnn).mul_left (cap J v)) ?_
  rintro ⟨k,m,n⟩
  dsimp only [f]
  rw [← mixed_summand J L D E hχ hψ]
  by_cases hm : m = 0
  · simp [hm,piece,alpha,scale]
  by_cases hn : n = 0
  · simp [hn,piece,alpha,scale]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  apply (mul_le_mul_of_nonneg_left (all_moduli J (by linarith) hv (Nat.pos_of_ne_zero hm)
    (Nat.pos_of_ne_zero hn) (Nat.succ_pos k))
    (by positivity : 0 ≤ |piece J u m| * |alpha L.D n * V L n|)).trans_eq
  simp only [scale,piece,one_mul]
  ring

end QuadraticTwists.Arithmetic.OffSeries
