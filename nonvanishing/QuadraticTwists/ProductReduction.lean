import QuadraticTwists.ProductTrace

/-! # Reduction of the pointwise mixed estimate to retained Fourier integrals

The approximation premise below is a remaining obligation of §20.1. It
contains no estimate on the average over forms or on the divisor sum. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.MixedTrace
open Finset Real DoublePoisson Poisson ProductPeriod Sieve TraceError SaddleSum

variable {ι : Type} (T : Partition ι)

/-- One approximation for each Hecke factorization, before summing the
frequencies, moduli, or divisors. -/
def Retained (P : Pair) (u v : ℕ) (B : ℝ) :=
  let Z := P.D₁.q * P.D₂.q * v
  ∃ I : Triple → ℂ,
    (∀ t ∈ candidates Z, ‖I t‖ ≤ t.1 * √((P.D₁.q:ℝ)*P.D₂.q) * B / factor Z t) ∧
    ‖separate P T u v -
      ∑ t ∈ candidates Z, entry (Gauss.data P.D₁) (Gauss.data P.D₂) v t * I t‖ ≤ B

theorem from_retained [Countable ι] (A : Formula) (H : FirstMoment.External)
    (hh : SecondStart.Hecke) (hd : Cost.DivisorBound) {ε : ℝ} (he : 0 < ε)
    {M : ℝ} (hm : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Pair, 8 ≤ K (left P) → P.D₂.q < P.D₁.q →
      ∀ r : ℕ, 0 < r → (P.D₁.q:ℝ)*P.D₂.q*r ≤ K (left P) →
      (∀ u ∈ r.divisors, Retained T P u (r/u) (M*K (left P)^(-1/2+ε/3))) →
      |mixedError P r| ≤ C*K (left P)^(-1/2+ε)*√((P.D₁.q:ℝ)*P.D₂.q*r) := by
  have ht : 0 < ε/3 := by positivity
  obtain ⟨C,hC,h⟩ := uniform_sum hd ht
  obtain ⟨D,hD,hτ⟩ := hd _ ht
  obtain ⟨L,hL,hl⟩ := MixedDiagonal.product_diagonal H.contour hd he
  refine ⟨8*π*D*(1+C)*M+L,by positivity,?_⟩
  intro P hk hlt r hr hq hres
  let w := K (left P)
  let z := (P.D₁.q:ℝ)*P.D₂.q
  have h₁ : 1 ≤ (P.D₁.q:ℝ) := by exact_mod_cast P.D₁.positive
  have h₂ : 1 ≤ (P.D₂.q:ℝ) := by exact_mod_cast P.D₂.positive
  have hz : 1 ≤ z := one_le_mul_of_one_le_of_one_le h₁ h₂
  have hw : 1 ≤ w := (weight_gt _).le
  have hw' := one_pos.trans_le hw
  have hz' := one_pos.trans_le hz
  have hrw : (r:ℝ) ≤ w := (le_mul_of_one_le_left (Nat.cast_nonneg r) hz).trans hq
  let B := M*w^(-1/2+ε/3)
  have hb : 0 ≤ B := by unfold B; positivity
  have hs (u : ℕ) (hu : u ∈ r.divisors) :
      ‖separate P T u (r/u)‖ ≤ ((1+C)*w^(ε/3)*B*√z) * √((r/u:ℕ):ℝ) := by
    let v := r/u
    have hv : 0 < v := (indices hu).2
    have hvw : z*v ≤ w := (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.div_le_self r u)) hz'.le).trans hq
    obtain ⟨I,hi,hi'⟩ := hres u hu
    have hu' := h (Gauss.data P.D₁) (Gauss.data P.D₂) v hv w B hw hvw hb I hi
    have bound (x y : ℂ) : ‖x‖ ≤ ‖x-y‖+‖y‖ := by simpa using norm_add_le (x-y) y
    have hn := (bound _ _).trans (add_le_add hi' hu')
    have hv1 : 1 ≤ (v:ℝ) := by exact_mod_cast hv
    have hb' : B ≤ w^(ε/3)*B*√(z*v) :=
      (le_mul_of_one_le_left hb (one_le_rpow hw ht.le)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hz hv1)))
    change ‖separate P T u v‖ ≤ B + C*w^(ε/3)*B*√(z*v) at hn
    refine hn.trans ((add_le_add hb' (le_refl (C*w^(ε/3)*B*√(z*v)))).trans_eq ?_)
    unfold v
    rw [Real.sqrt_mul hz'.le]; ring
  have ha := separate_bound P T (by positivity : 0 ≤ (1+C)*w^(ε/3)*B*√z) hs
  have hd' := (hτ r hr).trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hrw ht.le) hD.le)
  have ho := ha.trans (mul_le_mul_of_nonneg_right hd' (by positivity))
  have hdg := hl P hk _ hr hq
  have hsum := norm_add_le (separate_off P T r) (error P r : ℂ)
  rw [← separate_split P T A H hh (by linarith) hlt r hr,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_eq_abs] at hsum
  refine hsum.trans ((add_le_add ho hdg).trans_eq ?_)
  change D*w^(ε/3) * (8*π*((1+C)*w^(ε/3)*B*√z)*√(r:ℝ)) +
    L*w^(-1/2+ε)*√(z*r) = (8*π*D*(1+C)*M+L)*w^(-1/2+ε)*√(z*r)
  have heq : w^(-1/2+ε) = w^(ε/3)*w^(ε/3)*w^(-1/2+ε/3) := by
    rw [← rpow_add hw',← rpow_add hw']; congr 1; ring
  rw [heq,Real.sqrt_mul hz'.le]
  unfold B; ring

end QuadraticTwists.Arithmetic.MixedTrace
