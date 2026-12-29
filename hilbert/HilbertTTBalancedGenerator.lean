import HilbertTTDivisorProduct
import HilbertArchLattice
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.FundamentalCone

/-! §27, v1 lines 6124–6146. Following the fundamental-domain argument
in Mathlib's NumberField.mixedEmbedding.fundamentalCone.exists_unit_smul_mem,
reduce half the centered logarithms. Squaring the translating unit
keeps the chosen narrow generator positive at every real embedding. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
open Finset Oscillation Real
open scoped Classical nonZeroDivisors
variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "W" => {w : InfinitePlace F // w ≠ w₀}
local notation "a₀" => arch IsTotallyReal.isReal
set_option maxHeartbeats 1400000

theorem tt_log_reduce : ∃ B : ℝ, 0 ≤ B ∧ ∀ y : V → ℝ, (∑ w, y w) = 0 →
    ∃ ε : (𝓞 F)ˣ, ∀ w : V, |2 * log (w (ε:F)) + y w| ≤ B := by
  let b := (basisUnitLattice F).ofZLatticeBasis ℝ
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp (ZSpan.fundamentalDomain_isBounded b)
  let L := 2 * |R|
  refine ⟨L + Fintype.card W * L,by unfold L; positivity,?_⟩
  intro y hy
  let x : logSpace F := fun w => y w.val / 2
  have he : ∃ z : unitLattice F, z.val + x ∈ ZSpan.fundamentalDomain b := by
    obtain ⟨⟨e,h⟩,hh,_⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b x
    exact ⟨⟨e,by rwa [← Basis.ofZLatticeBasis_span ℝ (unitLattice F)]⟩,hh⟩
  obtain ⟨⟨_,⟨u,_,rfl⟩⟩,hu⟩ := he
  let ε := u.toMul
  have h : ‖logEmbedding F (Additive.ofMul ε) + x‖ ≤ R := hR _ hu
  let g := fun w : V => 2 * log (w (ε:F)) + y w
  have hbound (w : W) : |g w.val| ≤ L := by
    have hh := (norm_le_pi_norm (logEmbedding F (Additive.ofMul ε) + x) w).trans
      (h.trans (le_abs_self R))
    rw [Real.norm_eq_abs,Pi.add_apply,logEmbedding_component,mult,
      if_pos (IsTotallyReal.isReal w.val),Nat.cast_one,one_mul] at hh
    change |log (w.val (ε:F)) + y w.val / 2| ≤ |R| at hh
    unfold g L
    rw [abs_le] at hh ⊢
    constructor <;> linarith
  have hs : ∑ w, g w = 0 := by
    have hz := sum_mult_mul_log ε
    simp only [mult,if_pos (IsTotallyReal.isReal _),Nat.cast_one,one_mul] at hz
    simp only [g,sum_add_distrib,← mul_sum,hz,hy,mul_zero,add_zero]
  refine ⟨ε,?_⟩
  intro w
  change |g w| ≤ _
  by_cases hw : w = w₀
  · subst w
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀,add_eq_zero_iff_eq_neg] at hs
    rw [hs,abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (fun i _ => hbound i)).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact le_add_of_nonneg_left (by unfold L; positivity)
  · exact (hbound ⟨w,hw⟩).trans (le_add_of_nonneg_right (by unfold L; positivity))


theorem tt_balanced_generator : ∃ B : ℝ, 1 ≤ B ∧
    ∀ C I : Ideal (𝓞 F), (∃ a : 𝓞 F, Ideal.span {a} = C*I ∧ ∀ w : V, 0 < a₀ (a:F) w) →
    ∃ α : F, FractionalIdeal.spanSingleton (𝓞 F)⁰ α =
      (↑(C*I) : FractionalIdeal (𝓞 F)⁰ F) ∧
      ∀ w : V, 0 < a₀ α w ∧
        let P := (Ideal.absNorm (C*I):ℝ) ^ (1 / (Fintype.card V : ℝ))
        P / B ≤ a₀ α w ∧ a₀ α w ≤ B * P := by
  obtain ⟨R,hR,h⟩ := tt_log_reduce F
  refine ⟨exp R,Real.one_le_exp_iff.mpr hR,?_⟩
  rintro C I ⟨a,ha,hpos⟩
  let d := (Fintype.card V:ℝ)
  have hd : d ≠ 0 := by unfold d; positivity
  let N := (Ideal.absNorm (C*I):ℝ)
  have hp : ∏ w : V, a₀ (a:F) w = N := by
    have he := arch_norm IsTotallyReal.isReal (a:F)
    simp only [abs_of_pos (hpos _)] at he
    rw [he,← Algebra.coe_norm_int]
    unfold N
    rw [← ha,Ideal.absNorm_span_singleton]
    simp [Int.cast_natAbs]
  have hn : 0 < N := hp ▸ prod_pos (fun w _ => hpos w)
  let y := fun w : V => log (a₀ (a:F) w) - log N / d
  have hy : ∑ w, y w = 0 := by
    simp only [y,sum_sub_distrib,← Real.log_prod _ _ (fun w _ => (hpos w).ne'),
      hp,sum_const,card_univ,nsmul_eq_mul]
    change log N - d * (log N / d) = 0
    field_simp
  obtain ⟨ε,hε⟩ := h y hy
  let b : 𝓞 F := (ε.val)^2 * a
  refine ⟨(b:F),?_,?_⟩
  · have hb : Ideal.span {b} = C*I :=
      (Ideal.span_singleton_mul_left_unit (ε.isUnit.pow 2) a).trans ha
    rw [← hb,FractionalIdeal.coeIdeal_span_singleton]
  intro w
  have hb : a₀ (b:F) w = (w (ε:F))^2 * a₀ (a:F) w := by
    have he : w (ε:F) = |a₀ (ε:F) w| := by
      rw [arch,← Real.norm_eq_abs,norm_embedding_of_isReal]
    rw [he,sq_abs]
    simp [b,arch]
  have he : 0 < w (ε:F) := by rw [InfinitePlace.pos_iff]; simp
  have hbpos : 0 < a₀ (b:F) w := by rw [hb]; exact mul_pos (pow_pos he _) (hpos w)
  refine ⟨hbpos,?_⟩
  let P := N ^ (1/d)
  have hP : 0 < P := Real.rpow_pos_of_pos hn _
  have heq : log (a₀ (b:F) w) = 2 * log (w (ε:F)) + log (a₀ (a:F) w) := by
    rw [hb,log_mul (pow_ne_zero _ he.ne') (hpos w).ne',log_pow]
    norm_num
  have hl : log P = log N / d := by
    rw [show P = N ^ (1/d) from rfl,Real.log_rpow hn]
    ring
  have hu := abs_le.mp (hε w)
  unfold y at hu
  change P / exp R ≤ a₀ (b:F) w ∧ a₀ (b:F) w ≤ exp R * P
  rw [← Real.log_le_log_iff (div_pos hP (exp_pos R)) hbpos,
    ← Real.log_le_log_iff hbpos (mul_pos (exp_pos R) hP),
    log_div hP.ne' (exp_pos R).ne',log_mul (exp_pos R).ne' hP.ne',hl,heq,log_exp]
  constructor <;> linarith

end QuadraticTwists.Hilbert.Hecke
