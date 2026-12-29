import HilbertKOneImage
import HilbertCompletedOrbital

/-! Identify the two lower row bounds with congruences modulo
the corresponding power of the completed maximal ideal, including
the zeroth power. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain IsLocalRing WithZeroMulInt
open NumberField.RingOfIntegers.HeightOneSpectrum
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "O" => w.maximalIdeal.adicCompletionIntegers F
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)

theorem level_congruence (r : ℕ) (z : K) :
    ‖z‖ ≤ (q^r)⁻¹ ↔ ∃ x : O, x ∈ (maximalIdeal O)^r ∧ (x:K) = z := by
  let v := w.maximalIdeal
  letI := completion_dvr v
  obtain ⟨p,hp⟩ := completion_generator v
  have he := completion_power v p hp r
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast] at he
  have hi := (IsDiscreteValuationRing.irreducible_iff_uniformizer p).mp
    (completion_prime v p hp)
  rw [hi,Ideal.span_singleton_pow,← he]
  have hn : ‖z‖ ≤ ‖algebraMap O K (p^r)‖ ↔
      Valued.v z ≤ Valued.v (algebraMap O K (p^r)) :=
    (toNNReal_strictMono (one_lt_absNorm_nnreal v)).le_iff_le
  rw [hn]
  constructor
  · intro h
    obtain ⟨x,hx⟩ := (completion_integers v).exists_of_le_one
      (h.trans ((completion_integers v).map_le_one _))
    refine ⟨x,Ideal.mem_span_singleton.mpr ((completion_integers v).dvd_iff_le.mpr ?_),hx⟩
    rwa [hx]
  rintro ⟨x,hx,rfl⟩
  exact (completion_integers v).dvd_iff_le.mp (Ideal.mem_span_singleton.mp hx)

theorem kOne_congruence (r : ℕ) (m : InvertibleAt w) :
    kOneRep w r m ↔ ‖m.val.det‖ = 1 ∧ ‖m.val 0 0‖ ≤ 1 ∧ ‖m.val 0 1‖ ≤ 1 ∧
      (∃ x : O, x ∈ (maximalIdeal O)^r ∧ (x:K) = m.val 1 0) ∧ ‖m.val 1 1‖ ≤ 1 ∧
      (∃ y : O, y ∈ (maximalIdeal O)^r ∧ (y:K) = m.val 1 1 - 1) := by
  simp only [kOneRep,levelRep,level_congruence,and_assoc]

end QuadraticTwists.Hilbert.Hecke
