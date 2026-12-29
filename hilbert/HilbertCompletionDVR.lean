import HilbertWWDVR
import Mathlib.NumberTheory.NumberField.FinitePlaces

/-! The actual closed unit ball in F_v is a DVR. Minimize the
nonnegative order of a nonzero ideal element, including at ramified primes. -/
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain HeightOneSpectrum IsLocalRing Multiplicative
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "Kv" => v.adicCompletion F
local notation "Ov" => v.adicCompletionIntegers F

theorem completion_integers : (Valued.v (R := Kv)).Integers Ov :=
  ⟨Subtype.coe_injective, fun x => x.property, fun x hx => ⟨⟨x,hx⟩,rfl⟩⟩

theorem completion_order (x : Ov) (hx : x ≠ 0) :
    ∃ n : ℕ, Valued.v (x:Kv) = ofAdd (-(n:ℤ)) := by
  have he : Valued.v (x:Kv) ≠ 0 := (Valuation.ne_zero_iff _).mpr
    (fun h => hx (Subtype.ext h))
  obtain ⟨m,hm⟩ : ∃ m : ℤ, Valued.v (x:Kv) = ofAdd m :=
    ⟨(WithZero.unzero he).toAdd,(WithZero.coe_unzero he).symm⟩
  have h : Valued.v (x:Kv) ≤ 1 := x.property
  rw [hm,← WithZero.coe_one,WithZero.coe_le_coe,← ofAdd_zero,ofAdd_le] at h
  exact ⟨(-m).toNat,by rw [hm,show -(((-m).toNat):ℤ) = m by omega]⟩

theorem completion_generator :
    ∃ p : Ov, Valued.v (p:Kv) = ofAdd (-1:ℤ) := by
  obtain ⟨a,ha⟩ := v.intValuation_exists_uniformizer
  refine ⟨algebraMap (𝓞 F) Ov a,?_⟩
  change Valued.v (algebraMap (𝓞 F) Kv a) = _
  rw [valuedAdicCompletion_eq_valuation,valuation_eq_intValuationDef,ha]

theorem completion_dvr : IsDiscreteValuationRing Ov := by
  classical
  letI : IsPrincipalIdealRing Ov := by
    constructor
    intro S
    by_cases h : S = ⊥
    · rw [h]; infer_instance
    obtain ⟨x,hx,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    have hex : ∃ n : ℕ, ∃ a ∈ S, Valued.v (a:Kv) = ofAdd (-(n:ℤ)) := by
      obtain ⟨n,hn⟩ := completion_order v x h0
      exact ⟨n,x,hx,hn⟩
    obtain ⟨a,ha,he⟩ := Nat.find_spec hex
    refine (Submodule.isPrincipal_iff S).mpr ⟨a,le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem S).mpr ha)⟩
    intro y hy
    change y ∈ Ideal.span {a}
    rw [Ideal.mem_span_singleton]
    by_cases hz : y = 0
    · simp [hz]
    obtain ⟨n,hn⟩ := completion_order v y hz
    apply (completion_integers v).dvd_iff_le.mpr
    change Valued.v (y:Kv) ≤ Valued.v (a:Kv)
    rw [he,hn,WithZero.coe_le_coe,ofAdd_le,neg_le_neg_iff,Int.ofNat_le]
    exact Nat.find_min' hex ⟨y,hy,hn⟩
  constructor
  obtain ⟨p,hp⟩ := completion_generator v
  have hm : p ∈ maximalIdeal Ov := by
    apply (Valuation.mem_maximalIdeal_iff Kv Valued.v).mpr
    rw [hp,← WithZero.coe_one,WithZero.coe_lt_coe,← ofAdd_zero,ofAdd_lt]
    norm_num
  intro h
  rw [h,Ideal.mem_bot] at hm
  rw [hm] at hp
  simp at hp

theorem completion_prime (p : Ov) (hp : Valued.v (p:Kv) = ofAdd (-1:ℤ)) :
    Irreducible p := by
  letI := completion_dvr v
  apply (IsDiscreteValuationRing.irreducible_iff_uniformizer p).mpr
  ext x
  rw [Ideal.mem_span_singleton,(completion_integers v).dvd_iff_le]
  change x ∈ maximalIdeal Ov ↔ Valued.v (x:Kv) ≤ Valued.v (p:Kv)
  refine (Valuation.mem_maximalIdeal_iff Kv Valued.v).trans ?_
  rw [hp]
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨n,hn⟩ := completion_order v x hx
  rw [hn,WithZero.coe_lt_one,← ofAdd_zero,ofAdd_lt,WithZero.coe_le_coe,ofAdd_le]
  omega

end QuadraticTwists.Hilbert.Hecke
