import HilbertNewvectorTable

/-! §23. Schmidt, Some remarks on local newforms for GL(2),
§2.4 (52)–(54), supplies the newvector values. The two-parameter
sum treats both repeated and distinct roots without division. The
L-factor recurrence and its first step are proved here. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset

def satakeSum (α β : ℂ) (n : ℕ) := ∑ i ∈ range (n+1), α^(n-i) * β^i

def satakeValue (q : ℝ) (α β : ℂ) (n : ℕ) :=
  (Real.sqrt q:ℂ)⁻¹ ^ n * satakeSum α β n

theorem satake_step (α β : ℂ) (n : ℕ) :
    satakeSum α β (n+1) = α * satakeSum α β n + β^(n+1) := by
  unfold satakeSum
  rw [sum_range_succ,mul_sum,Nat.sub_self,pow_zero,one_mul]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [show n+1-i = n-i+1 by omega,pow_succ',mul_assoc]

theorem satake_distinct {α β : ℂ} (hne : α ≠ β) (n : ℕ) :
    satakeSum α β n = (α^(n+1)-β^(n+1))/(α-β) := by
  rw [eq_div_iff (sub_ne_zero.mpr hne)]
  induction n with
  | zero => simp [satakeSum]
  | succ n ih =>
    rw [satake_step,add_mul,mul_assoc,ih,pow_succ' α (n+1),pow_succ' β (n+1)]
    ring

theorem satake_repeated (α : ℂ) (n : ℕ) :
    satakeSum α α n = (n+1:ℂ) * α^n := by
  have e (i : ℕ) (hi : i ∈ range (n+1)) : α^(n-i)*α^i = α^n := by
    rw [← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [satakeSum,sum_congr rfl e,sum_const,card_range,nsmul_eq_mul]
  simp

theorem satake_recurrence (α β : ℂ) (hm : α*β = 1) (n : ℕ) :
    satakeSum α β (n+2) = (α+β) * satakeSum α β (n+1) - satakeSum α β n := by
  rw [satake_step α β (n+1),satake_step α β n,pow_succ' β (n+1)]
  linear_combination -(satakeSum α β n) * hm

theorem satake_one (q : ℝ) (α β : ℂ) :
    satakeValue q α β 1 = (α+β) * (Real.sqrt q:ℂ)⁻¹ := by
  rw [satakeValue,satake_step α β 0]
  simp [show satakeSum α β 0 = 1 by simp [satakeSum],mul_comm]

theorem satake_scaled {q : ℝ} (hq : 0 ≤ q) (α β : ℂ) (hm : α*β = 1) (n : ℕ) :
    satakeValue q α β (n+2) = satakeValue q α β 1 * satakeValue q α β (n+1)
      - (q:ℂ)⁻¹ * satakeValue q α β n := by
  have he : (q:ℂ)⁻¹ = ((Real.sqrt q:ℂ)⁻¹)^2 := by
    rw [inv_pow,← Complex.ofReal_pow,Real.sq_sqrt hq]
  rw [satake_one,satakeValue,satakeValue,satakeValue,
    satake_recurrence α β hm,he,pow_add,pow_succ]
  ring

/-- The input gives only the values of W₀, not their recurrences.
The normalized unramified parameters have product one. -/
structure SchmidtValues (q : ℝ) (c : ℕ) (a : ℤ → ℂ) : Prop where
  residue : 1 < q
  neg : ∀ n < 0, a n = 0
  unram : c = 0 → ∃ α β : ℂ, α*β = 1 ∧ ∀ n : ℕ, a n = satakeValue q α β n
  special : c = 1 → ∃ δ : ℂ, δ^2 = 1 ∧ ∀ n : ℕ, a n = (δ / (q:ℂ))^n
  deep : 2 ≤ c → ∀ n, a n = if n = 0 then 1 else 0

variable {q : ℝ} {c : ℕ} {a : ℤ → ℂ} (H : SchmidtValues q c a)
include H

theorem schmidt_zero : a 0 = 1 := by
  by_cases h0 : c = 0
  · obtain ⟨α,β,_,e⟩ := H.unram h0
    simpa [satakeValue,satakeSum] using e 0
  by_cases h1 : c = 1
  · obtain ⟨δ,_,e⟩ := H.special h1
    simpa using e 0
  exact (H.deep (by omega) 0).trans (if_pos rfl)

theorem schmidt_unram (hc : c = 0) (n : ℤ) (hn : 0 < n) :
    a n = a 1 * a (n-1) - (q:ℂ)⁻¹ * a (n-2) := by
  by_cases h1 : n = 1
  · subst n
    rw [sub_self,schmidt_zero H,H.neg (1-2) (by decide),mul_one,mul_zero,sub_zero]
  obtain ⟨α,β,hm,e⟩ := H.unram hc
  obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n-2 by omega)
  rw [show n-1 = ((k+1:ℕ):ℤ) by omega,hk,show n = ((k+2:ℕ):ℤ) by omega,
    e (k+2),e (k+1),e k,show a 1 = _ from e 1]
  exact satake_scaled (zero_le_one.trans H.residue.le) α β hm k

theorem schmidt_special (hc : c = 1) (n : ℤ) (hn : 0 < n) :
    a n = a 1 * a (n-1) := by
  obtain ⟨δ,_,e⟩ := H.special hc
  obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n-1 by omega)
  rw [hk,show n = ((k+1:ℕ):ℤ) by omega,e (k+1),e k,show a 1 = _ from e 1,
    pow_one,pow_succ']

theorem schmidt_special_square (hc : c = 1) : (a 1)^2 = ((q:ℂ)⁻¹)^2 := by
  obtain ⟨δ,hδ,e⟩ := H.special hc
  rw [show a 1 = _ from e 1,pow_one,div_pow,hδ,one_div,inv_pow]

/-- Construct the oldvector table using only the newvector values and
the action of the given translates in the smooth Kirillov model.
In particular b is forced by the first nonconstant shell. -/
def tableFromSchmidt {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {h : X} (H : SchmidtValues q c a)
    {S : Type} [AddCommGroup S] [Module ℂ S] (embed : S →ₗ[ℂ] X)
    (embedding : Function.Injective embed)
    {ι : Type} [Nonempty ι] (kir : S →ₗ[ℂ] (ℤ → ι → ℂ)) (inj : Function.Injective kir)
    (v : S) (hv : embed v = h) (shell : ∀ n i, kir v n i = if n = 0 then 1 else 0)
    (W : ℕ → S) (values : ∀ j n i, kir (W j) n i = a (n-j)) :
    NewvectorTable X h c where
  S := S
  embed := embed
  embedding := embedding
  ι := ι
  kir := kir
  inj := inj
  v := v
  hv := hv
  shell := shell
  W := W
  a := a
  values := values
  neg := H.neg
  zero := schmidt_zero H
  b := a 1
  q := q
  unram := schmidt_unram H
  special := schmidt_special H
  deep := fun hc n hn => (H.deep hc n).trans (if_neg hn.ne')

end QuadraticTwists.Hilbert.Hecke
