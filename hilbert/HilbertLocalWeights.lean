import HilbertLevelOneActions

/-! §23. Local conductor and sign multipliers. At conductor zero
only the positive label occurs. The unused negative label remains
in the finite boxes with weight zero. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset
open scoped Classical

abbrev LocalLabel := ℕ × Bool
abbrev JointLabel := LocalLabel × LocalLabel

def labelSign (s : Bool) : ℝ := if s then 1 else -1
def admissibleLabel (p : LocalLabel) : Prop := p.1 = 0 → p.2 = true

def localLabels (R : ℕ) : Finset LocalLabel := range (R+1) ×ˢ univ

theorem mem_labels {R : ℕ} {p : LocalLabel} : p ∈ localLabels R ↔ p.1 ≤ R := by
  simp [localLabels,Nat.lt_succ_iff]

theorem label_sign_square (s : Bool) : labelSign s ^ 2 = 1 := by
  cases s <;> norm_num [labelSign]

theorem sign_projection (s t : Bool) :
    (1 + labelSign s * labelSign t) / 2 = if s = t then 1 else 0 := by
  cases s <;> cases t <;> norm_num [labelSign]

def levelValue (c r : ℕ) : ℝ := if c ≤ r then 1 else 0
def companionValue (x : ℝ) (p : LocalLabel) : ℝ :=
  if p.1 = 0 then -x else if p.1 = 1 then labelSign p.2 else 0

theorem companion_complex (x : ℝ) (p : LocalLabel) :
    (companionValue x p:ℂ) = frickeScalar p.1 x (labelSign p.2) := by
  unfold companionValue frickeScalar
  split_ifs <;> simp

/-- p is the representation label and u the requested label. The
only spread of mass occurs for a spherical representation. -/
def localWeight (m : ℕ) (x : ℝ) (p u : LocalLabel) : ℝ :=
  if p.1 = 0 then
    (if u = (0,true) then 1 - x^(2*m) else 0) +
    (if u = (1,true) then x^(2*m) * ((1-x)/2) else 0) +
    (if u = (1,false) then x^(2*m) * ((1+x)/2) else 0)
  else if u = p then 1 else 0

theorem companion_power (m : ℕ) (hm : 0 < m) (x : ℝ) (p : LocalLabel) :
    companionValue x p ^ (2*m) =
      if p.1 = 0 then x^(2*m) else if p.1 = 1 then 1 else 0 := by
  unfold companionValue
  split
  · rw [pow_mul,neg_sq,pow_mul]
  split
  · rw [pow_mul,label_sign_square,one_pow]
  exact zero_pow (by omega)

theorem spherical_weight (m : ℕ) (hm : 0 < m) (x : ℝ) (p : LocalLabel) :
    localWeight m x p (0,true) = levelValue p.1 1 - companionValue x p ^ (2*m) := by
  rw [companion_power m hm]
  rcases p with ⟨_ | _ | c,s⟩ <;> simp [localWeight,levelValue]

theorem impossible_weight (m : ℕ) (x : ℝ) (p : LocalLabel) :
    localWeight m x p (0,false) = 0 := by
  rcases p with ⟨_ | c,s⟩ <;> simp [localWeight]

theorem conductor_one_weight (m : ℕ) (hm : 0 < m) (x : ℝ) (p : LocalLabel) (s : Bool) :
    localWeight m x p (1,s) = companionValue x p ^ (2*m) *
      ((levelValue p.1 1 + labelSign s * companionValue x p)/2) := by
  rw [companion_power m hm]
  rcases p with ⟨_ | _ | c,t⟩
  · cases s <;> simp [localWeight,levelValue,companionValue,labelSign,sub_eq_add_neg]
  · simp [localWeight,levelValue,companionValue,sign_projection]
  simp [localWeight]

theorem deep_weight (m : ℕ) (x : ℝ) (p : LocalLabel) (r : ℕ) (hr : 2 ≤ r) (s : Bool) :
    localWeight m x p (r,s) =
      if p.1 = r then (1 + labelSign s * labelSign p.2)/2 else 0 := by
  rcases p with ⟨c,t⟩
  have h0 : r ≠ 0 := by omega
  have h1 : r ≠ 1 := by omega
  by_cases hc : c = 0
  · simp [hc,localWeight,h0,h1,Ne.symm h0]
  simp only [localWeight,hc,if_false,sign_projection,Prod.mk.injEq]
  by_cases he : c = r
  · simp [he]
  simp [he,Ne.symm he]

end QuadraticTwists.Hilbert.Hecke
