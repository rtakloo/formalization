import HilbertSatakeRadius

/-! §23. Evaluating the signed conductor polynomials on one
representation. The identity endomorphism between two exact
cutoffs is never required to be a smooth group test. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open scoped Classical
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
local notation "ip" => inner (𝕜:=ℂ)

structure ShellOperators (h : X) (c : ℕ) (x ε : ℂ) where
  E : ℕ → Module.End ℂ X
  V : Module.End ℂ X
  J : ℕ → Module.End ℂ X
  unit : ‖h‖ = 1
  cutoff : ∀ r, 1 ≤ r → ∀ v, E r v = (if c ≤ r then (1:ℂ) else 0) • (ip h v • h)
  companion : ∀ v, V v = frickeScalar c x ε • (ip h v • h)
  sign : 2 ≤ c → J c h = ε • h

variable {h : X} {c : ℕ} {z ε : ℂ} (S : ShellOperators h c z ε)

def shellOp (m : ℕ) (u : LocalLabel) : Module.End ℂ X :=
  if u.1 = 0 then
    if u.2 then S.E 1 - S.V^(2*m) else 0
  else if u.1 = 1 then
    (2:ℂ)⁻¹ • (S.V^(2*m) * (S.E 1 + (labelSign u.2:ℂ) • S.V))
  else
    let D := S.E u.1 - S.E (u.1-1)
    (2:ℂ)⁻¹ • (D * (1 + (labelSign u.2:ℂ) • S.J u.1) * D)

theorem shell_product (hh : ‖h‖ = 1) {T U : Module.End ℂ X} {a b : ℂ}
    (ht : ∀ v, T v = a • (ip h v • h)) (hu : ∀ v, U v = b • (ip h v • h)) (v : X) :
    (T * U) v = (a*b) • (ip h v • h) := by
  rw [Module.End.mul_apply,hu,map_smul,map_smul,ht,inner_self_eq_norm_sq_to_K,hh]
  simp [smul_smul]
  congr 1
  ring

theorem line_power (hh : ‖h‖ = 1) {T : Module.End ℂ X} {a : ℂ}
    (ht : ∀ v, T v = a • (ip h v • h)) (n : ℕ) (hn : 0 < n) (v : X) :
    (T^n) v = a^n • (ip h v • h) := by
  induction n generalizing v with
  | zero => omega
  | succ n ih =>
    by_cases h0 : n = 0
    · simpa [h0] using ht v
    rw [pow_succ,pow_succ]
    exact shell_product hh (ih (by omega)) ht v

theorem shell_difference (r : ℕ) (hr : 2 ≤ r) (v : X) :
    (S.E r - S.E (r-1)) v = if c = r then ip h v • h else 0 := by
  rw [LinearMap.sub_apply,S.cutoff _ (by omega),S.cutoff _ (by omega)]
  split_ifs <;> first | omega | simp

theorem shell_high (m r : ℕ) (hr : 2 ≤ r) (s : Bool) (v : X) :
    shellOp S m (r,s) v =
      (if c = r then (1 + (labelSign s:ℂ)*ε)/2 else 0) • (ip h v • h) := by
  have h0 : r ≠ 0 := by omega
  have h1 : r ≠ 1 := by omega
  simp only [shellOp,h0,h1,if_false,LinearMap.smul_apply,Module.End.mul_apply,
    shell_difference S r hr]
  by_cases he : c = r
  · subst r
    simp only [if_true,LinearMap.add_apply,Module.End.one_apply,LinearMap.smul_apply,
      map_smul,S.sign hr,inner_add_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
      S.unit,RCLike.ofReal_one,one_pow,smul_smul]
    congr 1
    ring
  simp [he]


variable {x : ℝ} {p : LocalLabel}
  (A : ShellOperators h p.1 (x:ℂ) (labelSign p.2:ℂ))

theorem shell_transform (m : ℕ) (hm : 0 < m) (u : LocalLabel) (v : X) :
    shellOp A m u v = (localWeight m x p u:ℂ) • (ip h v • h) := by
  have hV (z : X) : A.V z = (companionValue x p:ℂ) • (ip h z • h) := by
    rw [companion_complex,A.companion]
  have hE (z : X) : A.E 1 z = (levelValue p.1 1:ℂ) • (ip h z • h) := by
    rw [A.cutoff 1 le_rfl,levelValue]
    split <;> simp
  have hp := line_power A.unit hV (2*m) (by omega)
  rcases u with ⟨_ | _ | c,s⟩
  · cases s
    · simp [shellOp,impossible_weight]
    simp only [shellOp,if_true,LinearMap.sub_apply,hE,hp,spherical_weight m hm,
      Complex.ofReal_sub,Complex.ofReal_pow,sub_smul]
  · have he (z : X) : (A.E 1 + (labelSign s:ℂ) • A.V) z =
        ((levelValue p.1 1:ℂ) + (labelSign s:ℂ) * (companionValue x p:ℂ)) • (ip h z • h) := by
      rw [LinearMap.add_apply,LinearMap.smul_apply,hE,hV,add_smul,mul_smul]
    change ((2:ℂ)⁻¹ • (A.V^(2*m) * (A.E 1 + (labelSign s:ℂ) • A.V))) v =
      (localWeight m x p (1,s):ℂ) • (ip h v • h)
    simp only [LinearMap.smul_apply,
      shell_product A.unit hp he,conductor_one_weight m hm,
      Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_add,
      Complex.ofReal_ofNat,smul_smul]
    congr 1
    ring
  rw [shell_high A m _ (by omega),deep_weight m _ _ _ (by omega)]
  split <;> simp

end QuadraticTwists.Hilbert.Hecke
