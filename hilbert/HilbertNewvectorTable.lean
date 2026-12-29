import HilbertTestInvariance

/-! §23. Schmidt, Some remarks on local newforms for GL(2), §2.4.
The values at all integral valuations (including the zero extension
to negative indices) are the relative input. We invert the recurrence
to express the unit-shell vector and transport it to the Hilbert space.
No point evaluation on arbitrary Hilbert vectors is required. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke

/-- b is the first recurrence coefficient at conductor zero and
δ/q at conductor one. The second coefficient is q⁻¹ only at c=0. -/
structure NewvectorTable (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (h : X) (c : ℕ) where
  S : Type
  [sg : AddCommGroup S]
  [sm : Module ℂ S]
  embed : S →ₗ[ℂ] X
  embedding : Function.Injective embed
  ι : Type
  [u : Nonempty ι]
  kir : S →ₗ[ℂ] (ℤ → ι → ℂ)
  inj : Function.Injective kir
  v : S
  hv : embed v = h
  shell : ∀ n i, kir v n i = if n = 0 then 1 else 0
  W : ℕ → S
  a : ℤ → ℂ
  values : ∀ j n i, kir (W j) n i = a (n-j)
  neg : ∀ n < 0, a n = 0
  zero : a 0 = 1
  b : ℂ
  q : ℝ
  unram : c = 0 → ∀ n > 0, a n = b * a (n-1) - (q:ℂ)⁻¹ * a (n-2)
  special : c = 1 → ∀ n > 0, a n = b * a (n-1)
  deep : 2 ≤ c → ∀ n > 0, a n = 0

attribute [instance] NewvectorTable.sg NewvectorTable.sm NewvectorTable.u
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {h : X} {c : ℕ} (T : NewvectorTable X h c)

def oldVector (j : ℕ) : X := T.embed (T.W j)

def oldFirst : ℂ := if c ≤ 1 then T.b else 0

def oldSecond : ℂ := if c = 0 then (T.q:ℂ)⁻¹ else 0

theorem old_recurrence (n : ℤ) :
    T.a n - oldFirst T * T.a (n-1) + oldSecond T * T.a (n-2) =
      if n = 0 then 1 else 0 := by
  rcases lt_trichotomy n 0 with hn|hn|hn
  · rw [T.neg n hn,T.neg (n-1) (by omega),T.neg (n-2) (by omega),if_neg hn.ne]
    ring
  · subst n
    rw [T.zero,T.neg (0-1) (by decide),T.neg (0-2) (by decide),if_pos rfl]
    ring
  rw [if_neg hn.ne',oldFirst,oldSecond]
  by_cases h0 : c = 0
  · rw [if_pos h0,if_pos (by omega : c ≤ 1),T.unram h0 n hn]
    ring
  rw [if_neg h0]
  by_cases h1 : c = 1
  · rw [if_pos (by omega : c ≤ 1),T.special h1 n hn]
    ring
  rw [if_neg (by omega : ¬ c ≤ 1),T.deep (by omega) n hn]
  ring

theorem shell_expansion :
    h = oldVector T 0 - oldFirst T • oldVector T 1 + oldSecond T • oldVector T 2 := by
  have e : T.v = T.W 0 - oldFirst T • T.W 1 + oldSecond T • T.W 2 := by
    apply T.inj
    funext n i
    simp only [map_add,map_sub,map_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
      T.values,T.shell,smul_eq_mul,Nat.cast_zero,sub_zero,Nat.cast_one,Nat.cast_ofNat]
    exact (old_recurrence T n).symm
  exact T.hv.symm.trans (by rw [e,map_add,map_sub,map_smul,map_smul]; rfl)

theorem shell_fixed (U : X →ₗ[ℂ] X) (r : ℕ) (hr : 2 ≤ r) (hc : c ≤ r)
    (fix : ∀ j, c+j ≤ r → U (oldVector T j) = oldVector T j) : U h = h := by
  rw [shell_expansion T,map_add,map_sub,map_smul,map_smul,fix 0 (by omega)]
  unfold oldFirst oldSecond
  by_cases h0 : c = 0
  · rw [fix 1 (by omega),fix 2 (by omega)]
  rw [if_neg h0]
  by_cases h1 : c ≤ 1
  · rw [fix 1 (by omega)]
    simp
  simp [h1]

end QuadraticTwists.Hilbert.Hecke
