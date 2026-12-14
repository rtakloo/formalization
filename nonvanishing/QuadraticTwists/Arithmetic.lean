import QuadraticTwists.Pair
import Mathlib.NumberTheory.ModularForms.LevelOne
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # A conditional theorem for actual cusp forms

The input is a full normalized Hecke basis, two primitive quadratic
characters and their continued twists. The continuations must agree with
convergent Dirichlet series in a right half-plane. We avoid evaluating a
possibly divergent series at the center.

Construction of the analytic continuations and the estimates in PairData
remains open in this project. They are explicit hypotheses.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic
open Filter Finset Topology CongruenceSubgroup

abbrev Space (ℓ : ℕ) := CuspForm Γ(1) (2 * (ℓ : ℤ))

/-- Classical q-expansion coefficients. -/
def coeff {ℓ : ℕ} (f : Space ℓ) (n : ℕ) : ℂ :=
  (ModularFormClass.qExpansion 1 f).coeff ℂ n

/-- Eigenvector equation expressed on Fourier coefficients for each T_p. -/
def Normalized {ℓ : ℕ} (f : Space ℓ) : Prop :=
  coeff f 1 = 1 ∧ ∀ p : ℕ, Nat.Prime p → ∀ m : ℕ, 0 < m →
    coeff f (p*m) + (if p ∣ m then (p : ℂ)^(2*ℓ-1) * coeff f (m/p) else 0)
      = coeff f p * coeff f m

structure Population where
  halfWeight : ℕ
  weight_pos : 0 < halfWeight
  d : ℕ
  positive : 0 < d
  forms : Basis (Fin d) ℂ (Space halfWeight)
  normalized : ∀ i, Normalized (forms i)

/-- Order dividing two includes the trivial character of conductor one. -/
structure Twist where
  q : ℕ
  positive : 0 < q
  χ : DirichletCharacter ℂ q
  primitive : DirichletCharacter.IsPrimitive χ
  quadratic : χ ^ 2 = 1

def Twist.value (D : Twist) (n : ℕ) := D.χ (n : ZMod D.q)
def sign (F : Population) (D : Twist) : ℂ :=
  (-1 : ℂ) ^ F.halfWeight * D.χ (-1)

def coefficients (F : Population) (D : Twist) (i : Fin F.d) (m : ℕ) :=
  D.value m * coeff (F.forms i) m

structure Continued (F : Population) (D : Twist) where
  L : Fin F.d → ℂ → ℂ
  entire : ∀ i, AnalyticOnNhd ℂ (L i) Set.univ
  series : ∀ i (s : ℂ), (F.halfWeight : ℝ) + 1 < s.re →
    LSeriesHasSum (coefficients F D i) s (L i s)

namespace Continued
variable {F : Population} {D : Twist}

def central (X : Continued F D) (i : Fin F.d) := X.L i F.halfWeight

/-- The continuation data do not permit an arbitrary choice of central value. -/
theorem unique (X Y : Continued F D) (i : Fin F.d) : X.L i = Y.L i := by
  apply (X.entire i).eq_of_eventuallyEq (Y.entire i) (z₀ := (F.halfWeight : ℂ) + 2)
  have h : (F.halfWeight : ℝ) + 1 < ((F.halfWeight : ℂ) + 2).re := by simp
  filter_upwards [Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds h)] with s hs
  exact (X.series i s hs).LSeries_eq.symm.trans (Y.series i s hs).LSeries_eq

/-- Evaluate the centrally normalized functional equation at zero. -/
theorem forced_zero (X : Continued F D) (hs : sign F D = -1)
    (fe : ∀ i, X.central i = sign F D * X.central i) (i : Fin F.d) :
    X.central i = 0 := by
  have h := fe i
  rw [hs, neg_one_mul] at h
  have hh : (2:ℂ) * X.central i = 0 := by
    rw [two_mul, ← sub_neg_eq_add, ← h, sub_self]
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

end Continued

structure Pair where
  F : Population
  D₁ : Twist
  D₂ : Twist
  distinct : D₁.value ≠ D₂.value
  admissible₁ : sign F D₁ = 1
  admissible₂ : sign F D₂ = 1
  X : Continued F D₁
  Y : Continued F D₂


namespace Pair

def simultaneous (P : Pair) : Finset (Fin P.F.d) :=
  univ.filter fun i => P.X.central i * P.Y.central i ≠ 0

/-- The two mollifiers include their scalar normalizations. -/
def row (P : Pair) (μ : Law P.F.d) (M N T : Fin P.F.d → ℝ) : Row where
  n := P.F.d
  law := μ
  v i := (P.X.central i).re * M i
  w i := (P.Y.central i).re * N i
  t := T

abbrev Weights (P : ℕ → Pair) := ∀ k, Law (P k).F.d
abbrev Stat (P : ℕ → Pair) := ∀ k, Fin (P k).F.d → ℝ

def HasMoments (P : ℕ → Pair) (μ : Weights P) : Prop :=
  ∃ M N T : Stat P, PairData (fun k => (P k).row (μ k) (M k) (N k) (T k))

/-- Conditional weighted joint nonvanishing. The same argument works
for any sequence for which these moment limits hold. -/
theorem weighted {P : ℕ → Pair} {μ : Weights P} (h : HasMoments P μ) :
    1 / 10^16 ≤ liminf (fun k => (μ k).mass (P k).simultaneous) atTop := by
  obtain ⟨M,N,T,H⟩ := h
  apply H.joint_nonzero (fun k => (P k).X.central) (fun k => (P k).Y.central)
  · intro k i hi
    change ((P k).X.central i).re * M k i = 0
    rw [hi,Complex.zero_re,zero_mul]
  · intro k i hi
    change ((P k).Y.central i).re * N k i = 0
    rw [hi,Complex.zero_re,zero_mul]


/-- Pass to ordinary counting via finite test laws as in §11.
The transfer hypothesis concerns all events, uniformly. -/
theorem ordinary {P : ℕ → Pair} {μ : ℕ → Weights P} {e : ℕ → ℝ}
    (hm : ∀ j, HasMoments P (μ j)) (he : Tendsto e atTop (𝓝 0))
    (transfer : ∀ j, ∀ᶠ k in atTop, ∀ s : Finset (Fin (P k).F.d),
      (μ j k).mass s ≤ (s.card : ℝ) / (P k).F.d + e j) :
    1 / 10^16 ≤ liminf (fun k => ((P k).simultaneous.card : ℝ) / (P k).F.d) atTop := by
  let u := fun k => ((P k).simultaneous.card : ℝ) / (P k).F.d
  have upper (k : ℕ) : u k ≤ 1 := by
    have h : (P k).simultaneous.card ≤ (P k).F.d := by
      simpa using (card_le_univ (P k).simultaneous)
    have hd : (0 : ℝ) < (P k).F.d := by exact_mod_cast (P k).F.positive
    exact (div_le_one hd).mpr (by exact_mod_cast h)
  have lower (k : ℕ) : 0 ≤ u k := by unfold u; positivity
  change 1 / 10^16 ≤ liminf u atTop
  apply (le_liminf_iff (isBoundedUnder_of_eventually_le
    (Eventually.of_forall upper)).isCoboundedUnder_ge
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall lower))).mpr
  intro p hp
  obtain ⟨j,hj⟩ := (he.eventually_lt_const (show 0 < 1/10^16 - p by linarith)).exists
  have h' : ∀ᶠ k in atTop, p + e j < (μ j k).mass (P k).simultaneous :=
    (le_liminf_iff (isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun k => (μ j k).mass_le_one (P k).simultaneous)).isCoboundedUnder_ge
      (isBoundedUnder_of_eventually_ge
        (Eventually.of_forall fun k => (μ j k).mass_nonneg (P k).simultaneous))).mp
      (weighted (hm j)) _ (by linarith)
  filter_upwards [h', transfer j] with k hk htransfer
  exact lt_of_add_lt_add_right (hk.trans_le (htransfer (P k).simultaneous))

end Pair
end QuadraticTwists.Arithmetic
