import QuadraticTwists.SquareTrace
import QuadraticTwists.SaddleSum

/-! # Inserting the explicit nonzero frequencies into the dual trace -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Hyperbola
open Finset Real Aggregate Sieve TraceError Transform DoublePoisson Poisson

theorem forward {R : ℝ} (hR : 0 ≤ R) {r u : ℕ}
    (hr : r ∈ indices R) (hu : u ∈ r.divisors) :
    u ∈ indices R ∧ r/u ∈ indices (R/u) := by
  have hp := Nat.pos_of_mem_divisors hu
  have hr' : 0 < r := (mem_Icc.mp hr).1
  have hd := Nat.dvd_of_mem_divisors hu
  have hl := Nat.le_of_dvd hr' hd
  refine ⟨mem_Icc.mpr ⟨hp,hl.trans (mem_Icc.mp hr).2⟩,
    mem_Icc.mpr ⟨Nat.div_pos hl hp,Nat.le_floor ?_⟩⟩
  rw [le_div_iff₀ (by positivity : (0:ℝ) < u),← Nat.cast_mul,Nat.div_mul_cancel hd]
  exact le_index hr hR

theorem backward {R : ℝ} (hR : 0 ≤ R) {u v : ℕ}
    (hu : u ∈ indices R) (hv : v ∈ indices (R/u)) :
    u*v ∈ indices R ∧ u ∈ (u*v).divisors := by
  have hp : 0 < u := (mem_Icc.mp hu).1
  have hv' : 0 < v := (mem_Icc.mp hv).1
  have hh := Nat.mul_pos hp hv'
  refine ⟨mem_Icc.mpr ⟨hh,Nat.le_floor ?_⟩,
    Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,hh.ne'⟩⟩
  have ht := (le_div_iff₀ (pos_index hu)).mp (le_index hv (by positivity))
  simpa only [Nat.cast_mul,mul_comm] using ht

theorem reindex {R : ℝ} (hR : 0 ≤ R) (f : ℕ → ℕ → ℝ) :
    (∑ r ∈ indices R, ∑ u ∈ r.divisors, f u (r/u)) =
      ∑ u ∈ indices R, ∑ v ∈ indices (R/u), f u v := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun a _ => ⟨a.2,a.1/a.2⟩) (fun a _ => ⟨a.1*a.2,a.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    exact mem_sigma.mpr (forward hR (mem_sigma.mp ha).1 (mem_sigma.mp ha).2)
  · intro a ha
    exact mem_sigma.mpr (backward hR (mem_sigma.mp ha).1 (mem_sigma.mp ha).2)
  · rintro ⟨r,u⟩ h
    have hd : u ∣ r := Nat.dvd_of_mem_divisors (mem_sigma.mp h).2
    simp only [Nat.mul_div_cancel' hd]
  · rintro ⟨u,v⟩ h
    have hp : 0 < u := (mem_Icc.mp (mem_sigma.mp h).1).1
    simp only [Nat.mul_div_cancel_left _ hp]
  · intros; rfl

variable (J : Instance)
def phase := (-1:ℂ)^J.F.halfWeight
def raw := waves Dyadic.partition J
def model := SaddleSum.main J J (K J) (individual (datum J)) (individual (datum J))
def entry (f : ℕ → ℕ → ℂ) (u v : ℕ) :=
  SaddleSum.entry u v (J.D.value u) (phase J) (f u v)
def residual (u v : ℕ) := entry J (fun a b => raw J a b - model J a b) u v
def diagonal (r : ℕ) := Diagonal.error J r / √(r:ℝ)
def pairSum (R : ℝ) (β : ℕ → ℝ) (f : ℕ → ℕ → ℝ) :=
  ∑ u ∈ indices R, ∑ v ∈ indices (R/u), β (u*v) * f u v

theorem as_entry (u v : ℕ) :
    (part Dyadic.partition J u v).re / √((u*v:ℕ):ℝ) = entry J (raw J) u v := by
  unfold part entry SaddleSum.entry phase raw
  rw [OffSeries.char_eq J (datum J) (Gauss.nat_value J.D) u,datum,Gauss.nat_value]
  rw [← mul_div_assoc]
  rfl

theorem entry_split (u v : ℕ) :
    entry J (raw J) u v = residual J u v + entry J (model J) u v := by
  unfold residual entry SaddleSum.entry
  simp only [mul_sub,Complex.sub_re,sub_div,sub_add_cancel]


theorem split_index (H : SquareTrace.External) (hk : 6 ≤ K J)
    (hs : sign J.F J.D = 1) {r : ℕ} (hr : 0 < r) :
    squareError J r / √(r:ℝ) =
      diagonal J r + ∑ u ∈ r.divisors, entry J (raw J) u (r/u) := by
  have ht := congrArg Complex.re (exact_split Dyadic.partition J H.poisson H.first H.hecke
    H.bessel hk hs r hr)
  simp only [Transform.oscillation,Complex.add_re,Complex.ofReal_re,Complex.re_sum] at ht
  rw [ht,add_div,Finset.sum_div,add_comm,diagonal]
  refine congrArg (_ + ·) (sum_congr rfl ?_)
  intro u hu
  simpa only [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hu)] using as_entry J u (r/u)

theorem split_dual (H : SquareTrace.External) (hk : 6 ≤ K J) (hs : sign J.F J.D = 1)
    {R : ℝ} (hR : 0 ≤ R) (β : ℕ → ℝ) :
    dual R β (squareError J) =
      test R β (diagonal J) + pairSum R β (residual J) + pairSum R β (entry J (model J)) := by
  have he (r : ℕ) (hr : r ∈ indices R) :
      β r * squareError J r / √(r:ℝ) = β r * diagonal J r +
      ∑ u ∈ r.divisors, β (u*(r/u)) * entry J (raw J) u (r/u) := by
    rw [mul_div_assoc,split_index J H hk hs (mem_Icc.mp hr).1,mul_add,Finset.mul_sum]
    refine congrArg (_ + ·) (sum_congr rfl ?_)
    intro u hu
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hu)]
  rw [dual,sum_congr rfl he,sum_add_distrib,
    reindex hR (fun u v => β (u*v) * entry J (raw J) u v),add_assoc]
  unfold Aggregate.test pairSum
  simp_rw [entry_split,mul_add,Finset.sum_add_distrib]

end QuadraticTwists.Arithmetic.Hyperbola
