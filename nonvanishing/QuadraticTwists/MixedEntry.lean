import QuadraticTwists.MixedSeries

/-! # Prime replacements in the two-variable sum of §12 -/
noncomputable section
namespace QuadraticTwists.MixedSeries
open Finset Real

def entry (p e : ℝ) (m n : Bool) :=
  if m then (if n then ((p-2)*e+1)/(p-1)^2 else (1-e)/(p-1))
  else (if n then (1-e)/(p-1) else 1)

def free (S : Finset ℕ) (i : ℕ) := ∀ p ∈ S, ¬ p ∣ i
instance (S : Finset ℕ) (i : ℕ) : Decidable (free S i) := by unfold free; infer_instance

abbrev Plane := ℝ → ℝ → ℝ

def rect (m ψ : ℕ → ℝ) (S : Finset ℕ) (x y : ℝ) :=
  ∑ i ∈ cut x, ∑ j ∈ cut y, (if free S i then h m i else 0) *
    (if free S j then h m j else 0) *
      summatory (fun c => if free S c then ψ c else 0) (min (x/i) (y/j))

def du (p c : ℝ) (f : Plane) (x y : ℝ) := f x y - c * f (x/p) y
def dv (p c : ℝ) (f : Plane) (x y : ℝ) := f x y - c * f x (y/p)
def dw (p c : ℝ) (f : Plane) (x y : ℝ) := f x y - c * f (x/p) (y/p)

def den (p e : ℝ) (f : Plane) := du p (e/p) (dv p (e/p) f)
def num (p e : ℝ) (f : Plane) := du p (1/p) (dv p (1/p) (dw p (e/p) f))
def patch (p e : ℝ) (f : Plane) (x y : ℝ) :=
  f x y + (1-e)/(p-1)*(f (x/p) y + f x (y/p)) + ((p-2)*e+1)/(p-1)^2*f (x/p) (y/p)
def scale (p e : ℝ) := (1-1/p)^2/(1-e/p)

def Controlled (X A : ℝ) (f : Plane) : Prop :=
  ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → |f (X/a) (X/b)| ≤ A*(1+log a+log b)

end QuadraticTwists.MixedSeries
