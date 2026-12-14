import QuadraticTwists.AllIntervals
open QuadraticTwists.Gaussian QuadraticTwists.Arithmetic.Joint.Intervals
open Set
#print MethodOfMoments
#print normalMass
#print window
#print IntervalLimit
#print AllIntervals
#print LawLimit
#print SixLimits
#print density
#print localMass
#print value
#check @lemma_16_1
#print axioms normal_truncate
#print axioms OpenLaw.positive
#print axioms OpenLaw.signed
#print axioms lemma_16_1

variable {n : ℕ → ℕ} {x y f : Vector n} {m : ℝ}

example (h : LawLimit x y f m) (a b : ℝ) :
    IntervalLimit x y f m (Iic a) (Ioi b) :=
  h.intervals _ _ ordConnected_Iic ordConnected_Ioi

example (h : LawLimit x y f m) (a b c : ℝ) :
    IntervalLimit x y f m (Icc a a) (Ioc b c) :=
  h.intervals _ _ ordConnected_Icc ordConnected_Ioc

example (h : LawLimit x y f m) (a b : ℝ) :
    IntervalLimit x y f m (Ico a b) Set.univ :=
  h.intervals _ _ ordConnected_Ico ordConnected_univ

example (h : LawLimit x y f m) (a : ℝ) :
    IntervalLimit x y f m ∅ (Ici a) :=
  h.intervals _ _ ordConnected_empty ordConnected_Ici
