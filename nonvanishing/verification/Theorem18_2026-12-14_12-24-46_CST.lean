import QuadraticTwists.Theorem18
open QuadraticTwists.Arithmetic QuadraticTwists.Arithmetic.Joint.LogTilt
#print GaussianBounds
#print fraction
#print pad
#print QuadraticTwists.Arithmetic.Joint.LogTilt.residual
#check @localized_moments
#check @interval_laws
#check @theorem_18_1
#print axioms localized_moments
#print axioms theorem_18_1

example (J : ℕ → Instance) (I : Set ℝ) (k : ℕ) (t : Fin (J k).F.d)
    (hz : (J k).X.central t = 0) : t ∉ logWindow J I k := by
  classical
  simp [logWindow,hz]

example (J : ℕ → Instance) (l u : ℝ) (k : ℕ) (t : Fin (J k).F.d)
    (he : centralLog (J k) t = l ∨ centralLog (J k) t = u) :
    t ∉ logWindow J (Set.Ioo l u) k := by
  intro h
  simp only [logWindow,Finset.mem_filter,Set.mem_Ioo] at h
  have hv := h.2.2
  exact he.elim (fun h => hv.1.ne h.symm) (fun h => hv.2.ne h)

example (J : ℕ → Instance) (P : Finset ℕ) (δ a : ℝ) (k : ℕ) (i : Fin (J k).F.d) :
    (Sieve.box (J k) P a).value i ^ 2 ≤ padded J P δ a k i :=
  le_add_of_nonneg_right (le_max_right _ _)

example : fraction 0 = 1/4 := by norm_num [fraction]
