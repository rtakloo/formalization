import HilbertAdjointFiniteOrder

/-! Manuscript v1.tex §29, lines 6884–6886 and 6935–6939, "the
degree-three functional equation on `Re s = -1`". The completed function
`N^(s/2) γ(s) L(s)`, `γ(s) = ∏_v Γ_ℝ(s+1) Γ_ℂ(s+k_v-1)`, satisfies its
functional equation as an identity of meromorphic functions; on the line
`Re s = -1` the factor `γ` has its only pole at `s = -1`. This module
takes the completed identity at the points of the line other than `-1`,
where `γ(s)` is finite and nonzero, deduces the quotient form used by
HilbertAdjointConvexityArch there, and proves the trivial zero
`L(-1) = 0` by continuity from the sharp bound
`|γ_v(1-s)/γ_v(s)|^2 ≤ |t| (2+|t|)^2 (k_v+|t|)^6`. Hence the quotient
form holds on the whole line, and the growth clause of
HilbertAdjointDensityRow follows from the completed functional
equation. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter Topology Finset Asymptotics Complex
open scoped Classical ComplexConjugate
variable {F : Type} [Field F] [NumberField F]

theorem gammaR_left_edge_sq (t : ℝ) (ht : t ≠ 0) :
    ‖Complex.Gammaℝ (3 - t*I)‖^2 ≤ |t| * (2 + |t|)^2 * ‖Complex.Gammaℝ (t*I)‖^2 := by
  have r1 : (-(3 - (t:ℂ)*I)/2).re = -(3/2:ℝ) := by
    rw [show -(3 - (t:ℂ)*I)/2 = ((-(3/2):ℝ):ℂ) + ((t/2:ℝ):ℂ)*I by push_cast; ring]
    simp
  have r2 : (-((t:ℂ)*I)/2).re = (0:ℝ) := by
    rw [show -((t:ℂ)*I)/2 = ((-t/2:ℝ):ℂ)*I by push_cast; ring]
    simp
  have a1 : ((3:ℂ) - t*I)/2 = (1/2 + ((-t/2 : ℝ):ℂ)*I) + 1 := by push_cast; ring
  have a2 : ((t:ℂ)*I)/2 = conj (((-t/2 : ℝ):ℂ)*I) := by
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
    push_cast; ring
  have ne : (1/2 + ((-t/2 : ℝ):ℂ)*I : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
  rw [Complex.Gammaℝ_def,Complex.Gammaℝ_def,norm_mul,norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    r1,r2,Real.rpow_zero,one_mul,a1,a2,Complex.Gamma_conj,Complex.norm_conj,
    Complex.Gamma_add_one _ ne,norm_mul]
  have hu : -t/2 ≠ 0 := by
    intro h
    exact ht (by linarith)
  have g := gamma_half_le (-t/2) hu
  have au : |-t/2| = |t|/2 := by rw [neg_div,abs_neg,abs_div]; norm_num
  rw [au] at g
  have p0 : 0 ≤ Real.pi^(-(3/2:ℝ)) := Real.rpow_nonneg Real.pi_pos.le _
  have p1 : Real.pi^(-(3/2:ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by norm_num)
  have t0 : 0 ≤ |t| := abs_nonneg t
  have n1 : ‖(1/2 + ((-t/2 : ℝ):ℂ)*I : ℂ)‖ ≤ 1/2 + |t|/2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs,au]
    norm_num
  have G0 : 0 ≤ ‖Complex.Gamma (((-t/2 : ℝ):ℂ)*I)‖^2 := by positivity
  have c : (1/2 + |t|/2)^2 * (|t|/2) ≤ |t| * (2 + |t|)^2 := by
    have : 0 ≤ |t| * ((2 + |t|)^2 - (1 + |t|)^2/8) := mul_nonneg t0 (by nlinarith)
    nlinarith
  calc (Real.pi^(-(3/2:ℝ)) * (‖(1/2 + ((-t/2 : ℝ):ℂ)*I : ℂ)‖ *
        ‖Complex.Gamma (1/2 + ((-t/2 : ℝ):ℂ)*I)‖))^2
      = (Real.pi^(-(3/2:ℝ)))^2 * (‖(1/2 + ((-t/2 : ℝ):ℂ)*I : ℂ)‖^2 *
        ‖Complex.Gamma (1/2 + ((-t/2 : ℝ):ℂ)*I)‖^2) := by ring
    _ ≤ 1 * ((1/2 + |t|/2)^2 * (|t|/2 * ‖Complex.Gamma (((-t/2 : ℝ):ℂ)*I)‖^2)) :=
        mul_le_mul (pow_le_one₀ p0 p1)
          (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) n1 2) g (by positivity) (by positivity))
          (by positivity) zero_le_one
    _ = ((1/2 + |t|/2)^2 * (|t|/2)) * ‖Complex.Gamma (((-t/2 : ℝ):ℂ)*I)‖^2 := by ring
    _ ≤ |t| * (2 + |t|)^2 * ‖Complex.Gamma (((-t/2 : ℝ):ℂ)*I)‖^2 :=
        mul_le_mul_of_nonneg_right c G0

theorem adjoint_gamma_quotient_sq (k : ℕ) (hk : 3 ≤ k) (t : ℝ) :
    ‖adjointGammaQuotient k (-1 + t*I)‖^2 ≤ |t| * ((2 + |t|)^2 * ((k:ℝ) + |t|)^6) := by
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  unfold adjointGammaQuotient
  rw [show (2:ℂ) - (-1 + t*I) = 3 - t*I by ring,
    show (k:ℂ) - (-1 + t*I) = (((k:ℝ) - 2 : ℝ):ℂ) + 3 - t*I by push_cast; ring,
    show (-1 + (t:ℂ)*I) + 1 = t*I by ring,
    show (-1 + (t:ℂ)*I) + k - 1 = (((k:ℝ) - 2 : ℝ):ℂ) + t*I by push_cast; ring]
  by_cases ht : t = 0
  · have z : Complex.Gammaℝ ((t:ℂ)*I) = 0 := by
      rw [ht,Complex.ofReal_zero,zero_mul,Complex.Gammaℝ_def]
      simp [Complex.Gamma_zero]
    rw [z,zero_mul,div_zero,norm_zero,zero_pow two_ne_zero]
    positivity
  have R := gammaR_left_edge_sq t ht
  have C := gammaC_left_edge ((k:ℝ) - 2) t (by linarith)
  rw [show (k:ℝ) - 2 + 2 = k by ring] at C
  have C2 := pow_le_pow_left₀ (norm_nonneg _) C 2
  have t0 : 0 ≤ |t| := abs_nonneg t
  rw [norm_div,norm_mul,norm_mul,div_pow]
  refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
  calc (‖Complex.Gammaℝ (3 - t*I)‖ * ‖Complex.Gammaℂ ((((k:ℝ) - 2 : ℝ):ℂ) + 3 - t*I)‖)^2
      = ‖Complex.Gammaℝ (3 - t*I)‖^2 *
        ‖Complex.Gammaℂ ((((k:ℝ) - 2 : ℝ):ℂ) + 3 - t*I)‖^2 := by ring
    _ ≤ (|t| * (2 + |t|)^2 * ‖Complex.Gammaℝ (t*I)‖^2) *
        (((k:ℝ) + |t|)^3 * ‖Complex.Gammaℂ ((((k:ℝ) - 2 : ℝ):ℂ) + t*I)‖)^2 :=
        mul_le_mul R C2 (by positivity) (by positivity)
    _ = _ := by ring

/-- The archimedean factor `γ(s) = ∏_v Γ_ℝ(s+1) Γ_ℂ(s+k_v-1)` of the adjoint lift. -/
def adjointGammaFactor {V : Type} [Fintype V] (k : V → ℕ) (s : ℂ) : ℂ :=
  ∏ v, (Complex.Gammaℝ (s + 1) * Complex.Gammaℂ (s + k v - 1))

theorem adjoint_gamma_factor_quotient {V : Type} [Fintype V] (k : V → ℕ) (s : ℂ) :
    ∏ v, adjointGammaQuotient (k v) s = adjointGammaFactor k (1-s) / adjointGammaFactor k s := by
  unfold adjointGammaFactor
  rw [← Finset.prod_div_distrib]
  refine prod_congr rfl fun v _ => ?_
  unfold adjointGammaQuotient
  rw [show (1 - s + 1 : ℂ) = 2 - s by ring,show (1 - s + (k v:ℂ) - 1) = k v - s by ring]

theorem adjoint_gamma_factor_ne_zero {V : Type} [Fintype V] (k : V → ℕ) (hk : ∀ v, 3 ≤ k v)
    (s : ℂ) (hs : s.re = -1) (hne : s ≠ -1) : adjointGammaFactor k s ≠ 0 := by
  unfold adjointGammaFactor
  refine prod_ne_zero_iff.mpr fun v _ => mul_ne_zero ?_ ?_
  · intro h
    obtain ⟨n,hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h
    have him := congrArg Complex.im hn
    simp at him
    exact hne (Complex.ext (by simp [hs]) (by simp [him]))
  · have re : 0 < (s + (k v:ℂ) - 1).re := by
      have h3 : (3:ℝ) ≤ k v := by exact_mod_cast hk v
      simp only [Complex.sub_re,Complex.add_re,Complex.natCast_re,Complex.one_re,hs]
      linarith
    have tp : (2 * (Real.pi:ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
    rw [Complex.Gammaℂ_def]
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Complex.Gamma_ne_zero_of_re_pos re)
    rw [Complex.cpow_def_of_ne_zero tp]
    exact Complex.exp_ne_zero _

theorem adjoint_fe_quotient {V : Type} [Fintype V] (k : V → ℕ) (hk : ∀ v, 3 ≤ k v)
    (f : ℂ → ℂ) (ε : ℂ) (N : ℝ) (hN : 0 < N) (s : ℂ) (hs : s.re = -1) (hne : s ≠ -1)
    (fe : (N:ℂ)^(s/2) * adjointGammaFactor k s * f s =
      ε * ((N:ℂ)^((1-s)/2) * adjointGammaFactor k (1-s) * f (1-s))) :
    f s = ε * (N:ℂ)^(1/2 - s) * (∏ v, adjointGammaQuotient (k v) s) * f (1-s) := by
  rw [adjoint_gamma_factor_quotient]
  have hg := adjoint_gamma_factor_ne_zero k hk s hs hne
  have hN' : (N:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
  have hp : (N:ℂ)^(s/2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hN']
    exact Complex.exp_ne_zero _
  have split : (N:ℂ)^((1-s)/2) = (N:ℂ)^(1/2 - s) * (N:ℂ)^(s/2) := by
    rw [← Complex.cpow_add _ _ hN']
    congr 1
    ring
  apply mul_left_cancel₀ (mul_ne_zero hp hg)
  rw [fe,split]
  field_simp
  ring

theorem adjoint_trivial_zero {V : Type} [Fintype V] [Nonempty V] (k : V → ℕ)
    (hk : ∀ v, 3 ≤ k v) (f : ℂ → ℂ) (hf : Continuous f) (ε : ℂ) (hε : ‖ε‖ = 1)
    (N : ℝ) (hN : 0 < N) (A : ℝ) (right : ∀ z : ℂ, z.re = 2 → ‖f z‖ ≤ A)
    (fe : ∀ s : ℂ, s.re = -1 → s ≠ -1 → (N:ℂ)^(s/2) * adjointGammaFactor k s * f s =
      ε * ((N:ℂ)^((1-s)/2) * adjointGammaFactor k (1-s) * f (1-s))) :
    f (-1) = 0 := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (right 2 (by simp))
  have bound : ∀ t : ℝ, t ≠ 0 → ‖f (-1 + (t:ℂ)*I)‖^2 ≤ (N^(3/2:ℝ) * A)^2 *
      ∏ v, (|t| * ((2 + |t|)^2 * ((k v:ℝ) + |t|)^6)) := by
    intro t ht
    have hs : (-1 + (t:ℂ)*I).re = -1 := by simp
    have hne : (-1 + (t:ℂ)*I) ≠ -1 := fun e => by
      have := congrArg Complex.im e
      simp at this
      exact ht this
    have r : (1/2 - (-1 + (t:ℂ)*I)).re = (3/2:ℝ) := by
      rw [show (1/2 - (-1 + (t:ℂ)*I)) = ((3/2:ℝ):ℂ) + ((-t:ℝ):ℂ)*I by push_cast; ring]
      simp
    have r2 : (1 - (-1 + (t:ℂ)*I)).re = 2 := by simp; norm_num
    rw [adjoint_fe_quotient k hk f ε N hN _ hs hne (fe _ hs hne),norm_mul,norm_mul,norm_mul,
      hε,one_mul,Complex.norm_cpow_eq_rpow_re_of_pos hN,r,norm_prod]
    have P2 : (∏ v, ‖adjointGammaQuotient (k v) (-1 + (t:ℂ)*I)‖)^2 ≤
        ∏ v, (|t| * ((2 + |t|)^2 * ((k v:ℝ) + |t|)^6)) := by
      rw [← Finset.prod_pow]
      exact prod_le_prod (fun _ _ => by positivity)
        (fun v _ => adjoint_gamma_quotient_sq (k v) (hk v) t)
    have n0 : 0 ≤ N^(3/2:ℝ) := Real.rpow_nonneg hN.le _
    have F2 : (N^(3/2:ℝ) * ‖f (1 - (-1 + (t:ℂ)*I))‖)^2 ≤ (N^(3/2:ℝ) * A)^2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (right _ r2) n0) 2
    calc (N^(3/2:ℝ) * (∏ v, ‖adjointGammaQuotient (k v) (-1 + (t:ℂ)*I)‖) *
          ‖f (1 - (-1 + (t:ℂ)*I))‖)^2
        = (N^(3/2:ℝ) * ‖f (1 - (-1 + (t:ℂ)*I))‖)^2 *
          (∏ v, ‖adjointGammaQuotient (k v) (-1 + (t:ℂ)*I)‖)^2 := by ring
      _ ≤ (N^(3/2:ℝ) * A)^2 * ∏ v, (|t| * ((2 + |t|)^2 * ((k v:ℝ) + |t|)^6)) :=
          mul_le_mul F2 P2 (sq_nonneg _) (sq_nonneg _)
  have hF : Continuous fun t : ℝ => ‖f (-1 + (t:ℂ)*I)‖^2 :=
    (hf.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).norm.pow 2
  have hh : Continuous fun t : ℝ => (N^(3/2:ℝ) * A)^2 *
      ∏ v, (|t| * ((2 + |t|)^2 * ((k v:ℝ) + |t|)^6)) :=
    continuous_const.mul (continuous_finset_prod _ fun v _ =>
      _root_.continuous_abs.mul (((continuous_const.add _root_.continuous_abs).pow 2).mul
        ((continuous_const.add _root_.continuous_abs).pow 6)))
  have key := le_of_tendsto_of_tendsto (b := 𝓝[≠] (0:ℝ))
    (hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun t ht => bound t ht)
  have h0 : (N^(3/2:ℝ) * A)^2 *
      ∏ v : V, (|(0:ℝ)| * ((2 + |(0:ℝ)|)^2 * ((k v:ℝ) + |(0:ℝ)|)^6)) = 0 := by
    rw [Finset.prod_eq_zero (Finset.mem_univ (Classical.arbitrary V)) (by simp),mul_zero]
  have e : (-1 + ((0:ℝ):ℂ)*I) = -1 := by simp
  rw [h0,e] at key
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (le_antisymm key (by positivity)))

theorem adjoint_full_growth_completed {V : Type} [Fintype V] [Nonempty V]
    (E : Finset (FinitePlace F))
    (a : FinitePlace F → ℂˣ) (ha : ∀ w ∉ E, ‖(a w:ℂ)‖ = 1)
    (β : FinitePlace F × Fin 3 → ℂ) (hb : ∀ j, j.1 ∈ E → ‖β j‖ ≤ 1)
    (k : V → ℕ) (hk : ∀ v, 3 ≤ k v) (full : ℂ → ℂ) (hf : Differentiable ℂ full)
    (ε : ℂ) (hε : ‖ε‖ = 1) (N K : ℝ) (weight : ∏ v, (k v:ℝ) = K)
    (hN : 1 ≤ N) (hK : 3 ≤ K) (cap : N ≤ K)
    (large : Real.exp (adjointLogCap E 2) * (4/3:ℝ)^(E.card*3) *
      6^(5 * Fintype.card V) ≤ K)
    (fe : ∀ s : ℂ, s.re = -1 → s ≠ -1 →
      (N:ℂ)^(s/2) * adjointGammaFactor k s * full s =
        ε * ((N:ℂ)^((1-s)/2) * adjointGammaFactor k (1-s) * full (1-s)))
    (euler : ∀ z : ℂ, 1 < z.re → HasProd (fun w : {w : FinitePlace F // w ∉ E} =>
      adjointEulerFactor w.val (a w.val) z) (full z * adjointDeletion E β z))
    (C c : ℝ) (hc : 0 ≤ c)
    (order : ∀ z : ℂ, -1 < z.re → z.re < 2 → ‖full z‖ ≤ C * Real.exp (c * ‖z‖^2)) :
    ∀ z : ℂ, 7/8 ≤ z.re → z.re ≤ 2 → |z.im| ≤ 2 * Real.log K^2 →
      ‖full z‖ ≤ K^((2*(5 * Fintype.card V)+7:ℕ):ℝ) := by
  have hN0 : 0 < N := by linarith
  have right : ∀ w : ℂ, w.re = 2 →
      ‖full w‖ ≤ Real.exp (adjointLogCap E 2) * (4/3:ℝ)^(E.card*3) :=
    fun w hw => adjoint_full_right_edge E a ha β hb full w hw
      (euler w (by rw [hw]; norm_num))
  refine adjoint_full_growth_order E a ha β hb k hk full hf ε hε N K weight hN hK cap large
    (fun s hs => ?_) euler C c hc order
  by_cases h : s = -1
  · have z0 := adjoint_trivial_zero k hk full hf.continuous ε hε N hN0 _ right fe
    have q0 : adjointGammaQuotient (k (Classical.arbitrary V)) (-1) = 0 := by
      have b := adjoint_gamma_quotient_sq (k (Classical.arbitrary V))
        (hk (Classical.arbitrary V)) 0
      rw [show (-1 + ((0:ℝ):ℂ)*I) = -1 by simp,abs_zero,zero_mul] at b
      exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (le_antisymm b (by positivity)))
    rw [h,z0,Finset.prod_eq_zero (Finset.mem_univ (Classical.arbitrary V)) q0,mul_zero,zero_mul]
  · exact adjoint_fe_quotient k hk full ε N hN0 s hs h (fe s hs h)

end QuadraticTwists.Hilbert.Hecke
