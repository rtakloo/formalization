import QuadraticTwists.CrossWidth

/-! Restoring the local polynomial factor and the two normalizing masses in (20.4). -/
noncomputable section
namespace QuadraticTwists.Exceptions.PairEuler.MovingPair
open Filter Topology MeasureTheory DirichletCharacter
open scoped ContDiff

def density (a : MovingPair) (q : ℕ) := cQ (q.primeFactors ∪ a.P)
def removed (a : MovingPair) : ℂ := ∏ p ∈ a.P, (1 - a.ψ p/p)

theorem density_ne (a : MovingPair) (q : ℕ) : a.density q ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have h : p.Prime := (Finset.mem_union.mp hp).elim Nat.prime_of_mem_primeFactors (a.primes p)
  have := Ratio.one_sub_ne (p := (p:ℝ)) (by exact_mod_cast h.two_le) (c := 1) (by simp)
  simpa using this

theorem removed_ne (a : MovingPair) : a.removed ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have := Ratio.one_sub_ne (p := (p:ℝ)) (by exact_mod_cast (a.primes p hp).two_le)
    (norm_le_one a.ψ (p : ZMod (a.i*a.j)))
  simpa using this

def mainTerm (a : MovingPair) (U : ℝ) (h : ℝ → ℝ) (mean H D : ℂ) :=
  mean * a.removed * (LFunction a.ψ 1 / (H*D)) *
    (∑' x : ℕ × ℕ, crossCoeff a.P a.ψ x.1 x.2 * (h (Real.log x.1 / U) : ℂ) *
      (h (Real.log x.2 / U) : ℂ))

theorem restore (a : MovingPair) {U : ℝ} (hu : 0 < U) (h : ℝ → ℝ) (mean H D : ℂ) :
    a.mainTerm U h mean H D = mean * a.weighted U h /
      ((H / (a.density a.i * U)) * (D / (a.density a.j * U))) := by
  have he : crossBase a.P a.ψ = a.density a.i * a.density a.j * a.removed⁻¹ := by
    simp only [crossBase, density, removed, Finset.prod_inv_distrib]
  have hu' : (U : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  unfold mainTerm weighted
  rw [he]
  by_cases hh : H = 0
  · simp [hh]
  by_cases hd : D = 0
  · simp [hd]
  have hi := a.density_ne a.i
  have hj := a.density_ne a.j
  have hr := a.removed_ne
  field_simp
  ring

theorem integral_support {h : ℝ → ℝ} (hs : ∀ u, 1 ≤ u → h u = 0) :
    (∫ y in Set.Ioi (0:ℝ), h y) = ∫ y in Set.Ioc (0:ℝ) 1, h y := by
  refine setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi
    (fun _ hy => hy.1) fun y hy => hs y ?_
  exact le_of_not_ge fun h => hy.2 ⟨hy.1,h⟩

/-- Main term after factoring out the local mean. The mass approximations
are separate inputs. No lower bound for the L-value is needed. -/
theorem main_limit (a : ℕ → MovingPair) {C θ : ℝ} (hH : Ratio.Hadamard C)
    (hθ : 0 < θ) {K t : ℕ → ℝ} (hK : Tendsto K atTop atTop)
    (ht : Tendsto t atTop atTop) (htK : ∀ᶠ k in atTop, t k ≤ K k)
    (hg : ∀ᶠ k in atTop, (a k).good θ (K k) (t k))
    {P : Finset ℕ} (hp : ∀ᶠ k in atTop, (a k).P = P)
    {h : ℝ → ℝ} (hd : ContDiff ℝ ∞ h) (hs : HasCompactSupport h)
    (hsup : ∀ u, 1 ≤ u → h u = 0)
    (mean : ℂ) {H D : ℕ → ℂ}
    (hi : Tendsto (fun k => H k / ((a k).density (a k).i * (θ * Real.log (K k) : ℝ))) atTop (𝓝 1))
    (hj : Tendsto (fun k => D k / ((a k).density (a k).j * (θ * Real.log (K k) : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun k => (a k).mainTerm (θ * Real.log (K k)) h mean (H k) (D k)) atTop
      (𝓝 (mean * (((∫ y in Set.Ioc (0:ℝ) 1, h y : ℝ) : ℂ)^2))) := by
  have hn : ∀ᶠ k in atTop, ((a k).size : ℝ) ≤ K k ^ (2:ℝ) := by
    filter_upwards [hg,hp,hK.eventually (eventually_ge_atTop ((∏ p ∈ P, p : ℕ) : ℝ))]
      with k hk he hle
    rw [size,he,Nat.cast_mul,Real.rpow_two,sq]
    exact mul_le_mul hk.2.1 hle (by positivity) ((Nat.cast_nonneg _).trans hle)
  have hl := weighted_polynomial a hH hθ (by norm_num : (0:ℝ) < 2) hK ht htK hg hn hd hs
  have hm := (hl.const_mul mean).div (hi.mul hj) (by simp)
  rw [integral_support hsup,one_mul,div_one] at hm
  apply hm.congr'
  filter_upwards [hK.eventually (eventually_gt_atTop 1)] with k hk
  exact ((a k).restore (mul_pos hθ (Real.log_pos hk)) h mean (H k) (D k)).symm

end QuadraticTwists.Exceptions.PairEuler.MovingPair
