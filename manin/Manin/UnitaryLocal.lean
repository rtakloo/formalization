import Manin.UnitarySmall

/-! A09. The local character at a finite place is continuous. Its kernel
contains a principal unit subgroup even when the character has infinite order. -/

namespace Manin

open NumberField IsDedekindDomain Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

/-- Insert one local unit, with identity at all other places. -/
noncomputable def unitaryLocal (v : HeightOneSpectrum (𝓞 K)) :
    (v.adicCompletion K)ˣ →* NarrowIdele K where
  toFun x := ⟨narrowSingleAdele v x.val, narrowSingleAdele v x.inv,
    narrowSingleAdele_mul v _ _ x.val_inv, narrowSingleAdele_mul v _ _ x.inv_val⟩
  map_one' := by
    apply Units.ext
    apply Prod.ext
    · rfl
    apply FiniteAdeleRing.ext K
    intro w
    change Pi.mulSingle (f := fun u : HeightOneSpectrum (𝓞 K) => u.adicCompletion K) v 1 w = 1
    exact congrFun (Pi.mulSingle_one
      (f := fun u : HeightOneSpectrum (𝓞 K) => u.adicCompletion K) v) w
  map_mul' := by
    intro x y
    apply Units.ext
    apply Prod.ext
    · exact (one_mul _).symm
    apply FiniteAdeleRing.ext K
    intro w
    exact congrFun (Pi.mulSingle_mul
      (f := fun u : HeightOneSpectrum (𝓞 K) => u.adicCompletion K) v x.val y.val) w

theorem unitaryLocal_same (v : HeightOneSpectrum (𝓞 K)) (x : (v.adicCompletion K)ˣ) :
    (unitaryLocal v x).val.2 v = x.val :=
  Pi.mulSingle_eq_same (f := fun u : HeightOneSpectrum (𝓞 K) => u.adicCompletion K) v x.val

theorem unitaryLocal_ne (v : HeightOneSpectrum (𝓞 K)) (x : (v.adicCompletion K)ˣ)
    {w : HeightOneSpectrum (𝓞 K)} (h : w ≠ v) : (unitaryLocal v x).val.2 w = 1 :=
  Pi.mulSingle_eq_of_ne (f := fun u : HeightOneSpectrum (𝓞 K) => u.adicCompletion K) h x.val

private theorem local_tendsto (v : HeightOneSpectrum (𝓞 K)) {ι : Type} {l : Filter ι}
    {x : ι → (v.adicCompletion K)ˣ} (hu : ∀ i, Valued.v (x i).val = 1)
    (ht : Tendsto (fun i => (x i).val) l (𝓝 1)) :
    Tendsto (fun i => unitaryLocal v (x i)) l (𝓝 1) := by
  apply narrow_idele_tendsto (fun _ => rfl)
  · intro i w
    by_cases hw : w = v
    · subst w
      rw [unitaryLocal_same, hu]
    · rw [unitaryLocal_ne v _ hw, map_one]
  · intro w
    by_cases hw : w = v
    · subst w
      simpa only [unitaryLocal_same] using ht
    · simp only [unitaryLocal_ne v _ hw]
      exact tendsto_const_nhds

theorem unitaryLocal_continuous (v : HeightOneSpectrum (𝓞 K)) :
    Continuous (unitaryLocal v) := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one]
  let g : (v.adicCompletion K)ˣ → (v.adicCompletion K)ˣ :=
    fun x => if Valued.v x.val = 1 then x else 1
  have he : ∀ᶠ x : (v.adicCompletion K)ˣ in 𝓝 1, g x = x := by
    have ho : IsOpen {y : v.adicCompletion K | Valued.v y = 1} :=
      Valued.isOpen_sphere _ one_ne_zero
    have ht : Continuous (fun x : (v.adicCompletion K)ˣ => x.val) := Units.continuous_val
    filter_upwards [(ho.preimage ht).mem_nhds (x := 1) (map_one _)] with x hx
    exact if_pos hx
  have hu (x : (v.adicCompletion K)ˣ) : Valued.v (g x).val = 1 := by
    unfold g
    split
    · assumption
    · exact map_one _
  have ht : Tendsto (fun x => (g x).val) (𝓝 1) (𝓝 1) := by
    exact (Units.continuous_val.tendsto (1 : (v.adicCompletion K)ˣ)).congr'
      (he.mono fun x hx => congrArg Units.val hx.symm)
  exact (local_tendsto v hu ht).congr' (he.mono fun x hx => congrArg (unitaryLocal v) hx)

/-- Powers of a principal unit remain at least as close to one. -/
private theorem local_pow_depth (v : HeightOneSpectrum (𝓞 K)) (x : (v.adicCompletion K)ˣ)
    (hx : Valued.v x.val = 1) (k : ℕ) :
    Valued.v ((x ^ k).val - 1) ≤ Valued.v (x.val - 1) := by
  simp only [Units.val_pow_eq_pow_val]
  induction k with
  | zero => rw [pow_zero, sub_self, map_zero]; exact bot_le
  | succ k ih =>
    rw [pow_succ, show x.val ^ k * x.val - 1 =
      (x.val ^ k - 1) * x.val + (x.val - 1) by ring]
    refine (Valued.v.map_add _ _).trans (max_le ?_ le_rfl)
    rw [map_mul, hx, mul_one]
    exact ih

/-- A small neighborhood in the image, combined with stability under powers,
gives an actual congruence subgroup inside the kernel. -/
theorem unitaryLocal_conductor (v : HeightOneSpectrum (𝓞 K))
    {χ : NarrowIdele K →* ℂ} (hc : Continuous χ) (hn : ∀ x, ‖χ x‖ = 1) :
    ∃ n : ℕ, 0 < n ∧ ∀ x : (v.adicCompletion K)ˣ,
      Valued.v (x.val - 1) ≤ Multiplicative.ofAdd (-(n : ℤ)) → χ (unitaryLocal v x) = 1 := by
  by_contra! h
  choose x hx hne using fun n : ℕ => h (n + 1) (Nat.succ_pos n)
  have hu (n : ℕ) : Valued.v (x n).val = 1 := by
    have hlt : Valued.v ((x n).val - 1) < Valued.v (1 : v.adicCompletion K) := by
      refine lt_of_le_of_lt (hx n) ?_
      rw [map_one, ← WithZero.coe_one, WithZero.coe_lt_coe]
      change -((n + 1 : ℕ) : ℤ) < 0
      omega
    exact (Valued.v.map_eq_of_sub_lt hlt).trans (map_one _)
  have hk (n : ℕ) : ∃ k : ℕ, 1 ≤ ‖χ (unitaryLocal v (x n)) ^ k - 1‖ := by
    by_contra! hsmall
    exact hne n (unitary_small_powers (hn _) hsmall)
  choose k hbad using hk
  let y := fun n => x n ^ k n
  have hy (n : ℕ) : Valued.v (y n).val = 1 := by
    rw [show y n = x n ^ k n from rfl, Units.val_pow_eq_pow_val, map_pow, hu, one_pow]
  have ht : Tendsto (fun n => (y n).val) atTop (𝓝 1) := by
    apply narrow_adic_tendsto v
    intro m
    filter_upwards [eventually_ge_atTop m] with n hl
    refine (local_pow_depth v (x n) (hu n) (k n)).trans ((hx n).trans ?_)
    rw [WithZero.coe_le_coe]
    change -((n + 1 : ℕ) : ℤ) ≤ -(m : ℤ)
    omega
  have hl : Tendsto (fun n => χ (unitaryLocal v (y n))) atTop (𝓝 1) := by
    simpa only [map_one, Function.comp_def] using (hc.tendsto 1).comp (local_tendsto v hy ht)
  obtain ⟨n, hclose⟩ := (hl.eventually (Metric.ball_mem_nhds _ zero_lt_one)).exists
  rw [dist_eq_norm, show y n = x n ^ k n from rfl, map_pow, map_pow] at hclose
  exact (not_lt_of_ge (hbad n)) hclose

end Manin
