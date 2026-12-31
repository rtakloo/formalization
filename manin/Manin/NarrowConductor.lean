import Manin.NarrowInfinity
import Manin.NarrowConvergence
import Mathlib.Algebra.Polynomial.Roots

/-! A finite-order continuous character unramified outside the support
of q kills the full ray neighborhood for a sufficiently large power of q. -/

namespace Manin

open NumberField IsDedekindDomain Filter Topology
open scoped nonZeroDivisors Classical

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}

/-- Trivial on single-place units outside the exceptional set. -/
def NarrowUnramified (q : (Ideal (𝓞 K))⁰) (χ : NarrowIdele K →* ℂ) : Prop :=
  ∀ v : (HeightOneSpectrum (𝓞 K)), ¬ v.asIdeal ∣ q.val → ∀ x : NarrowIdele K, x.val.1 = 1 →
    Valued.v (x.val.2 v) = 1 → (∀ w : (HeightOneSpectrum (𝓞 K)), w ≠ v → x.val.2 w = 1) → χ x = 1

private noncomputable def finitePart (x : NarrowIdele K) : NarrowIdele K where
  val := (1, x.val.2)
  inv := (1, x.inv.2)
  val_inv := Prod.ext (one_mul _) (by have h := congrArg Prod.snd x.val_inv; exact h)
  inv_val := Prod.ext (one_mul _) (by have h := congrArg Prod.snd x.inv_val; exact h)

private theorem trim_units (χ : NarrowIdele K →* ℂ) (hu : NarrowUnramified q χ)
    (x : NarrowIdele K) (hx : ∀ v : (HeightOneSpectrum (𝓞 K)), Valued.v (x.val.2 v) = 1)
    (T : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ y : NarrowIdele K, y.val.1 = 1 ∧ χ y = χ (finitePart x) ∧
      ∀ v : (HeightOneSpectrum (𝓞 K)), y.val.2 v = if v ∈ T ∧ ¬ v.asIdeal ∣ q.val then 1 else x.val.2 v := by
  induction T using Finset.induction_on with
  | empty => exact ⟨finitePart x, rfl, rfl, fun v => by simp [finitePart]⟩
  | @insert v T hv ih =>
    obtain ⟨y, hy, he, hc⟩ := ih
    by_cases hd : v.asIdeal ∣ q.val
    · refine ⟨y, hy, he, fun w => ?_⟩
      by_cases hw : w = v
      · subst w
        simp [hc, hd]
      · simp [hc, hw]
    have h : y.val.2 v * y.inv.2 v = 1 :=
      congrArg (fun z : AdeleRing (𝓞 K) K => z.2 v) y.val_inv
    let z : NarrowIdele K := ⟨narrowSingleAdele v (y.val.2 v), narrowSingleAdele v (y.inv.2 v),
      narrowSingleAdele_mul v _ _ h, narrowSingleAdele_mul v _ _ ((mul_comm _ _).trans h)⟩
    have hz : χ z = 1 := by
      refine hu v hd z rfl ?_ (fun w hw =>
        Pi.mulSingle_eq_of_ne (f := fun u : (HeightOneSpectrum (𝓞 K)) => u.adicCompletion K) hw _)
      change Valued.v (Pi.mulSingle (f := fun u : (HeightOneSpectrum (𝓞 K)) => u.adicCompletion K) v (y.val.2 v) v) = 1
      rw [Pi.mulSingle_eq_same, hc, if_neg (fun h => hv h.1), hx]
    refine ⟨y * z⁻¹, ?_, ?_, fun w => ?_⟩
    · change y.val.1 * 1 = 1
      rw [hy, one_mul]
    · rw [map_mul, he, show χ z⁻¹ = 1 by
        simpa only [map_mul, hz, one_mul, map_one] using congrArg χ (mul_inv_cancel z), mul_one]
    change y.val.2 w * Pi.mulSingle (f := fun u : (HeightOneSpectrum (𝓞 K)) => u.adicCompletion K) v (y.inv.2 v) w = _
    by_cases hw : w = v
    · subst w
      rw [Pi.mulSingle_eq_same, h, if_pos ⟨Finset.mem_insert_self _ _, hd⟩]
    · rw [Pi.mulSingle_eq_of_ne hw, mul_one]
      simp [hc, hw]

private theorem narrow_eventually_one (χ : NarrowIdele K →* ℂ) (hc : Continuous χ)
    (hf : ∃ n : ℕ, 0 < n ∧ ∀ x, χ x ^ n = 1) : ∀ᶠ x in 𝓝 1, χ x = 1 := by
  obtain ⟨n, hn, h⟩ := hf
  let s := (Polynomial.nthRootsFinset n (1 : ℂ)).erase 1
  have hs : (s : Set ℂ)ᶜ ∈ 𝓝 (χ 1) := by
    rw [map_one]
    exact s.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp [s])
  filter_upwards [(hc.tendsto 1) hs] with x hx
  by_contra hx'
  exact hx (Finset.mem_erase.mpr ⟨hx', (Polynomial.mem_nthRootsFinset hn _).mpr (h x)⟩)

/-- No common bound on the ramification depths is required in advance.
The net trims only finitely many unramified components at each stage. -/
theorem narrow_conductor_exists (χ : NarrowIdele K →* ℂ) (hc : Continuous χ)
    (hf : ∃ n : ℕ, 0 < n ∧ ∀ x, χ x ^ n = 1) (hu : NarrowUnramified q χ) :
    ∃ n : ℕ, ∀ x, NarrowLocalUnits (q ^ n) x → χ x = 1 := by
  by_contra! h
  choose x hx hne using h
  let D := ℕ × Finset (HeightOneSpectrum (𝓞 K))
  choose y hi he hy using fun i : D => trim_units χ hu (x i.1) (hx i.1).2.1 i.2
  have hlim : Tendsto y atTop (𝓝 1) := by
    refine narrow_idele_tendsto hi ?_ ?_
    · intro i v
      rw [hy]
      split
      · exact map_one _
      · exact (hx i.1).2.1 v
    intro v
    by_cases hd : v.asIdeal ∣ q.val
    · apply narrow_adic_tendsto v
      intro n
      filter_upwards [eventually_ge_atTop ((n, ∅) : D)] with i hle
      rw [hy, if_neg (fun h => h.2 hd)]
      exact (hx i.1).2.2 v n ((pow_dvd_pow_of_dvd hd n).trans (pow_dvd_pow _ hle.1))
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ((0, {v}) : D)] with i hle
      rw [hy, if_pos ⟨hle.2 (Finset.mem_singleton_self _), hd⟩]
  obtain ⟨i, hiy⟩ := (hlim.eventually (narrow_eventually_one χ hc hf)).exists
  have hfin : χ (finitePart (x i.1)) = 1 := (he i).symm.trans hiy
  have hxinf : χ (x i.1 * (finitePart (x i.1))⁻¹) = 1 := by
    apply narrow_infinite_trivial χ hf
    · exact congrArg (fun z : AdeleRing (𝓞 K) K => z.2) (x i.1).val_inv
    · change ∀ v, 0 < (InfiniteAdeleRing.ringEquiv_mixedSpace K
        ((x i.1).val.1 * 1)).1 v
      rw [mul_one]
      exact (hx i.1).1
  apply hne i.1
  rw [← inv_mul_cancel_right (x i.1) (finitePart (x i.1)), map_mul, hxinf, hfin, mul_one]

/-- Comparison in every degree, keeping the same omitted primes even for n = 0. -/
theorem narrow_finite_descent (hm : ∀ n : ℕ, NarrowMilne (q ^ n * q))
    (χ : NarrowIdele K →* ℂ) (hc : Continuous χ)
    (hf : ∃ n : ℕ, 0 < n ∧ ∀ x, χ x ^ n = 1)
    (hu : NarrowUnramified q χ)
    (hd : ∀ a : Kˣ, χ (narrowDiagonal K a) = 1) (hne : χ ≠ 1) :
    ∃ n : ℕ, let Q := q ^ n * q;
      ∃ ψ : NarrowClass Q →* ℂ, ψ ≠ 1 ∧
        (∀ (P : PrimeAway Q) (x : NarrowIdele K), NarrowUniformizer P x →
          χ x = ψ (narrowClass (primeToIdealOfPrime P))) ∧
        ∀ I : PrimeToIdeal Q, narrowIdealWeight χ I = ψ (narrowClass I) := by
  obtain ⟨n, hl⟩ := narrow_conductor_exists χ hc hf hu
  obtain ⟨ψ, hψ, he⟩ := narrow_descent (hm n) χ hd
    (fun x hx => hl x (narrowLocalUnits_of_dvd (dvd_mul_right _ _) hx)) hne
  refine ⟨n, ψ, hψ, he, fun I => ?_⟩
  unfold narrowIdealWeight
  refine Eq.trans ?_ (idealMultiplicative_eq_prod
    (idealMultiplicative_comp narrowClass_multiplicative ψ) I).symm
  apply Finsupp.prod_congr
  intro P _
  rw [he P _ (narrow_uniformizer_exists P).choose_spec]

/-- Finite-order case for the omitted places. The conductor power is
chosen from continuity before applying either external theorem. -/
theorem narrow_finite_limits {F : Type} [Field F] [NumberField F] [Algebra F K]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hn : 2 ≤ Module.finrank ℚ K)
    (hg : ∀ n : ℕ, NarrowGRS ((primeModulus K S) ^ n * primeModulus K S))
    (hm : ∀ n : ℕ, NarrowMilne ((primeModulus K S) ^ n * primeModulus K S))
    (χ : NarrowIdele K →* ℂ) (hc : Continuous χ)
    (hf : ∃ n : ℕ, 0 < n ∧ ∀ x, χ x ^ n = 1)
    (hu : NarrowUnramified (primeModulus K S) χ)
    (hd : ∀ a : Kˣ, χ (narrowDiagonal K a) = 1) (hne : χ ≠ 1) :
    ∃ n : ℕ, let Q := (primeModulus K S) ^ n * primeModulus K S;
      (∀ P : Ideal (𝓞 K), Prime P → (P ∣ Q.val ↔ ∃ v ∈ S, P.under (𝓞 F) = v.asIdeal)) ∧
      Tendsto (fun X : ℝ => ((normWindow Q X).card : ℝ) / X) atTop
        (𝓝 (fullZetaResidue K * ∏ v ∈ S, (extensionZeta K v)⁻¹)) ∧
      Tendsto (fun X : ℝ => (∑ I ∈ normWindow Q X, narrowIdealWeight χ I) / (X : ℂ))
        atTop (𝓝 0) := by
  obtain ⟨n, hl⟩ := narrow_conductor_exists χ hc hf hu
  have hC : ∀ P : Ideal (𝓞 K), Prime P → P ∣ ((primeModulus K S) ^ n).val →
      ∃ v ∈ S, P.under (𝓞 F) = v.asIdeal := by
    intro P hP hp
    exact (dvd_primeModulus_iff K S P hP).mp (hP.dvd_of_dvd_pow hp)
  refine ⟨n, ?_, narrow_conductor_limits hC hn (hg n) (hm n) χ hd hl hne⟩
  exact fun P hP => (dvd_largerModulus_iff hC P hP).trans (dvd_primeModulus_iff K S P hP)

end Manin
