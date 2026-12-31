import Manin.NarrowIdele

/-! Lemma 8.1. Coordinate convergence of finite local units gives convergence
in the idèle topology, which also controls the inverse coordinates. -/

namespace Manin

open NumberField IsDedekindDomain Filter Topology
open scoped RestrictedProduct

variable {K : Type} [Field K] [NumberField K] {ι : Type} {l : Filter ι}

/-- Principal unit neighborhoods of increasing depth form a basis at one. -/
theorem narrow_adic_tendsto (v : HeightOneSpectrum (𝓞 K)) {f : ι → v.adicCompletion K}
    (h : ∀ n : ℕ, ∀ᶠ i in l, Valued.v (f i - 1) ≤ Multiplicative.ofAdd (-(n : ℤ))) :
    Tendsto f l (𝓝 1) := by
  intro s hs
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.mp hs
  let m := (WithZero.unzero γ.ne_zero).toAdd
  let n := (-m).toNat + 1
  have hn : (↑(Multiplicative.ofAdd (-(n : ℤ))) : WithZero (Multiplicative ℤ)) < γ.val := by
    rw [← WithZero.coe_unzero γ.ne_zero, WithZero.coe_lt_coe]
    change -(n : ℤ) < m
    unfold n
    omega
  exact (h n).mono fun i hi => hγ (lt_of_le_of_lt hi hn)

private theorem narrow_adele_tendsto {x : ι → AdeleRing (𝓞 K) K}
    (hi : ∀ i, (x i).1 = 1) (hu : ∀ i v, Valued.v ((x i).2 v) = 1)
    (hc : ∀ v, Tendsto (fun i => (x i).2 v) l (𝓝 1)) :
    Tendsto x l (𝓝 1) := by
  let y : ι → Πʳ v : HeightOneSpectrum (𝓞 K), [v.adicCompletion K, v.adicCompletionIntegers K]_[⊤] :=
    fun i => ⟨fun v => (x i).2 v, .of_forall fun v => (hu i v).le⟩
  have hy : Tendsto y l (𝓝 1) := by
    apply RestrictedProduct.isEmbedding_coe_of_top.tendsto_nhds_iff.mpr
    exact tendsto_pi_nhds.mpr hc
  have hfin : Tendsto (fun i => (x i).2) l (𝓝 1) :=
    ((RestrictedProduct.continuous_inclusion
      (R := fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
      (A := fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletionIntegers K)
      (show (cofinite : Filter (HeightOneSpectrum (𝓞 K))) ≤ ⊤ from le_top)).tendsto 1).comp hy
  have hinf : Tendsto (fun i => (x i).1) l (𝓝 1) := by
    simp only [hi]
    exact tendsto_const_nhds
  exact hinf.prodMk_nhds hfin

/-- Convergence for idèles with trivial archimedean coordinates and unit
finite coordinates follows from convergence at every finite place. -/
theorem narrow_idele_tendsto {x : ι → NarrowIdele K}
    (hi : ∀ i, (x i).val.1 = 1) (hu : ∀ i v, Valued.v ((x i).val.2 v) = 1)
    (hc : ∀ v, Tendsto (fun i => (x i).val.2 v) l (𝓝 1)) :
    Tendsto x l (𝓝 1) := by
  have hinv (i : ι) (v : HeightOneSpectrum (𝓞 K)) : ((x i)⁻¹).val.2 v = ((x i).val.2 v)⁻¹ := by
    have he : (x i).val.2 v * ((x i)⁻¹).val.2 v = 1 :=
      congrArg (fun a : AdeleRing (𝓞 K) K => a.2 v) (x i).val_inv
    exact (inv_eq_of_mul_eq_one_right he).symm
  have hi' (i : ι) : ((x i)⁻¹).val.1 = 1 := by
    have he : (x i).val.1 * ((x i)⁻¹).val.1 = 1 :=
      congrArg (fun a : AdeleRing (𝓞 K) K => a.1) (x i).val_inv
    rwa [hi, one_mul] at he
  have hu' (i : ι) (v : HeightOneSpectrum (𝓞 K)) : Valued.v (((x i)⁻¹).val.2 v) = 1 := by
    rw [hinv, map_inv₀, hu, inv_one]
  have hc' (v : HeightOneSpectrum (𝓞 K)) : Tendsto (fun i => ((x i)⁻¹).val.2 v) l (𝓝 1) := by
    simp only [hinv]
    simpa only [inv_one] using (hc v).inv₀ one_ne_zero
  have h := narrow_adele_tendsto (x := fun i => (x i).val) hi hu hc
  have h' := narrow_adele_tendsto (x := fun i => ((x i)⁻¹).val) hi' hu' hc'
  apply Units.isEmbedding_embedProduct.tendsto_nhds_iff.mpr
  exact h.prodMk_nhds ((MulOpposite.continuous_op.tendsto 1).comp h')

end Manin
