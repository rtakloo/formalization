import HilbertHarmonicIwahoriVector
import HilbertHarmonicCanonicalFunctional

/-! §22, lines 5100–5107. Exact normalized kernel on the rational
completion and canonical Whittaker value on the original new line. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
variable {p : ℕ} [Fact p.Prime] {D : ℤ}
local notation "w" => harmonicRatPlace p
local notation "K" => ℚ_[p]
local notation "O" => ℤ_[p]
local notation "E" => Classical.choose (harmonic_completion (p:=p))

theorem harmonic_rational_kernel (φ : fieldAt w → ℂ) (hc : BallConductor w φ 0) :
    ∃ ψ : AddChar K ℂ, (∀ x : K, ψ x = 1 ↔ ‖x‖ ≤ 1) ∧ ∀ t, ψ (E t) = φ t := by
  let e := harmonicRamifiedEquiv p
  let ψ : AddChar K ℂ := {
    toFun := fun x => φ (e.symm x)
    map_zero_eq_one' := by rw [map_zero]; exact hc.trivial _ (by simp)
    map_add_eq_mul' := fun x y => by rw [map_add,hc.add] }
  have he (t) : ψ (E t) = φ t := congrArg φ (e.symm_apply_apply t)
  have hnorm (t) : ‖E t‖ = ‖t‖ := (harmonic_completion (p:=p)).choose_spec t
  have triv (t : K) (ht : ‖t‖ ≤ 1) : ψ t = 1 := by
    obtain ⟨y,rfl⟩ := (harmonic_completion_bijective (p:=p)).2.2 t
    rw [he]
    apply hc.trivial
    rw [hnorm] at ht
    simpa using ht
  refine ⟨ψ,fun x => ⟨?_,triv x⟩,he⟩
  intro hx
  by_contra! h
  have hpx : (p:ℝ) ≤ ‖x‖ := by
    have hiff := Padic.norm_le_pow_iff_norm_lt_pow_add_one x 0
    simp only [zpow_zero,zero_add,zpow_one] at hiff
    exact le_of_not_gt (mt hiff.mpr (not_le.mpr h))
  have hpos : 0 < ‖x‖ := zero_lt_one.trans h
  obtain ⟨y,hy,hn⟩ := hc.witness
  have hrat : Ideal.absNorm (w).maximalIdeal.asIdeal = p := (harmonic_rat_place p (Fact.out : p.Prime)).2
  rw [zero_add,pow_one,hrat] at hy
  let b : O := ⟨E y / x, by rw [norm_div,hnorm]; exact (div_le_one hpos).mpr (hy.trans hpx)⟩
  obtain ⟨n,hnd⟩ := PadicInt.denseRange_natCast.exists_dist_lt b (inv_pos.mpr hpos)
  have ha : ‖E y - n • x‖ ≤ 1 := by
    rw [dist_eq_norm] at hnd
    have eq : E y - n • x = ((b:K) - (n:K))*x := by
      rw [sub_mul,nsmul_eq_mul]
      exact congrArg (· - (n:K)*x) (div_mul_cancel₀ (E y) (norm_pos_iff.mp hpos)).symm
    rw [eq,norm_mul]
    exact (le_div_iff₀ hpos).mp (by rw [one_div]; exact hnd.le)
  apply hn
  rw [← he,← sub_add_cancel (E y) (n • x),AddChar.map_add_eq_mul,triv _ ha,
    AddChar.map_nsmul_eq_pow,hx,one_pow,one_mul]

variable (L : TracePlace (harmonicRatPlace p) (mixedTraceChar (harmonicRatPlace p))
    (localExponent (differentIdeal ℤ (𝓞 ℚ)) (harmonicRatPlace p)))
    (J : MixedFamily (harmonicRatPlace p) L) (a σ : L.D.Ω)
    (hD : rationalFundamental D) (hp : p ∈ D.natAbs.primeFactors)
local notation "R" => harmonicRamifiedAction L σ hD hp

omit [Fact p.Prime] in
theorem harmonic_old_germ :
    ttCanonical w L (L.P.W a (oldVector (J.family.table a).table 0)) 1 = 1 := by
  let T := (J.family.table a).table
  have hu := family_sample w L.D L.ψ L.P L.h L.H J.label J.x J.family a
  refine tt_germ_value w L _ _ _ ⟨one_ne_zero, unitShell w,tt_unit_open w,norm_one,?_⟩
  obtain ⟨i⟩ := T.u
  filter_upwards [hu.samples (T.W 0) i] with y hy
  intro h
  exact (hy h).trans ((T.values 0 0 i).trans (by simpa using T.zero))

theorem harmonic_iwahori_germ [NeZero (rationalModulus D p)]
    (U : L.D.X a ≃ₗᵢ[ℂ] L.D.X σ)
    (inter : ∀ m : InvertibleAt w, ∀ y,
      L.D.ρ σ (L.H.e (projAt w m)) (U y) =
      harmonicPadicChar hD hp ((E).mapMatrix m.val).det •
        U (L.D.ρ a (L.H.e (projAt w m)) y))
    (irr : harmonicHilbertIrred L.D σ) (ha : (J.label a).1 ≤ 1)
    (dil : ∀ b (v : harmonicSmoothDomain L.D b) (u : (fieldAt w)ˣ),
      ∀ᵐ x ∂L.P.ν, L.P.W b (L.D.ρ b (originalEquiv w L (localClass (mellinUnit u))) v) x =
        L.P.W b v (u.val * x)) :
    harmonicHilbertIrred L.D σ ∧
    ∃ z : L.D.X σ, harmonicIwahoriFixed (p:=p) R z ∧
      ∃ ℓ : L.D.X σ →ₗ[ℂ] ℂ, ∀ x : O, ℓ (R (harmonicShear D p x) z) =
        ZMod.stdAddChar (rationalReduction D p x) := by
  obtain ⟨ψ,hk,heq⟩ := harmonic_rational_kernel (p:=p) L.ψ
    (place_normalized_character w L (mixed_trace_exact w))
  obtain ⟨Λ,hΛ⟩ := harmonic_canonical_linear w L dil a
  refine harmonic_iwahori_model L J a σ hD hp U inter irr ha ψ hk Λ ?_ ?_
  · rw [hΛ]
    exact (harmonic_old_germ L J a).trans_ne one_ne_zero
  intro x v
  rw [heq,hΛ,hΛ]
  obtain ⟨hn,B,ho,hu,he⟩ := harmonic_smooth_germ w L dil a v
  have hl := (tt_character_lc w L).comp_continuous
    (show Continuous (fun y : fieldAt w => x*y) from continuous_const.mul continuous_id)
  refine tt_germ_value w L _ _ _ ⟨hn,B ∩ {y | L.ψ (x*y) = L.ψ x},
    ho.inter (hl.isOpen_fiber _),⟨hu,by simp⟩,?_⟩
  filter_upwards [he,L.P.action a x v] with y hy hd
  rw [mul_comm y x] at hd
  exact fun h => hd.trans (congrArg₂ (· * ·) h.2 (hy h.1))

end QuadraticTwists.Hilbert.Hecke

