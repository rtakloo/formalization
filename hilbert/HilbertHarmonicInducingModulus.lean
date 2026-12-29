import HilbertHarmonicCharacterConductor
import HilbertAdjointTwistBound

/-! §29, 6856–6878. Inducing character conductors in the three local cases
of Gelbart–Jacquet §3.7 and Schmidt, Theorem 2.3.2. The ramification and
norm identities are local field inputs. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter Topology Finset
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical
set_option maxHeartbeats 3000000
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
variable (v : FinitePlace F) (w : FinitePlace K)
local notation "q" => (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
local notation "Q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)

/-- A character need only be constant near one. No quadratic restriction
is imposed on the inducing character, even over a complex extension. -/
theorem harmonic_inducing_depth (χ : (fieldAt w)ˣ →* ℂˣ)
    (smooth : ∀ᶠ u in 𝓝 (1 : (fieldAt w)ˣ), χ u = 1) (n : ℕ) :
    harmonicCharacterConductor w ((Units.coeHom ℂ).comp χ) ≤ n ↔
      ∀ u, adjointRayUnit w n u → χ u = 1 := by
  have hq : 1 < Q := by exact_mod_cast one_lt_absNorm w.maximalIdeal
  have near : ∀ᶠ x : fieldAt w in 𝓝 1, ∀ u : (fieldAt w)ˣ, u.val = x → χ u = 1 := by
    rw [← Units.val_one (α:=fieldAt w),
      ← (IsOpenUnits.isOpenEmbedding_unitsVal (M:=fieldAt w)).map_nhds_eq,Filter.eventually_map]
    filter_upwards [smooth] with u hu t ht
    exact (congrArg χ (Units.ext ht)).trans hu
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp near
  have grow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr (zero_le_one.trans hq.le)) (inv_lt_one_of_one_lt₀ hq)
  obtain ⟨d,hd⟩ := (grow.eventually (gt_mem_nhds hε)).exists
  let φ := (Units.coeHom ℂ).comp χ
  have hit : ∀ u, adjointRayUnit w d u → φ u = 1 := by
    intro u hu
    exact congrArg Units.val (hball (by rw [dist_eq_norm]; exact hu.2.trans_lt hd) u rfl)
  have min : ∀ u, adjointRayUnit w (harmonicCharacterConductor w φ) u → φ u = 1 :=
    Nat.sInf_mem (s := {m : ℕ | ∀ u, adjointRayUnit w m u → φ u = 1}) ⟨d,hit⟩
  refine ⟨fun h u hu => Units.ext (min u ⟨hu.1,hu.2.trans ?_⟩),
    fun h => Nat.sInf_le (fun u hu => congrArg Units.val (h u hu))⟩
  exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hq.le) h

/-- The quadratic norm is a product of two conjugates. This includes n = 0
because a unit automatically has distance at most one from one. -/
theorem harmonic_quadratic_norm_ray
    (N : (fieldAt w)ˣ →* (fieldAt v)ˣ) (ι : fieldAt v →+* fieldAt w)
    (σ : fieldAt w ≃+* fieldAt w)
    (norm : ∀ u, ι (N u).val = u.val * σ u.val)
    (scale : ∀ x, ‖ι x‖ = ‖x‖^2) (iso : ∀ y, ‖σ y‖ = ‖y‖)
    (e : ℕ) (he : e ≤ 2) (res : Q^e = q^2)
    (n : ℕ) (u : (fieldAt w)ˣ) (unit : ‖u.val‖ = 1)
    (deep : n ≠ 0 → ‖u.val - 1‖ ≤ Q⁻¹ ^ (2*n)) :
    adjointRayUnit v n (N u) := by
  have hq : 1 < Q := by exact_mod_cast one_lt_absNorm w.maximalIdeal
  have hunit : ‖(N u).val‖^2 = 1 := by
    rw [← scale,norm,norm_mul,iso,unit,one_mul]
  have close : ‖u.val - 1‖ ≤ Q⁻¹ ^ (e*n) := by
    by_cases hn : n = 0
    · simpa [hn,unit,sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max u.val (-1)
    exact (deep hn).trans (pow_le_pow_of_le_one (by positivity)
      (inv_le_one_of_one_le₀ hq.le) (Nat.mul_le_mul_right _ he))
  refine ⟨by nlinarith [norm_nonneg (N u).val],?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ q⁻¹ ^ n)).mp
  rw [← scale,map_sub,map_one,norm,← pow_mul,Nat.mul_comm n 2,pow_mul,inv_pow,
    ← res,← inv_pow,← pow_mul]
  rw [show u.val * σ u.val - 1 = u.val * σ (u.val - 1) + (u.val - 1) by
    rw [map_sub,map_one]; ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ close)
  rw [norm_mul,unit,one_mul,iso]
  exact close

local notation "a" => (fun (p : FinitePlace K) (ξ : (fieldAt p)ˣ →* ℂˣ) =>
  harmonicCharacterConductor p (MonoidHom.comp (Units.coeHom ℂ) ξ))

def harmonicInducingFormula (ξ : (fieldAt w)ˣ →* ℂˣ) (r : ℕ) : Prop :=
  (∃ b, r = a w ξ + b) ∨
  (∃ f δ, 1 ≤ f ∧ r = f * a w ξ + δ) ∨
  ∃ (μ : (fieldAt v)ˣ →* ℂˣ) (N : (fieldAt w)ˣ →* (fieldAt v)ˣ)
    (ι : fieldAt v →+* fieldAt w) (σ : fieldAt w ≃+* fieldAt w) (e b : ℕ),
    r = harmonicCharacterConductor v ((Units.coeHom ℂ).comp μ) + b ∧
    ξ = μ.comp N ∧ (∀ᶠ u in 𝓝 (1 : (fieldAt v)ˣ), μ u = 1) ∧
    (∀ u, ι (N u).val = u.val * σ u.val) ∧ (∀ x, ‖ι x‖ = ‖x‖^2) ∧
    (∀ y, ‖σ y‖ = ‖y‖) ∧ e ≤ 2 ∧ Q^e = q^2

theorem harmonic_inducing_modulus (E : Finset (FinitePlace F))
    (level chi : FinitePlace F → ℕ) (below : FinitePlace K → FinitePlace F)
    (finite : ∀ p ∈ E, {u | below u = p}.Finite) :
    ∃ (T : Finset (FinitePlace K)) (m : FinitePlace K → ℕ),
      (∀ u, u ∈ T ↔ below u ∈ E) ∧ (∀ u ∉ T, m u = 0) ∧
      (∀ u ∈ T, m u = 2 * (level (below u) + 2*chi (below u))) ∧
      ∀ (rep : FinitePlace F → ℕ) (ξ : ∀ u : FinitePlace K, (fieldAt u)ˣ →* ℂˣ),
      (∀ p ∈ E, rep p ≤ level p + 2*chi p) → (∀ p ∉ E, rep p = 0) →
      (∀ u, ∀ᶠ z in 𝓝 (1 : (fieldAt u)ˣ), ξ u z = 1) →
      (∀ u, harmonicInducingFormula (below u) u (ξ u) (rep (below u))) →
      ∀ u, a u (ξ u) ≤ m u ∧
        ∀ z : (fieldAt u)ˣ, ‖z.val‖ = 1 →
          ‖z.val - 1‖ ≤ (Ideal.absNorm u.maximalIdeal.asIdeal:ℝ)⁻¹ ^ m u → ξ u z = 1 := by
  let m := fun u => if below u ∈ E then 2 * (level (below u) + 2*chi (below u)) else 0
  have fin : {u | below u ∈ E}.Finite := by
    refine (E.finite_toSet.biUnion finite).subset ?_
    intro u hu
    exact Set.mem_iUnion₂.mpr ⟨below u,hu,rfl⟩
  refine ⟨fin.toFinset,m,fun u => by simp,fun u hu => if_neg (by simpa using hu),
    fun u hu => if_pos (by simpa using hu),?_⟩
  intro rep ξ hin hout smooth law
  have bound : ∀ u, a u (ξ u) ≤ m u := by
    apply adjoint_inducing_conductor E level chi rep hin hout below (fun u => a u (ξ u))
    intro u
    rcases law u with split | regular | ⟨μ,N,ι,σ,e,b,eq,factor,hμ,norm,scale,iso,he,res⟩
    · exact Or.inl split
    · exact Or.inr (Or.inl regular)
    refine Or.inr (Or.inr ⟨_,b,eq,?_⟩)
    apply (harmonic_inducing_depth u _ (smooth u) _).mpr
    intro z hz
    rw [factor,MonoidHom.comp_apply]
    exact (harmonic_inducing_depth (below u) μ hμ _).mp le_rfl _
      (harmonic_quadratic_norm_ray _ _ N ι σ norm scale iso e he res _ z hz.1 (fun _ => hz.2))
  exact fun u => ⟨bound u,fun z h h' =>
    (harmonic_inducing_depth u _ (smooth u) _).mp (bound u) z ⟨h,h'⟩⟩

end QuadraticTwists.Hilbert.Hecke
