import HilbertHarmonicPushedHaar
import HilbertHarmonicPuncturedPlace
import HilbertTTOrbitDilation

/-! §23, lines 5183–5190 and 5199–5206. Construct the common shell line
and its projective place from unitary Kirillov equivalences. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel
  HarmonicUnitarySystem.nr HarmonicUnitarySystem.ip HarmonicUnitarySystem.cp
  harmonic_pushed_sigma
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "ν" => harmonicPushedHaar w
local notation "d₀" => localExponent (differentIdeal ℤ (𝓞 F)) w

def harmonicKirillovShell : Lp ℂ 2 ν :=
  indicatorConstLp 2 (tt_unit_open w).measurableSet
    (by rw [harmonic_pushed_shell]; exact ENNReal.one_ne_top) 1

theorem harmonic_kirillov_shell_norm : ‖harmonicKirillovShell w‖ = 1 := by
  rw [harmonicKirillovShell,norm_indicatorConstLp (by norm_num) (by simp)]
  simp [measureReal_def,harmonic_pushed_shell]

structure HarmonicKirillovData where
  R : HarmonicUnitarySystem w
  mo : MeasurableSpace R.Ω
  pl : @Measure R.Ω mo
  hp : @PlancherelLaw (harmonicProjectiveDual w R) mo pl
  W : ∀ i, R.X i ≃ₗᵢ[ℂ] Lp ℂ 2 ν
  unip : ∀ i b v, ∀ᵐ x ∂ν, W i (R.ρ i (harmonicProjectiveN w b) v) x =
    harmonicProjectivePsi w (x*b) * W i v x
  torus : ∀ i (y : K) (hy : y ≠ 0) v, ∀ᵐ z ∂ν,
    W i (R.ρ i (pglAtHomeo w (projAt w (deltaShiftRep w y hy)))⁻¹ v) z =
      W i v (z/y)

variable (T : HarmonicKirillovData w)

def harmonicKirillovVector (i : T.R.Ω) := (T.W i).symm (harmonicKirillovShell w)

theorem harmonic_kirillov_vector_norm (i : T.R.Ω) :
    ‖harmonicKirillovVector w T i‖ = 1 := by
  rw [harmonicKirillovVector,LinearIsometryEquiv.norm_map,harmonic_kirillov_shell_norm]

theorem harmonic_kirillov_vector (i : T.R.Ω) :
    (T.W i (harmonicKirillovVector w T i) : K → ℂ) =ᵐ[ν] unitIndicator w := by
  rw [harmonicKirillovVector,LinearIsometryEquiv.apply_symm_apply]
  exact indicatorConstLp_coeFn

theorem harmonic_kirillov_diagonal (i : T.R.Ω) (y : K) (hy : y ≠ 0) : ∀ᵐ z ∂ν,
    T.W i (T.R.ρ i (pglAtHomeo w (projAt w (deltaShiftRep w y hy)))⁻¹
      (harmonicKirillovVector w T i)) z = unitIndicator w (z/y) := by
  filter_upwards [T.torus i y hy (harmonicKirillovVector w T i),
    (harmonic_pushed_scale w y⁻¹ (inv_ne_zero hy)).quasiMeasurePreserving.ae
      (harmonic_kirillov_vector w T i)] with z hz he
  rw [hz,div_eq_inv_mul]
  exact he

def harmonicKirillovModel : TracePlace w (mixedTraceChar w) d₀ :=
  harmonicProjectivePlace w T.R ν (fun i => (T.W i).toLinearIsometry)
    T.unip (harmonic_pushed_scale w) (harmonic_pushed_density w)
    (harmonicKirillovVector w T) (harmonic_kirillov_vector_norm w T)
    (harmonic_kirillov_vector w T) (mo := T.mo) T.pl T.hp (harmonic_kirillov_diagonal w T)

def harmonicKirillovPlace : TracePlace w (mixedTraceChar w) d₀ :=
  harmonicGermPlace w (harmonicKirillovModel w T) (harmonic_pushed_zero w)

local notation "L" => harmonicKirillovPlace w T
local notation "D₀" => harmonicKirillovModel w T

theorem harmonic_kirillov_raw (A : MixedFamily w L) (i : (L).D.Ω) (g : (L).D.G) :
    IsLocallyConstant (fun t : Kˣ => (L).P.W i ((L).D.ρ i g ((L).h i)) t.val) := by
  let R := max 2 (A.label i).1
  have hfix := family_shell_fixed w (L).D (L).ψ (L).P (L).h (L).H A.label A.x A.family R
    (le_max_left _ _) i (le_max_right _ _)
  have hs : ∀ᶠ k in 𝓝 (1:(D₀).D.G), (D₀).D.ρ i k ((D₀).h i) = (D₀).h i := by
    filter_upwards [(A.family.opn R).mem_nhds (A.family.levels R).one_mem] with k hk
    exact hfix k hk
  apply harmonic_punctured_raw w (D₀) (harmonic_pushed_zero w) i _ g
  intro x
  exact ⟨_,(tt_canonical_ae w (D₀) _).symm,(tt_shell_canonical w (D₀) i hs x).1⟩

local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "u₀" => harmonicInverseUniformizer w

/-- Local tests and raw smoothness for the same Kirillov model. Newform
data are Schmidt Theorem 1.2.1(ii), §2.4 and Theorem 3.2.2. The ramified
twist bound is Booker–Lee–Strömbergsson Lemma 1.4 (1.1). -/
theorem harmonic_kirillov_tests
    (label : (L).D.Ω → LocalLabel) (irr : ∀ i, harmonicHilbertIrred (L).D i)
    (v : ∀ i, (L).D.X i) (a : (L).D.Ω → ℤ → ℂ)
    (base : ∀ i, ∀ n : ℤ, ∀ᵐ y ∂ν, ‖y‖ = q ^ (-n) → T.W i (v i) y = a i n)
    (neg : ∀ i, ∀ n < 0, a i n = 0)
    (unram : ∀ i, (label i).1 = 0 → ∃ α β : ℂ, ‖α‖ = 1 ∧ α*β = 1 ∧
      ∀ n : ℕ, a i n = satakeValue q α β n)
    (special : ∀ i, (label i).1 = 1 → ∃ δ : ℂ, δ^2 = 1 ∧
      ∀ n : ℕ, a i n = (δ / (q:ℂ)) ^ n)
    (deep : ∀ i, 2 ≤ (label i).1 → ∀ n : ℤ, a i n = if n = 0 then 1 else 0)
    (fix : ∀ i m, levelRep w (label i).1 m →
      (L).D.ρ i (realizedRep w (ambientKirillov w (L).D (L).ψ (L).P (L).h (L).H) (ambientRealization w (L).D (L).ψ (L).P (L).h (L).H) m) (v i) = v i)
    (eig : ∀ i, (L).D.ρ i (frickeAt w (ambientKirillov w (L).D (L).ψ (L).P (L).h (L).H) (ambientRealization w (L).D (L).ψ (L).P (L).h (L).H) (u₀).val (u₀).ne_zero (label i).1) (v i) =
      (labelSign (label i).2:ℂ) • v i)
    (finite : ∀ r i, FiniteDimensional ℂ (invariantSpace (L).D (harmonicDualLevel w L r) i))
    (dim : ∀ r i, Module.finrank ℂ (invariantSpace (L).D (harmonicDualLevel w L r) i) =
      r+1-(label i).1)
    (sep : ∀ σ π, ∀ U : (L).D.X σ ≃ₗᵢ[ℂ] (L).D.X π,
      (∀ g z, (L).D.ρ π g (U z) = U ((L).D.ρ σ g z)) → σ = π)
    (exh : harmonicExhaustiveTemperedDual w L)
    (fell : ∀ σ, harmonicFell (L).D σ) :
    ∃ A : MixedFamily w L, (∀ i g, IsLocallyConstant (fun y : Kˣ => (L).P.W i ((L).D.ρ i g ((L).h i)) y.val)) ∧
      A.label = label ∧ A.family.a = (u₀).val ∧
      (∀ i, oldVector (A.family.table i).table 0 = v i) ∧
      (∀ i j, oldVector (A.family.table i).table j = harmonicNewShift w L i (v i) j) ∧
      (∀ i, (A.family.table i).table.b = a i 1) ∧
      (∀ i, |A.x i| ≤ satakeRadius q) ∧ (∀ i, (label i).1 ≠ 0 → A.x i = 0) ∧
      (∀ i, IsLeast {r : ℕ | Nontrivial (invariantSpace (L).D (harmonicDualLevel w L r) i)}
        (label i).1) ∧
      ∀ (χ : (fieldAt w)ˣ →* ℂ) (sq : ∀ x, χ x ^ 2 = 1), Continuous χ →
      (∀ m : ℕ, 0 < m → (∀ u, adjointRayUnit w m u → χ u = 1) →
        (∃ u, adjointRayUnit w (m-1) u ∧ χ u = -1) →
        ∀ σ π, ∀ U : (L).D.X σ ≃ₗᵢ[ℂ] (L).D.X π,
          (∀ g z, (L).D.ρ π (originalEquiv w L g) (U z) =
            harmonicLocalDet χ sq g • U ((L).D.ρ σ (originalEquiv w L g) z)) →
          (label π).1 ≤ max (label σ).1 (2*m)) →
      let r := harmonicCharacterConductor w χ
      IsLeast {m : ℕ | ∀ u, adjointRayUnit w m u → χ u = 1} r ∧
      ∃ (t : (L).D.Ω → (L).D.Ω) (V : ∀ σ, (L).D.X σ ≃ₗᵢ[ℂ] (L).D.X (t σ)),
        Function.Involutive t ∧ harmonicRelativeInput w L A t r ∧
        (∀ σ g z, (L).D.ρ (t σ) (originalEquiv w L g) (V σ z) =
          harmonicLocalDet χ sq g • V σ ((L).D.ρ σ (originalEquiv w L g) z)) ∧
        (∀ σ π, ∀ U : (L).D.X σ ≃ₗᵢ[ℂ] (L).D.X π,
          (∀ g z, (L).D.ρ π (originalEquiv w L g) (U z) =
            harmonicLocalDet χ sq g • U ((L).D.ρ σ (originalEquiv w L g) z)) → t σ = π) ∧
        (∀ σ, max (label (t σ)).1 (2*r) = max (label σ).1 (2*r)) ∧
        (∀ R : ℕ, 2 ≤ R → ∃ B : SpectralTest (L).D (L).h,
          ∀ σ, B.A σ = if (label σ).1 ≤ R then 1 else 0) ∧
        (∀ R : ℕ, (L).pl {σ | (label σ).1 ≤ R} < ⊤) ∧
        ∀ c : ℕ, ∃ B : SpectralTest (L).D (L).h,
          (∀ σ, B.A σ = if (label σ).1 ≤ max 2 (c + 2*r) then 1 else 0) ∧
          ∀ J : JointLabel → Prop, (∀ p, J p → p.1.1 = c ∨ p.2.1 = c) →
            (∀ σ, J (twistPair label t σ) → B.A σ = 1 ∧ B.A (t σ) = 1) ∧
            (∀ δ : ℝ, 0 < δ → localTestConclusion (L).D label (L).h t r c J δ) ∧
            ((∃ σ, J (twistPair label t σ)) ↔
              0 < (L).pl.real {σ | J (twistPair label t σ)}) := by
  have hb (i) (n : ℤ) : ∀ᵐ y ∂(L).P.ν, ‖y‖ = q ^ (-n) → (L).P.W i (v i) y = a i n := by
    have he : ((L).P.W i (v i)) =ᵐ[ν] (T.W i (v i) : K → ℂ) :=
      (harmonic_punctured_ae w (D₀) (harmonic_pushed_zero w) ((D₀).P.W i (v i))).trans
        (harmonic_smooth_ae w ν (T.W i (v i)))
    filter_upwards [he,base i n] with y hy h
    exact fun hn => hy.trans (h hn)
  obtain ⟨A,ha⟩ := harmonic_schmidt_tests w L label irr v a hb neg unram special deep
    fix eig finite dim sep exh fell
  exact ⟨A,harmonic_kirillov_raw w T A,ha⟩

end QuadraticTwists.Hilbert.Hecke
