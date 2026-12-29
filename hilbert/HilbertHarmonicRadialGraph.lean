import HilbertHarmonicFullDilation
import HilbertTTSphericalMass

/-! §23, lines 5215–5223. Realize shell coordinates by the graph of
almost-everywhere radial profiles in the Hilbert Kirillov model. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory WithZeroMulInt
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 90000
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
variable (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (σ : L.D.Ω)
local notation "X" => L.D.X σ

theorem harmonic_radial_norm (y : K) (hy : y ≠ 0) :
    ∃ n : ℤ, ‖y‖ = q ^ (-n) := by
  have hv := (Valuation.ne_zero_iff (Valued.v : Valuation K (WithZero (Multiplicative ℤ)))).mpr hy
  refine ⟨-(WithZero.unzero hv).toAdd,?_⟩
  change (toNNReal (absNorm_ne_zero w.maximalIdeal) (Valued.v y) : ℝ) = _
  rw [toNNReal_neg_apply _ hv,NNReal.coe_zpow,neg_neg]
  rfl

theorem harmonic_radial_positive (n : ℤ) :
    L.P.ν {y : K | ‖y‖ = q ^ (-n)} ≠ 0 := by
  have hq : 1 < q := by exact_mod_cast one_lt_absNorm w.maximalIdeal
  have hpos := zpow_pos (zero_lt_one.trans hq) (-n)
  obtain ⟨p,hp⟩ := completion_generator w.maximalIdeal
  have h : ‖(p:K)‖ = q⁻¹ := by
    have he := completion_power w.maximalIdeal p hp 1
    rw [pow_one, Nat.cast_one,Real.rpow_neg_one] at he
    exact he
  have hn : ‖(p:K)^n‖ = q ^ (-n) := by rw [norm_zpow,h,inv_zpow,zpow_neg]
  apply tt_torus_positive w L ((p:K)^n) (norm_ne_zero_iff.mp (hn.trans_ne hpos.ne')) _ _ hn
  simpa [Metric.sphere] using IsUltrametricDist.isOpen_sphere (0:K) hpos.ne'

def harmonicRadialGraph : Submodule ℂ (X × (ℤ → ℂ)) where
  carrier := {a | ∀ n : ℤ, ∀ᵐ y ∂L.P.ν, ‖y‖ = q ^ (-n) → L.P.W σ a.1 y = a.2 n}
  zero_mem' := by
    intro n
    have h := kirillov_smul w L.D L.ψ L.P σ (L.h σ) 0
    simp only [zero_smul,zero_mul] at h
    exact h.mono fun _ hy _ => hy
  add_mem' := by
    intro a b ha hb n
    filter_upwards [ha n,hb n,harmonic_kirillov_add w L σ a.1 b.1] with y h k e
    exact fun hy => e.trans (congrArg₂ (· + ·) (h hy) (k hy))
  smul_mem' := by
    intro c a ha n
    filter_upwards [ha n,kirillov_smul w L.D L.ψ L.P σ a.1 c] with y h e
    exact fun hy => e.trans (congrArg (c * ·) (h hy))

local notation "S" => harmonicRadialGraph w L σ

def harmonicRadialEmbed : S →ₗ[ℂ] X := (LinearMap.fst ℂ X (ℤ → ℂ)).comp (S).subtype

def harmonicRadialKir : S →ₗ[ℂ] (ℤ → Unit → ℂ) where
  toFun a n _ := a.val.2 n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem harmonic_radial_embed : Function.Injective (harmonicRadialEmbed w L σ) := by
  intro a b h
  change a.val.1 = b.val.1 at h
  refine Subtype.ext (Prod.ext h (funext fun n => ?_))
  obtain ⟨y,hy,ha,hb⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (harmonic_radial_positive w L n) (ae_restrict_of_ae ((a.property n).and (b.property n)))
  exact (ha hy).symm.trans ((congrArg (fun v => L.P.W σ v y) h).trans (hb hy))

theorem harmonic_radial_kir (irr : ∀ i, harmonicHilbertIrred L.D i) :
    Function.Injective (harmonicRadialKir w L σ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a h
  have hz (n : ℤ) : a.val.2 n = 0 := congrFun (congrFun h n) ()
  have he : ∀ᵐ y ∂L.P.ν, L.P.W σ a.val.1 y = 0 := by
    filter_upwards [ae_all_iff.mpr a.property,harmonic_full_zero w L σ irr a.val.1] with y hy h0
    by_cases e : y = 0
    · exact h0 e
    obtain ⟨n,hn⟩ := harmonic_radial_norm w y e
    exact (hy n hn).trans (hz n)
  apply harmonic_radial_embed w L σ
  rw [map_zero]
  change a.val.1 = 0
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  rw [L.P.iso]
  apply integral_eq_zero_of_ae
  filter_upwards [he] with y hy
  rw [hy,mul_zero]; rfl

theorem harmonic_radial_shell :
    (L.h σ,fun n : ℤ => if n = 0 then (1:ℂ) else 0) ∈ S := by
  intro n
  have hq : 1 < q := by exact_mod_cast one_lt_absNorm w.maximalIdeal
  filter_upwards with y hy
  change L.P.W σ (L.h σ) y = _
  rw [L.H.vector]
  by_cases h : n = 0
  · have hmem : y ∈ unitShell w := by simpa [unitShell,h] using hy
    simp [unitIndicator,hmem,h]
  have hout : y ∉ unitShell w := by
    intro e
    have eq : q ^ (-n) = q ^ (0:ℤ) := by
      rw [zpow_zero,← hy]
      exact e
    exact h (neg_eq_zero.mp ((zpow_right_strictMono₀ hq).injective eq))
  simp [unitIndicator,hout,h]

/-- The data on translates are almost-everywhere shell values.
The constructed table also has the unit-shell compatibility needed by
LocalFamily, including for arbitrary vectors of the graph. -/
theorem harmonic_radial_table (irr : ∀ i, harmonicHilbertIrred L.D i)
    (c : ℕ) (b : ℂ) (a : ℤ → ℂ) (z : ℕ → X)
    (values : ∀ j : ℕ, ∀ n : ℤ, ∀ᵐ y ∂L.P.ν, ‖y‖ = q ^ (-n) → L.P.W σ (z j) y = a (n-j))
    (neg : ∀ n < 0, a n = 0) (zero : a 0 = 1)
    (unram : c = 0 → ∀ n > 0, a n = b * a (n-1) - (q:ℂ)⁻¹ * a (n-2))
    (special : c = 1 → ∀ n > 0, a n = b * a (n-1))
    (deep : 2 ≤ c → ∀ n > 0, a n = 0) :
    ∃ T : NewvectorTable X (L.h σ) c, T.q = q ∧ T.a = a ∧ T.b = b ∧
      (∀ j, oldVector T j = z j) ∧
      ∀ v, ∀ᵐ y ∂L.P.ν, ‖y‖ = 1 → ∃ i, L.P.W σ (T.embed v) y = T.kir v 0 i := by
  let T : NewvectorTable X (L.h σ) c := {
    «S» := S
    embed := harmonicRadialEmbed w L σ
    embedding := harmonic_radial_embed w L σ
    ι := Unit
    kir := harmonicRadialKir w L σ
    inj := harmonic_radial_kir w L σ irr
    v := ⟨_,harmonic_radial_shell w L σ⟩
    hv := rfl
    shell := fun _ _ => rfl
    W := fun j => ⟨(z j,fun n => a (n-j)),values j⟩
    a := a
    values := fun _ _ _ => rfl
    neg := neg
    zero := zero
    b := b
    «q» := q
    unram := unram
    special := special
    deep := deep }
  refine ⟨T,rfl,rfl,rfl,fun _ => rfl,?_⟩
  intro v
  have h := (show S from v).property 0
  filter_upwards [h] with y hy hu
  exact ⟨(),hy (by simpa using hu)⟩

end QuadraticTwists.Hilbert.Hecke
