import HilbertHarmonicCanonicalFunctional
import HilbertTTOrbitDilation

/-! §23, lines 5274–5286. Extend WW-F595 from the shell orbit to its closed
span. The family transport follows the table construction in ttCanonicalLevels. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel
variable (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))

local notation "T" => (fun u : Kˣ => originalEquiv w L (localClass (mellinUnit u)))
variable (σ : L.D.Ω)
local notation "M" => Submodule.span ℂ (Set.range (fun g => L.D.ρ σ g (L.h σ)))

theorem harmonic_span_dilation (u : Kˣ) (v : L.D.X σ) (hv : v ∈ M) :
    ∀ᵐ x ∂L.P.ν, L.P.W σ (L.D.ρ σ (T u) v) x = L.P.W σ v (u.val*x) := by
  have hm := (L.H.inv _ u.ne_zero).quasiMeasurePreserving
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨g,rfl⟩ := h
    exact tt_shell_dilation w L σ u g
  | zero =>
    have he := kirillov_smul w L.D L.ψ L.P σ (L.h σ) 0
    simp only [zero_smul,zero_mul] at he
    filter_upwards [he,hm.ae he] with x hx hy
    rw [map_zero,hx,hy]
  | add a b _ _ ha hb =>
    filter_upwards [ha,hb,harmonic_kirillov_add w L σ (L.D.ρ σ (T u) a) (L.D.ρ σ (T u) b),
      hm.ae (harmonic_kirillov_add w L σ a b)] with x hx hy hz ht
    rw [map_add,hz,hx,hy,ht]
  | smul c a _ ha =>
    filter_upwards [ha,kirillov_smul w L.D L.ψ L.P σ (L.D.ρ σ (T u) a) c,
      hm.ae (kirillov_smul w L.D L.ψ L.P σ a c)] with x hx hy hz
    rw [map_smul,hy,hx,hz]

variable (irr : ∀ i, harmonicHilbertIrred L.D i)
include irr in
theorem harmonic_orbit_sequence (v : L.D.X σ) :
    ∃ a : ℕ → L.D.X σ, (∀ n, a n ∈ M) ∧ Tendsto a atTop (𝓝 v) := by
  have hn : L.h σ ≠ 0 := norm_ne_zero_iff.mp ((L.H.unit σ).trans_ne one_ne_zero)
  have he : v ∈ (M).topologicalClosure := by
    rw [harmonic_local_cyclic L.D σ (irr σ) _ hn]
    trivial
  exact mem_closure_iff_seq_limit.mp he

include irr in
theorem harmonic_full_dilation (u : Kˣ) (v : L.D.X σ) :
    ∀ᵐ x ∂L.P.ν, L.P.W σ (L.D.ρ σ (T u) v) x = L.P.W σ v (u.val*x) := by
  obtain ⟨a,ha,ht⟩ := harmonic_orbit_sequence w L σ irr v
  let R := L.D.ρ σ (T u)
  obtain ⟨s,hs,hu⟩ := (harmonic_kirillov_limit w L σ a v ht).exists_seq_tendsto_ae
  obtain ⟨t,ht',hv⟩ := (harmonic_kirillov_limit w L σ (fun n => R (a (s n))) (R v)
    ((R.continuous.tendsto v).comp (ht.comp hs.tendsto_atTop))).exists_seq_tendsto_ae
  have he := ae_all_iff.mpr (fun n => harmonic_span_dilation w L σ u _ (ha n))
  filter_upwards [(L.H.inv _ u.ne_zero).quasiMeasurePreserving.ae hu,hv,he] with x hx hy hz
  apply tendsto_nhds_unique hy
  exact (hx.comp ht'.tendsto_atTop).congr' (Eventually.of_forall fun n => (hz (s (t n))).symm)

include irr in
theorem harmonic_full_zero (v : L.D.X σ) :
    ∀ᵐ x ∂L.P.ν, x = 0 → L.P.W σ v x = 0 := by
  by_cases h : L.P.ν {0} = 0
  · filter_upwards [show ∀ᵐ x ∂L.P.ν, x ≠ 0 by rw [ae_iff]; simpa only [not_not] using h] with x hx
    exact fun he => (hx he).elim
  suffices he : L.P.W σ v 0 = 0 by
    exact Eventually.of_forall fun x hx => hx.symm ▸ he
  apply Classical.byContradiction
  intro hn
  obtain ⟨b,hb⟩ := tt_atom_riesz w L σ h v hn
  obtain ⟨a,ha,ht⟩ := harmonic_orbit_sequence w L σ irr v
  have hz (n) : inner (𝕜 := ℂ) b (a n) = 0 := by
    have H : M ≤ LinearMap.ker (innerSL ℂ b).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g,rfl⟩
      exact (hb _).trans (tt_shell_no_atom w L σ h g)
    exact H (ha n)
  apply hn
  rw [← hb]
  exact tendsto_nhds_unique ((innerSL ℂ b).continuous.tendsto v |>.comp ht)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hz n).symm))


local notation "U" => ({0}ᶜ : Set K)
set_option maxHeartbeats 1200000

/-- Discard an arbitrary mass at zero. The pairing is unchanged on the
whole Hilbert space since every Kirillov vector vanishes at any such atom. -/
def harmonicPuncturedAction (irr : ∀ i, harmonicHilbertIrred L.D i) : KirillovAction w L.D L.ψ :=
  { L.P with
    ν := L.P.ν.restrict U
    sf := by
      letI := L.P.sf
      infer_instance
    product := fun i a b => (L.P.product i a b).restrict
    iso := by
      intro i a b
      rw [L.P.iso,← integral_indicator (show MeasurableSet U from isClosed_singleton.measurableSet.compl)]
      apply integral_congr_ae
      filter_upwards [harmonic_full_zero w L i irr b] with x hx
      by_cases h : x = 0
      · subst x; simp [hx rfl]
      rw [Set.indicator_of_mem (show x ∈ U from h)]
    action := fun i y b => ae_restrict_of_ae (L.P.action i y b) }

def harmonicPuncturedPlace (irr : ∀ i, harmonicHilbertIrred L.D i) :
    TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w) :=
  { L with
    P := harmonicPuncturedAction w L irr
    H := { L.H with
      inv := by
        intro a ha
        have he : (fun y => a*y) ⁻¹' U = U := by
          ext y
          simp [ha]
        have hp := (L.H.inv a ha).restrict_preimage (show MeasurableSet U from isClosed_singleton.measurableSet.compl)
        rw [he] at hp
        exact hp
      density := by
        change (L.P.ν.restrict U).restrict (unitShell w) = _
        have h : unitShell w ⊆ U := fun x hx =>
          norm_ne_zero_iff.mp ((show ‖x‖ = 1 from hx).trans_ne one_ne_zero)
        rw [Measure.restrict_restrict (tt_unit_open w).measurableSet,Set.inter_eq_left.mpr h]
        exact L.H.density } }

def harmonicPuncturedFamily (irr : ∀ i, harmonicHilbertIrred L.D i) (A : MixedFamily w L) :
    MixedFamily w (harmonicPuncturedPlace w L irr) where
  label := A.label
  x := A.x
  unram := A.unram
  family :=
    { table := fun i =>
        { table := (A.family.table i).table
          residue := (A.family.table i).residue
          translate := (A.family.table i).translate
          fixed := (A.family.table i).fixed }
      span := A.family.span
      compatible := fun i z => ae_restrict_of_ae (A.family.compatible i z)
      fricke := fun i =>
        { a := (A.family.fricke i).a
          ne := (A.family.fricke i).ne
          norm := (A.family.fricke i).norm
          sign := (A.family.fricke i).sign
          shifts := (A.family.fricke i).shifts
          eigen := (A.family.fricke i).eigen }
      a := A.family.a
      ne := A.family.ne
      common := A.family.common
      levels := A.family.levels
      member := A.family.member
      opn := A.family.opn
      compact := A.family.compact
      positive := A.family.positive
      finite := A.family.finite
      dim := A.family.dim
      satake := A.family.satake
      special := A.family.special }

include irr in
theorem harmonic_punctured_measure :
    (harmonicPuncturedPlace w L irr).P.ν =
      (L.P.ν.comap (Units.val : Kˣ → K)).map Units.val := by
  rw [(mixed_unit_embedding K).map_comap]
  have hr : Set.range (Units.val : Kˣ → K) = U := by
    ext x
    exact ⟨by rintro ⟨u,rfl⟩; exact u.ne_zero, fun h => ⟨Units.mk0 x h,rfl⟩⟩
  rw [hr]
  rfl

/- §23, lines 5274–5286. The family over the punctured measure has the
same action, smooth domain, shell vectors and conductor labels. -/
theorem harmonic_dilation_tests (A : MixedFamily w L)
    (χ : Kˣ →* ℂ) (sq : ∀ x, χ x ^ 2 = 1)
    (twist : L.D.Ω → L.D.Ω) (V : ∀ σ, L.D.X σ ≃ₗᵢ[ℂ] L.D.X (twist σ))
    (hv : ∀ σ g v, L.D.ρ (twist σ) (originalEquiv w L g) (V σ v) =
      harmonicLocalDet χ sq g • V σ (L.D.ρ σ (originalEquiv w L g) v))
    (hc : Continuous χ)
    (uniq : ∀ σ, ∀ f g : harmonicSmoothDomain L.D σ →ₗ[ℂ] ℂ, f ≠ 0 →
      (∀ x v, f (harmonicSmoothTranslate L.D σ (L.P.N x) v) = L.ψ x * f v) →
      (∀ x v, g (harmonicSmoothTranslate L.D σ (L.P.N x) v) = L.ψ x * g v) →
      ∃ z : ℂ, g = z • f)
    (unused : ∀ σ, (A.label σ).1 ≠ 0 → A.x σ = 0)
    (irr : ∀ σ, harmonicHilbertIrred L.D σ)
    (sep : ∀ σ π, ∀ B : L.D.X σ ≃ₗᵢ[ℂ] L.D.X π,
      (∀ g v, L.D.ρ π g (B v) = B (L.D.ρ σ g v)) → σ = π)
    {r : ℕ} (bls : ∀ σ, (A.label (twist σ)).1 ≤ max (A.label σ).1 (2*r))
    (c : ℕ) (J : JointLabel → Prop) (fixed : ∀ p, J p → p.1.1 = c ∨ p.2.1 = c)
    {δ : ℝ} (hδ : 0 < δ) : localTestConclusion L.D A.label L.h twist r c J δ := by
  refine harmonic_canonical_tests w (harmonicPuncturedPlace w L irr) ?_
    _ (harmonic_punctured_measure w L irr) (harmonicPuncturedFamily w L irr A)
    χ sq twist V hv hc uniq unused irr sep bls c J fixed hδ
  intro i v u
  exact ae_restrict_of_ae (harmonic_full_dilation w L i irr u v.val)

end QuadraticTwists.Hilbert.Hecke
