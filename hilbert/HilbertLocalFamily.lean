import HilbertAmbientDual
import HilbertCommonAverages
import HilbertShellSpecialize
import HilbertLevelAverage

/-! §23. Simultaneous local newform data. Only newvectors at their
conductors, table data, the Fricke sign there, compact-open levels
and their fixed-space dimensions are supplied. The common inverse
uniformizer is independent of σ. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
attribute [local instance] localMeas localBorel localProper hHaar
variable (D : TestDual) (ψ : fieldAt w → ℂ) (P : KirillovAction w D ψ)
  (h : ∀ σ, D.X σ) (H : AmbientModel w D ψ P h)
  (label : D.Ω → LocalLabel) (x : D.Ω → ℝ)
local notation "M" => ambientKirillov w D ψ P h H
local notation "R" => ambientRealization w D ψ P h H

/-- The isometric pairing determines scalar multiplication in the
Hilbert model almost everywhere, even for arbitrary representatives. -/
theorem kirillov_smul (σ : D.Ω) (u : D.X σ) (a : ℂ) :
    ∀ᵐ y ∂P.ν, P.W σ (a • u) y = a * P.W σ u y := by
  let z := fun y => P.W σ (a • u) y - a * P.W σ u y
  let f := fun (v : D.X σ) y => conj (P.W σ v y) * z y
  have he (v : D.X σ) : Integrable (f v) P.ν ∧ (∫ y, f v y ∂P.ν) = 0 := by
    have e : f v = fun y =>
        conj (P.W σ v y) * P.W σ (a • u) y - a * (conj (P.W σ v y) * P.W σ u y) := by
      funext y
      simp only [f,z]
      ring
    have h1 := P.product σ v (a • u)
    have h2 := (P.product σ v u).const_mul a
    rw [e]
    exact ⟨h1.sub h2,by
      rw [integral_sub h1 h2,integral_const_mul,← P.iso,← P.iso,inner_smul_right,sub_self]⟩
  let g := fun y => f (a • u) y - conj a * f u y
  have hi : Integrable g P.ν := (he _).1.sub ((he u).1.const_mul _)
  have hz : (∫ y, g y ∂P.ν) = 0 := by
    unfold g
    rw [integral_sub (he _).1 ((he u).1.const_mul _),integral_const_mul,
      (he _).2,(he u).2,mul_zero,sub_zero]
  have hr (y) : (g y).re = ‖z y‖^2 := by
    have e : g y = z y * conj (z y) := by
      simp only [g,f,z,map_sub,map_mul]
      ring
    rw [e,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have ha : (fun y => (g y).re) =ᵐ[P.ν] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun y => by change 0 ≤ (g y).re; rw [hr]; exact sq_nonneg _) hi.re).mp
      (by rw [integral_re hi,hz]; rfl)
  filter_upwards [ha] with y hy
  change (g y).re = 0 at hy
  rw [hr,sq_eq_zero_iff,norm_eq_zero] at hy
  exact sub_eq_zero.mp hy

structure LocalFamily where
  table : ∀ σ, LevelTable w M R σ (label σ).1
  span : ∀ σ, let T := (table σ).table
    Submodule.span ℂ (insert T.v (Set.range T.W)) = ⊤
  compatible : ∀ σ, let T := (table σ).table
    ∀ v, ∀ᵐ y ∂P.ν, ‖y‖ = 1 → ∃ i, P.W σ (T.embed v) y = T.kir v 0 i
  fricke : ∀ σ, FrickeData w M R (table σ) (labelSign (label σ).2:ℂ)
  a : K
  ne : a ≠ 0
  common : ∀ σ, (fricke σ).a = a
  levels : ℕ → Subgroup D.G
  member : ∀ r g, g ∈ levels r ↔ ∃ m, levelRep w r m ∧ realizedRep w M R m = g
  opn : ∀ r, IsOpen (levels r : Set D.G)
  compact : ∀ r, IsCompact (levels r : Set D.G)
  positive : ∀ r, 0 < D.μ.real (levels r)
  finite : ∀ r σ, FiniteDimensional ℂ (invariantSpace D (levels r) σ)
  dim : ∀ r σ, Module.finrank ℂ (invariantSpace D (levels r) σ) = r+1-(label σ).1
  satake : ∀ σ, (label σ).1 = 0 →
    (table σ).table.b = (1+((table σ).table.q:ℂ)⁻¹) * (x σ:ℂ)
  special : ∀ σ, (label σ).1 = 1 →
    (table σ).table.b^2 = (((table σ).table.q:ℂ)⁻¹)^2

variable (L : LocalFamily w D ψ P h H label x)
  {U : FamilyOp D} (hu : RealizedMask w D ψ P (unitIndicator w) U)

theorem family_sample (σ : D.Ω) :
    UnitSamples w D ψ P (σ:=σ) (L.table σ).table := by
  let T := (L.table σ).table
  apply unit_samples_of_span w D ψ P T (L.span σ)
  · intro v i
    filter_upwards [L.compatible σ v] with y hy hu
    obtain ⟨j,hj⟩ := hy hu
    exact hj.trans (radial_samples D T v (by rw [L.span σ]; simp) 0 j i)
  · exact Filter.Eventually.of_forall (congrFun (H.vector σ))
  exact kirillov_smul w D ψ P σ (h σ)

include L in
theorem family_admissible (σ : D.Ω) : admissibleLabel (label σ) := by
  intro hc
  have he := spherical_sign w M R (L.table σ) (L.fricke σ) hc
  cases hs : (label σ).2
  · simp [hs,labelSign] at he
    norm_num at he
  rfl

def familyCutoff (σ : D.Ω) : CutoffData w M R (L.table σ) (x σ:ℂ) where
  U := U σ
  E := fun r => levelAverage D (L.levels r) (L.compact r) σ
  mask := unitSamplesMask w D ψ P _ (family_sample w D ψ P h H label x L σ) hu
  us := hu.symmetric σ
  es := fun r => level_symmetric D _ (L.compact r) (L.positive r) σ
  finite := by
    intro r
    change FiniteDimensional ℂ (LinearMap.range (levelAverage D _ (L.compact r) σ))
    rw [level_range D _ _ (L.positive r)]
    exact L.finite r σ
  dim := by
    intro r
    change Module.finrank ℂ (LinearMap.range (levelAverage D _ (L.compact r) σ)) = _
    rw [level_range D _ _ (L.positive r)]
    exact L.dim r σ
  fixed := by
    intro r v hv
    apply level_id D _ _ (L.positive r)
    intro g hg
    obtain ⟨m,hm,rfl⟩ := (L.member r g).mp hg
    exact hv m hm
  satake := L.satake σ
  special := L.special σ

def familyShell (σ : D.Ω) :
    ShellOperators (h σ) (label σ).1 (x σ:ℂ) (labelSign (label σ).2:ℂ) :=
  matrixShellOperators w M R (L.table σ) (L.fricke σ)
    (familyCutoff w D ψ P h H label x L hu σ) (ambient_unitary w D ψ P h H)

theorem common_fricke (r : ℕ) (σ : D.Ω) :
    frickeAction w M R (L.table σ) (L.fricke σ) r =
      pointMass D (frickeAt w M R L.a L.ne r) σ := by
  have he : frickeRep w (L.fricke σ).a (L.fricke σ).ne r = frickeRep w L.a L.ne r := by
    apply Subtype.ext
    simp only [frickeRep,L.common]
  unfold frickeAction frickeAt
  rw [he]
  rfl

def familyAverages :
    CommonAverages D label x h (familyShell w D ψ P h H label x L hu) q U where
  E := fun r => levelAverage D (L.levels r) (L.compact r)
  «K» := fun r => L.levels r
  compact := L.compact
  opn := L.opn
  level := fun _ _ _ => rfl
  W := frickeAt w M R L.a L.ne
  fricke := common_fricke w D ψ P h H label x L
  cutoff := by
    intro r σ
    change cutoffOp w M R (L.table σ) (familyCutoff w D ψ P h H label x L hu σ) r = _
    rfl
  companion := by
    intro σ
    change signedOne w M R (L.table σ) (L.fricke σ) (familyCutoff w D ψ P h H label x L hu σ) = _
    unfold signedOne
    rw [common_fricke w D ψ P h H label x L]
    rfl

theorem family_common : CommonTests D label x h (familyShell w D ψ P h H label x L hu) :=
  common_averages D label x h _ (familyAverages w D ψ P h H label x L hu) hu.common

end QuadraticTwists.Hilbert.Hecke
