import HilbertHarmonicProjectivePlace

/-! §23, 5199–5206. Choose representatives on the punctured line without
assuming local constancy in any neighborhood of the origin. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology TopologicalSpace
open scoped Classical ComplexConjugate
attribute [local instance] localMeas localBorel localProper hHaar
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 90000
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
variable (D : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
local notation "ν" => D.P.ν
variable (hz : D.P.ν {0} = 0)

def harmonicPuncturedRep (f : K → ℂ) (x : K) : ℂ :=
  if x = 0 then 0 else ttCanonical w D f x

include hz in
theorem harmonic_punctured_ae (f : K → ℂ) : harmonicPuncturedRep w D f =ᵐ[ν] f := by
  have hn : ∀ᵐ x ∂ν, x ≠ 0 := ae_iff.mpr (by simpa using hz)
  filter_upwards [hn,tt_canonical_ae w D f] with x hx he
  exact (if_neg hx).trans he

theorem harmonic_punctured_eq (f g : K → ℂ) (he : f =ᵐ[ν] g)
    (hg : IsLocallyConstant (fun y : Kˣ => g y.val)) (t : Kˣ) :
    harmonicPuncturedRep w D f t.val = g t.val := by
  have hn : ∀ᶠ x in 𝓝 t.val, g x = g t.val := by
    rw [← (IsOpenUnits.isOpenEmbedding_unitsVal (M:=K)).map_nhds_eq,Filter.eventually_map]
    exact (IsLocallyConstant.iff_eventually_eq _).mp hg t
  obtain ⟨U,hs,ho,hu⟩ := mem_nhds_iff.mp hn
  rw [harmonicPuncturedRep,if_neg t.ne_zero]
  refine tt_germ_value w D f _ _ ⟨t.ne_zero,U,ho,hu,?_⟩
  filter_upwards [he] with x hx
  exact fun h => hx.trans (hs h)

theorem harmonic_punctured_unique (f g : K → ℂ) (he : f =ᵐ[ν] g)
    (hg : IsLocallyConstant (fun y : Kˣ => g y.val)) (h0 : g 0 = 0) :
    harmonicPuncturedRep w D f = g := by
  funext x
  by_cases hx : x = 0
  · simp [hx,harmonicPuncturedRep,h0]
  exact harmonic_punctured_eq w D f g he hg (Units.mk0 x hx)

def harmonicGermAction (zero : ν {0} = 0) : KirillovAction w D.D D.ψ :=
  { D.P with
    W := fun i z => harmonicPuncturedRep w D (D.P.W i z)
    product := by
      intro i a b
      refine (D.P.product i a b).congr ?_
      filter_upwards [harmonic_punctured_ae w D zero (D.P.W i a),
        harmonic_punctured_ae w D zero (D.P.W i b)] with x hx hy
      rw [hx,hy]
    iso := by
      intro i a b
      rw [D.P.iso]
      apply integral_congr_ae
      filter_upwards [harmonic_punctured_ae w D zero (D.P.W i a),
        harmonic_punctured_ae w D zero (D.P.W i b)] with x hx hy
      rw [hx,hy]
    action := by
      intro i y b
      filter_upwards [harmonic_punctured_ae w D zero (D.P.W i (D.D.ρ i (D.P.N y) b)),
        harmonic_punctured_ae w D zero (D.P.W i b),D.P.action i y b] with x hx hy h
      rw [hx,hy,h] }

theorem harmonic_punctured_shell (i : D.D.Ω) :
    (harmonicGermAction w D hz).W i (D.h i) = unitIndicator w := by
  apply harmonic_punctured_unique
  · exact EventuallyEq.of_eq (D.H.vector i)
  · exact (tt_unit_indicator_lc w).comp_continuous Units.continuous_val
  · simp [unitIndicator,unitShell]

def harmonicGermPlace (zero : ν {0} = 0) :
    TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w) :=
  { D with
    P := harmonicGermAction w D zero
    H := { D.H with
      vector := harmonic_punctured_shell w D zero
      action := by
        intro i b y
        rw [harmonic_punctured_shell]
        apply congrFun (harmonic_punctured_unique w D (D.P.W i (D.D.ρ i (D.P.N b)⁻¹ (D.h i)))
          (fun z => D.ψ (-b*z) * unitIndicator w z) _ _ _)
        · exact Eventually.of_forall fun z => by rw [D.H.action,D.H.vector]
        · exact ((tt_character_lc w D).comp_continuous (continuous_const.mul Units.continuous_val)).mul
            ((tt_unit_indicator_lc w).comp_continuous Units.continuous_val)
        · simp [unitIndicator,unitShell] }
    dilate := by
      intro i y hy z
      rw [harmonic_punctured_shell]
      apply congrFun (harmonic_punctured_unique w D (D.P.W i (D.D.ρ i
        (D.H.e (projAt w (deltaShiftRep w y hy)))⁻¹ (D.h i)))
        (fun t => unitIndicator w (t/y)) _ _ _)
      · exact Eventually.of_forall fun t => (D.dilate i y hy t).trans (congrFun (D.H.vector i) _)
      · exact (tt_unit_indicator_lc w).comp_continuous (Units.continuous_val.div_const y)
      · simp [unitIndicator,unitShell] }

variable (i : D.D.Ω)
local notation "r" => D.D.ρ i
local notation "h₀" => D.h i
local notation "W" => D.P.W i
local notation "J" => harmonicGermPlace w D hz

theorem harmonic_punctured_raw
    (smooth : ∀ g, ∃ f : K → ℂ, W (r g h₀) =ᵐ[ν] f ∧
      IsLocallyConstant (fun t : Kˣ => f t.val)) (g : D.D.G) :
    IsLocallyConstant (fun t : Kˣ => (J).P.W i ((J).D.ρ i g ((J).h i)) t.val) := by
  obtain ⟨f,he,hf⟩ := smooth g
  rw [show (fun t : Kˣ => (J).P.W i ((J).D.ρ i g ((J).h i)) t.val) = (fun t : Kˣ => f t.val) from
    funext (harmonic_punctured_eq w D _ f he hf)]
  exact hf


theorem harmonic_germ_zero (v : D.D.X i) : (J).P.W i v 0 = 0 :=
  if_pos rfl

theorem harmonic_germ_unipotent (v : D.D.X i) (b : K)
    (smooth : ∃ f : K → ℂ, W v =ᵐ[ν] f ∧ IsLocallyConstant (fun t : Kˣ => f t.val)) :
    (J).P.W i (r (D.P.N b) v) = fun x => D.ψ (x*b) * (J).P.W i v x := by
  obtain ⟨f,he,hf⟩ := smooth
  apply harmonic_punctured_unique
  · filter_upwards [D.P.action i b v,harmonic_punctured_ae w D hz (W v)] with x hx hv
    exact hx.trans (congrArg (D.ψ (x*b) * ·) hv.symm)
  · apply ((tt_character_lc w D).comp_continuous
      (Units.continuous_val.mul continuous_const)).mul
    change IsLocallyConstant (fun t : Kˣ => harmonicPuncturedRep w D (W v) t.val)
    rw [funext (harmonic_punctured_eq w D _ f he hf)]
    exact hf
  · rw [harmonic_germ_zero,mul_zero]

theorem harmonic_germ_torus (v u : D.D.X i) (b : Kˣ)
    (smooth : ∃ f : K → ℂ, W v =ᵐ[ν] f ∧ IsLocallyConstant (fun t : Kˣ => f t.val))
    (scale : ∀ᵐ x ∂ν, W u x = W v (b.val*x)) :
    (J).P.W i u = fun x => (J).P.W i v (b.val*x) := by
  obtain ⟨f,he,hf⟩ := smooth
  apply harmonic_punctured_unique
  · filter_upwards [scale,(D.H.inv b.val b.ne_zero).quasiMeasurePreserving.ae
      (harmonic_punctured_ae w D hz (W v))] with x hx hv
    exact hx.trans hv.symm
  · have hl : IsLocallyConstant (fun t : Kˣ => harmonicPuncturedRep w D (W v) t.val) := by
      rw [funext (harmonic_punctured_eq w D _ f he hf)]
      exact hf
    exact hl.comp_continuous (continuous_const.mul continuous_id)
  · rw [mul_zero,harmonic_germ_zero]

end QuadraticTwists.Hilbert.Hecke
