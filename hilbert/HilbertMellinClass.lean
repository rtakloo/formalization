import HilbertMellinProduct

/-! §24. The diagonal map from idèle classes to the arithmetic quotient.
The inverse in leftProjection belongs to the quotient convention.
The matrix representative itself is diag(y,1). -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 200000

abbrev mellinClass (F : Type) [Field F] [NumberField F] :=
  (AdeleRing (𝓞 F) F)ˣ ⧸ (Units.map (algebraMap F (AdeleRing (𝓞 F) F)).toMonoidHom).range

variable {F K : Type} [Field F] [Field K]

def mellinUnit (a : Kˣ) : (LocalMat K)ˣ :=
  detUnit ⟨!![a.val,0;0,1],by simp [Matrix.det_fin_two,a.ne_zero]⟩

theorem mellinUnit_mul (a b : Kˣ) :
    mellinUnit (a*b) = mellinUnit a * mellinUnit b := by
  apply Units.ext
  change (!![a.val*b.val,0;0,1] : LocalMat K) = !![a.val,0;0,1] * !![b.val,0;0,1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

theorem mellinUnit_map (φ : F →+* K) (a : Fˣ) :
    mapUnits₂ φ (mellinUnit a) = mellinUnit (Units.map φ.toMonoidHom a) := by
  apply Units.ext
  rw [mapUnits₂_val]
  change φ.mapMatrix !![a.val,0;0,1] = !![φ a.val,0;0,1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply]

variable [NumberField F]
local notation "U" => AdeleRing (𝓞 F) F

def mellinFiniteUnit (w : FinitePlace F) (y : Uˣ) : (fieldAt w)ˣ :=
  Units.map (finiteAxisCoord w).toMonoidHom y

theorem mellinFinite_norm (y : Uˣ) :
    ∀ᶠ w : FinitePlace F in cofinite, ‖(mellinFiniteUnit w y).val‖ = 1 := by
  filter_upwards [eventually_cofinite.mpr (integral_cofinite (y.val,(y⁻¹).val))] with w hw
  have hu : ‖(mellinFiniteUnit w y).val‖ ≤ 1 := (completion_le w.maximalIdeal _).mpr hw.1
  have hv : ‖((mellinFiniteUnit w y)⁻¹).val‖ ≤ 1 := (completion_le w.maximalIdeal _).mpr hw.2
  apply le_antisymm hu
  apply (inv_le_one₀ (norm_pos_iff.mpr (mellinFiniteUnit w y).ne_zero)).mp
  rwa [← norm_inv,← Units.val_inv_eq_inv_val]

def mellinFinite (y : Uˣ) : FinitePGL F :=
  ⟨fun w => localClass (mellinUnit (mellinFiniteUnit w y)),by
    filter_upwards [mellinFinite_norm y] with w hw
    refine ⟨mellinUnit (mellinFiniteUnit w y),⟨?_,?_⟩,rfl⟩
    · change ∀ i j, ‖(!![(mellinFiniteUnit w y).val,0;0,1] : LocalMat (fieldAt w)) i j‖ ≤ 1
      intro i j
      fin_cases i <;> fin_cases j <;> simp [hw]
    change ‖(!![(mellinFiniteUnit w y).val,0;0,1] : LocalMat (fieldAt w)).det‖ = 1
    simp [Matrix.det_fin_two,hw]⟩

variable [IsTotallyReal F]

def mellinRealUnit (v : InfinitePlace F) (y : Uˣ) : ℝˣ :=
  Units.map (realAxisCoord v).toMonoidHom y

def mellinRepresentative (y : Uˣ) : TraceGroup F :=
  (mellinFinite y,fun v => localClass (mellinUnit (mellinRealUnit v y)))

theorem mellinRepresentative_finite (y : Uˣ) (w : FinitePlace F) :
    (mellinRepresentative y).1 w =
      shiftAt w (finiteAxisCoord w y.val) (mellinFiniteUnit w y).ne_zero := rfl

theorem mellinRepresentative_real (y : Uˣ) (v : InfinitePlace F) :
    (mellinRepresentative y).2 v =
      mellinDiag (realAxisCoord v y.val) (mellinRealUnit v y).ne_zero := rfl

theorem mellinRepresentative_mul (x y : Uˣ) :
    mellinRepresentative (x*y) = mellinRepresentative x * mellinRepresentative y := by
  apply Prod.ext
  · apply Subtype.ext
    funext w
    change localClass (mellinUnit (mellinFiniteUnit w (x*y))) =
      localClass (mellinUnit (mellinFiniteUnit w x)) * localClass (mellinUnit (mellinFiniteUnit w y))
    rw [mellinFiniteUnit,map_mul,mellinUnit_mul,map_mul]
    rfl
  funext v
  change localClass (mellinUnit (mellinRealUnit v (x*y))) =
    localClass (mellinUnit (mellinRealUnit v x)) * localClass (mellinUnit (mellinRealUnit v y))
  rw [mellinRealUnit,map_mul,mellinUnit_mul,map_mul]
  rfl

theorem mellinRepresentative_rational (a : Fˣ) :
    mellinRepresentative (Units.map (algebraMap F U).toMonoidHom a) =
      diagonalPGL F (localClass (mellinUnit a)) := by
  apply Prod.ext
  · apply Subtype.ext
    funext w
    exact congrArg localClass (mellinUnit_map (finiteEmbedding w) a).symm
  funext v
  have ha : mellinRealUnit v (Units.map (algebraMap F U).toMonoidHom a) =
      Units.map (realEmbedding v).toMonoidHom a := by
    apply Units.ext
    exact InfinitePlace.Completion.extensionEmbedding_of_isReal_coe (IsTotallyReal.isReal v) a.val
  exact (congrArg (fun b : ℝˣ => localClass (mellinUnit b)) ha).trans
    (congrArg localClass (mellinUnit_map (realEmbedding v) a).symm)

def mellinPoint (y : mellinClass F) : TraceQuotient F :=
  Quotient.lift (fun x : Uˣ => leftProjection (diagonalPGL F).range (mellinRepresentative x)) (by
    intro x z h
    have he : (x : mellinClass F) = (z : mellinClass F) := Quotient.sound h
    obtain ⟨a,ha⟩ := QuotientGroup.eq_iff_div_mem.mp he
    dsimp only
    rw [show x = Units.map (algebraMap F U).toMonoidHom a * z from
      by rw [ha,div_mul_cancel],
      mellinRepresentative_mul,mellinRepresentative_rational]
    exact leftProjection_smul (diagonalPGL F).range
      ⟨_,⟨localClass (mellinUnit a),rfl⟩⟩ (mellinRepresentative z)) y

theorem mellinPoint_mk (y : Uˣ) :
    mellinPoint (F:=F) y = leftProjection (diagonalPGL F).range (mellinRepresentative y) := rfl

end QuadraticTwists.Hilbert.Hecke
