import HilbertProjectiveMap
import HilbertFiniteRestricted
import HilbertRealQuotient

/-! §§24–25, Hexagon v1 lines 5495–5501. The diagonal of the rational
projective group in the finite restricted product times all real factors.
Countability and injectivity are distinct from discreteness. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter
variable {F : Type} [Field F] [NumberField F]

def finiteEmbedding (w : FinitePlace F) : F →+* fieldAt w :=
  FinitePlace.embedding w.maximalIdeal

theorem finite_entry_integral (x : F) :
    ∀ᶠ w : FinitePlace F in cofinite, ‖finiteEmbedding w x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have h : ∀ᶠ w : FinitePlace F in cofinite, w x = 1 :=
    eventually_cofinite.mpr (FinitePlace.mulSupport_finite hx)
  exact h.mono fun w hw => ((FinitePlace.norm_embedding_eq w x).trans hw).le

theorem integral_diagonal (a : (LocalMat F)ˣ) :
    ∀ᶠ w : FinitePlace F in cofinite, mapUnits₂ (finiteEmbedding w) a ∈ integralUnits (fieldAt w) := by
  have hm : ∀ᶠ w : FinitePlace F in cofinite, ∀ i j, ‖finiteEmbedding w (a.val i j)‖ ≤ 1 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => finite_entry_integral _
  have hd : ∀ᶠ w : FinitePlace F in cofinite, w a.val.det = 1 :=
    eventually_cofinite.mpr (FinitePlace.mulSupport_finite (local_det_ne a))
  filter_upwards [hm,hd] with w hw he
  refine ⟨hw,?_⟩
  rw [mapUnits₂_val, ← RingHom.map_det]
  exact (FinitePlace.norm_embedding_eq w _).trans he

theorem restricted_diagonal (x : LocalPGL F) :
    ∀ᶠ w : FinitePlace F in cofinite, pglMap (finiteEmbedding w) x ∈ unitAt w := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  exact (integral_diagonal a).mono fun w hw => ⟨_,hw,rfl⟩

def finiteDiagonal (F : Type) [Field F] [NumberField F] : LocalPGL F →* FinitePGL F where
  toFun x := ⟨fun w => pglMap (finiteEmbedding w) x, restricted_diagonal x⟩
  map_one' := Subtype.ext (funext fun w => map_one (pglMap (finiteEmbedding w)))
  map_mul' x y := Subtype.ext (funext fun w => map_mul (pglMap (finiteEmbedding w)) x y)

theorem finite_diagonal_eval (x : LocalPGL F) (w : FinitePlace F) :
    finiteDiagonal F x w = pglMap (finiteEmbedding w) x := rfl

variable [IsTotallyReal F]

def realEmbedding (v : InfinitePlace F) : F →+* ℝ :=
  InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal v)

def realDiagonalPGL (F : Type) [Field F] [NumberField F] [IsTotallyReal F] :
    LocalPGL F →* (InfinitePlace F → RealPGL) where
  toFun x v := pglMap (realEmbedding v) x
  map_one' := funext fun v => map_one (pglMap (realEmbedding v))
  map_mul' x y := funext fun v => map_mul (pglMap (realEmbedding v)) x y

def diagonalPGL (F : Type) [Field F] [NumberField F] [IsTotallyReal F] :
    LocalPGL F →* FinitePGL F × (InfinitePlace F → RealPGL) :=
  (finiteDiagonal F).prod (realDiagonalPGL F)

theorem diagonal_injective (F : Type) [Field F] [NumberField F] [IsTotallyReal F] :
    Function.Injective (diagonalPGL F) := by
  intro x y h
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace F))
  exact pglMap_injective (realEmbedding v) (congrFun (congrArg Prod.snd h) v)

theorem diagonal_countable (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
    [Countable F] : Countable (diagonalPGL F).range := by
  letI := rational_countable F
  exact (Set.countable_range (diagonalPGL F)).to_subtype

/-- Reindex a geometric sum over the discrete subgroup by the
manuscript's rational scalar classes, independently of any lifts. -/
def diagonalEquiv (F : Type) [Field F] [NumberField F] [IsTotallyReal F] :
    RationalPGL F ≃ (diagonalPGL F).range :=
  (rationalEquiv F).trans (Equiv.ofInjective (diagonalPGL F) (diagonal_injective F))

theorem diagonal_equiv_val (x : RationalPGL F) :
    (diagonalEquiv F x).val = diagonalPGL F (rationalEquiv F x) := rfl

end QuadraticTwists.Hilbert.Hecke
