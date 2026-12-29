import HilbertHarmonicComponentEval
import HilbertHarmonicConstantNAK

/-! §30, lines 7022–7025. The upper component covers the rational
quotient once one can move an arbitrary finite component into level.
There is no sign restriction on this finite approximation. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  finitePGLHaar_isHaar
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
local notation "P" => FinitePlace ℚ
local notation "G" => TraceGroup ℚ
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL ℚ))

local notation "Q" => TraceQuotient ℚ
local notation "Γ₀" => MonoidHom.range (diagonalPGL ℚ)

def harmonicFlipRat : (LocalMat ℚ)ˣ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1,0;0,1] (by simp [Matrix.det_fin_two])
local notation "δ" => diagonalPGL ℚ (localClass harmonicFlipRat)

theorem harmonic_flip_real (j : InfinitePlace ℚ) : (δ).2 j = realClass realFlip := by
  change realClass (mapUnits₂ (realEmbedding j) harmonicFlipRat) = realClass realFlip
  apply congrArg realClass
  apply Units.ext
  rw [mapUnits₂_val]
  change (realEmbedding j).mapMatrix !![-1,0;0,1] = (!![-1,0;0,1] : RealMat)
  ext i k
  fin_cases i <;> fin_cases k <;> simp [RingHom.mapMatrix_apply]

theorem harmonic_flip_level (N : Ideal (𝓞 ℚ)) (a : FinitePGL ℚ) (ha : a ∈ KLLevelSet N) :
    (δ).1 * a ∈ KLLevelSet N := by
  intro w
  have hw := ha w
  rw [kOneImage_eq] at hw ⊢
  obtain ⟨m,hm,e⟩ := hw
  change levelRep w _ m at hm
  let M : LocalMat (fieldAt w) := !![-1,0;0,1]
  have hd : M.det = -1 := by simp [M,Matrix.det_fin_two]
  let b : InvertibleAt w := ⟨M * m.val,by
    rw [Matrix.det_mul,hd]
    exact mul_ne_zero (neg_ne_zero.mpr one_ne_zero) m.property⟩
  refine ⟨b,?_,?_⟩
  · change levelRep w _ b
    constructor
    · change ‖(M * m.val).det‖ = 1
      rw [Matrix.det_mul,hd,neg_one_mul,norm_neg]
      exact hm.1
    simpa [b,M,Matrix.mul_apply,Fin.sum_univ_two] using hm.2
  change localClass (detUnit b) = localClass (mapUnits₂ (finiteEmbedding w) harmonicFlipRat) * a w
  change localClass (detUnit m) = a w at e
  rw [← e,← map_mul]
  apply congrArg localClass
  apply Units.ext
  rw [Units.val_mul,mapUnits₂_val,detUnit_val,detUnit_val]
  change M * m.val = (finiteEmbedding w).mapMatrix !![-1,0;0,1] * m.val
  congr 1
  ext i k
  fin_cases i <;> fin_cases k <;> simp [M,RingHom.mapMatrix_apply]

theorem harmonic_component_cover (N : Ideal (𝓞 ℚ))
    (approx : ∀ a : FinitePGL ℚ, ∃ γ : LocalPGL ℚ, finiteDiagonal ℚ γ * a ∈ KLLevelSet N) :
    harmonicComponentDense N := by
  intro y
  apply subset_closure
  obtain ⟨g,rfl⟩ := leftProjection_surj Γ₀ y
  obtain ⟨γ,hγ⟩ := approx g.1
  let j := Classical.arbitrary (InfinitePlace ℚ)
  let x : G := diagonalPGL ℚ γ * g
  have eq : q x = q g := leftProjection_smul Γ₀ ⟨_,⟨γ,rfl⟩⟩ g
  obtain ⟨b,s,β,hb,hs,h⟩ := harmonic_constant_decompose j x
  have lev : b.1 ∈ KLLevelSet N := by
    change x.1 ∈ KLLevelSet N at hγ
    simpa only [h,Prod.fst_mul,mul_one] using hγ
  let t : G := harmonicRealLift s * (1,Pi.mulSingle j (realClass (klRotation β)))
  have hx : x = b * t := by
    unfold t
    rw [harmonic_real_lift_single j,← mul_assoc]; exact h
  have finish (c : G) (hc : c.2 j = 1) :
      c * t = t * (c.1,1) := by
    apply Prod.ext
    · change c.1 * (1 * 1) = (1 * 1) * c.1
      simp
    funext i
    rw [Subsingleton.elim i j]
    change c.2 j * t.2 j = t.2 j * 1
    rw [hc,one_mul,mul_one]
  refine ⟨s+Complex.I,?_,j,β,?_⟩
  · change 0 < 1+s.im at hs
    simpa [add_comm] using hs
  rw [add_sub_cancel_right,← eq,hx]
  rcases hb with hb|hb
  · exact ⟨b.1,lev,congrArg q (finish b hb)⟩
  have hd : q ((δ) * (b*t)) = q (b*t) :=
    leftProjection_smul Γ₀ ⟨_,⟨localClass harmonicFlipRat,rfl⟩⟩ (b*t)
  have hc : ((δ) * b).2 j = 1 := by
    change (δ).2 j * b.2 j = 1
    rw [harmonic_flip_real,hb,harmonic_flip_square]
  refine ⟨((δ)*b).1,harmonic_flip_level N b.1 lev,?_⟩
  rw [← hd,← mul_assoc,finish _ hc]

end QuadraticTwists.Hilbert.Hecke
