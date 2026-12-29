import HilbertRightRegular
import HilbertArithmeticVolume

/-! §24. The unitary right action on the arithmetic quotient at the
specified product Haar scales. The product's right invariance is
explicit here, separate from the left Haar structure. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable trace_product_haar

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 900000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    (μ : Measure (FinitePGL F)) (ν : InfinitePlace F → Measure RealPGL)
    [μ.IsHaarMeasure] [∀ j, (ν j).IsHaarMeasure]
    [(μ.prod (Measure.pi ν)).IsMulRightInvariant]
local notation "Λ" => MonoidHom.range (diagonalPGL F)
local notation "q" => leftProjection Λ
local notation "Ω" => traceVolume μ ν
local notation "H" => Lp ℂ 2 Ω

def traceRight (g : TraceGroup F) : H ≃ₗᵢ[ℂ] H :=
  rightRegular Λ (μ.prod (Measure.pi ν)) g

theorem traceRight_one (v : H) : traceRight μ ν 1 v = v :=
  rightRegular_one Λ (μ.prod (Measure.pi ν)) v

theorem traceRight_mul (g h : TraceGroup F) (v : H) :
    traceRight μ ν (g*h) v = traceRight μ ν g (traceRight μ ν h v) :=
  rightRegular_mul Λ (μ.prod (Measure.pi ν)) g h v

theorem traceRight_ae (g : TraceGroup F) (v : H) :
    ∀ᵐ y ∂Ω, traceRight μ ν g v y = v (quotientRight Λ g y) :=
  rightRegular_ae Λ (μ.prod (Measure.pi ν)) g v

theorem traceRight_lift (g : TraceGroup F) (v : H) :
    ∀ᵐ x ∂(μ.prod (Measure.pi ν)).restrict (leftDomain Λ),
      traceRight μ ν g v (q x) = v (q (x*g)) :=
  rightRegular_lift Λ (μ.prod (Measure.pi ν)) g v

theorem traceRight_continuous (v : H) :
    Continuous (fun g => traceRight μ ν g v) :=
  rightRegular_continuous Λ (μ.prod (Measure.pi ν)) v

end QuadraticTwists.Hilbert.Hecke
