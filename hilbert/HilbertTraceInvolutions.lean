import HilbertIntegralInvolutions
import HilbertArithmeticVolume

/-! §24. In the finite coordinates the first projective involution
can be chosen integral at every place. Hence the second one also
belongs to the restricted product. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter
variable {F : Type} [Field F] [NumberField F]

theorem finite_involutions (g : FinitePGL F) :
    ∃ t : FinitePGL F, (∀ w, t w ∈ unitAt w) ∧ t*t = 1 ∧ (t*g)*(t*g) = 1 := by
  choose a ha ht hg using fun w => integral_involutions (g w)
  exact ⟨⟨a,Eventually.of_forall ha⟩,ha,Subtype.ext (funext ht),Subtype.ext (funext hg)⟩

theorem real_involutions (g : RealPGL) : ∃ t, t*t = 1 ∧ (t*g)*(t*g) = 1 :=
  local_involutions (K:=ℝ) g

theorem trace_involutions (g : TraceGroup F) : ∃ t, t*t = 1 ∧ (t*g)*(t*g) = 1 := by
  obtain ⟨a,_,ha,hf⟩ := finite_involutions g.1
  choose b hb hr using fun j => real_involutions (g.2 j)
  exact ⟨(a,b),Prod.ext ha (funext hb),Prod.ext hf (funext hr)⟩

end QuadraticTwists.Hilbert.Hecke
