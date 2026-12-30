import Manin.StageActions
import Manin.CentralCosets

/-! Construct the action hypotheses of the central-series argument
from a right homogeneous space with a rational left stabilizer. -/

namespace Manin
open Topology

variable {X B G Z W H : Type*} [Group B] [Group G] [Group Z] [Group W] [Group H]
    [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace G] [TopologicalSpace Z]
    [TopologicalSpace H] {p : B → X} {T : B → X → X} {i : G →* B}
    {e : Z →* B} {j : W →* B} {q : Z →* H}

omit [TopologicalSpace X] [TopologicalSpace B] in
theorem right_action_on_chart (hp : Function.Surjective p)
    (hT : ∀ b a, T b (p a) = p (a*b)) :
    (∀ x, T 1 x = x) ∧ ∀ b a x, T b (T a x) = T (a*b) x := by
  constructor
  · intro x
    obtain ⟨a,rfl⟩ := hp x
    rw [hT,mul_one]
  · intro b a x
    obtain ⟨c,rfl⟩ := hp x
    rw [hT,hT,hT,mul_assoc]

theorem levelAction_of_chart {Level : Subgroup G → Prop}
    (hLevel : ∀ U ∈ 𝓝 (1 : G), ∃ K : Subgroup G, Level K ∧ IsCompact (K : Set G) ∧
      (K : Set G) ⊆ U)
    (hp : Function.Surjective p) (hT : ∀ b a, T b (p a) = p (a*b))
    (hc : Continuous (Function.uncurry T)) (hi : Continuous i) :
    LevelAction (fun g => T (i g)) Level := by
  obtain ⟨h1,hm⟩ := right_action_on_chart hp hT
  exact ⟨hLevel,hc.comp ((hi.comp continuous_fst).prodMk continuous_snd),
    by simpa only [map_one] using h1,fun k g x => by dsimp only; rw [hm,map_mul]⟩

omit [TopologicalSpace G] in
theorem centralAction_of_chart
    (hp : Function.Surjective p) (hT : ∀ b a, T b (p a) = p (a*b))
    (ht : Continuous (Function.uncurry T)) (he : Continuous e)
    (hq : IsQuotientMap q)
    (hn : ∀ w b, ∃ u, j w * b = b * j u)
    (hc : ∀ b z, ∃ u, b * e z = e z * b * j u)
    (hker : ∀ z t, q z = q t → ∃ r : Z, (∀ b, p (e r * b) = p b) ∧
      ∃ w : W, e z = e r * e t * j w)
    (hsep : ∀ g h : H, g ≠ h → ∃ f ∈ phaseCharacters H, f g ≠ f h) :
    CentralAction (fun g => T (i g)) (fun z => T (e z)) (fun w => T (j w)) q := by
  obtain ⟨h1,hm⟩ := right_action_on_chart hp hT
  exact ⟨fun g => right_normalizes hm hn (i g),
    ht.comp ((he.comp continuous_fst).prodMk continuous_snd),
    by simpa only [map_one] using h1,fun z t x => by dsimp only; rw [hm,map_mul],hq,
    central_coset_fiber hp hT hn hc hker,
    fun z => right_normalizes hm hn (e z),
    fun z g => central_action_commutes hm hc (i g) z,hsep⟩

end Manin
