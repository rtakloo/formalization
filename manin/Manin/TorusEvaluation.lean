import Manin.TorusDetection
import Manin.TorusBrauer

/-! Lemma 8.2. Transport the evaluation diagram from the full
character group to the selected characters on the norm-one kernel. -/
namespace Manin

variable {B C D L M E : Type*} [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [AddCommGroup L] [AddCommGroup M] [AddCommGroup E]
    (j : B →+ C) (r : C →+ D) (e : C →+ L) (t : D →+ M) (u : L →+ M)
    (hjr : ∀ b, r (j b) = 0) (hs : ∀ c, t (r c) = u (e c))
    (a : u.ker ≃+ E)

noncomputable def torusEvaluation : B →+ E :=
  a.toAddMonoidHom.comp (torusDetect j r e t u hjr hs)

theorem torusEvaluation_apply (b : B) :
    torusEvaluation j r e t u hjr hs a b = a (torusDetect j r e t u hjr hs b) := rfl

variable [Fintype B] (hj : Function.Injective j) (hcard : Nat.card B = Nat.card r.ker)
    (ht : Function.Injective t)
    (hlift : ∀ (x : L) (n : ℕ), 0 < n → n • x = 0 → ∃ c, e c = x)
    (hkill : ∃ n : ℕ, 0 < n ∧ ∀ x : u.ker, n • x.val = 0)

include hj hcard ht hlift hkill in
theorem torusEvaluation_surjective :
    Function.Surjective (torusEvaluation j r e t u hjr hs a) :=
  a.surjective.comp (torusDetect_surjective j r e t u hjr hs hj hcard ht hlift hkill)

include hj hcard ht in
theorem torusEvaluation_kernel_card :
    Nat.card (torusEvaluation j r e t u hjr hs a).ker = Nat.card e.ker := by
  have he : (torusEvaluation j r e t u hjr hs a).ker = (torusDetect j r e t u hjr hs).ker := by
    apply AddSubgroup.ext
    intro b
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, torusEvaluation_apply]
    exact ⟨fun h => a.injective (h.trans (map_zero a).symm), fun h => by rw [h, map_zero]⟩
  rw [he, torusDetect_kernel_card j r e t u hjr hs hj hcard ht]

include hj hcard ht hlift hkill in
theorem torusEvaluation_sum {X G : Type*} [TopologicalSpace X]
    {ι : G → X} {ev : B → X → ℂ} {val : E → G → ℂ}
    (hd : DenseRange ι) (hc : ∀ b, IsLocallyConstant (ev b))
    (he : ∀ b g, ev b (ι g) = val (a (torusDetect j r e t u hjr hs b)) g)
    (h0 : ∀ x, ev 0 x = 1) (hadd : ∀ b c x, ev (b + c) x = ev b x * ev c x)
    {sT β : ℕ} (hsT : Nat.card e.ker = sT) (hb : Fintype.card B = β) :
    ∃ (_ : Fintype E) (f : E → X → ℂ), (∀ χ, IsLocallyConstant (f χ)) ∧
      (∀ χ g, f χ (ι g) = val χ g) ∧ ∀ x, (sT : ℂ) * (∑ χ, f χ x) =
        (brauerSet ev).indicator (fun _ => (β : ℂ)) x := by
  classical
  have hp := torusEvaluation_surjective j r e t u hjr hs a hj hcard ht hlift hkill
  have hker := torusEvaluation_kernel_card j r e t u hjr hs a hj hcard ht
  haveI : Finite E := Finite.of_surjective _ hp
  letI := Fintype.ofFinite E
  exact ⟨inferInstance, torus_brauer_sum (val := val) hp hd hc he h0 hadd (hker.trans hsT) hb⟩

end Manin
