import Manin.TorusEvaluation
import Manin.TorusPullback

/-! Lemma 8.2. Apply the evaluation diagram to the circle-valued
characters of the two quotients. The maps on the two Brauer groups,
the torsion lift and the geometric kernel comparison are inputs. -/

namespace Manin

variable {B C D A R L X G : Type*} [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [Fintype B] [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
  [CommGroup R] [TopologicalSpace R] [AddCommGroup L] [TopologicalSpace L] [Module ℝ L]
  (q : R →ₜ* A) (v : A →ₜ* R) {n : ℕ} (hv : ∀ a, q (v a) = a ^ n) (hn : 0 < n)
  (ℓ : A →ₜ* Multiplicative L) (σ : Multiplicative L →ₜ* A) (hσ : ∀ z, ℓ (σ z) = z)
  (j : B →+ C) (r : C →+ D) (e : C →+ Additive (A →ₜ* Circle))
  (t : D →+ Additive (R →ₜ* Circle))
  (hjr : ∀ b, r (j b) = 0) (hs : ∀ c, t (r c) = torusPullback q (e c))
  (hj : Function.Injective j) (hcard : Nat.card B = Nat.card r.ker)
  (ht : Function.Injective t)
  (hlift : ∀ (x : Additive (A →ₜ* Circle)) (m : ℕ), 0 < m → m • x = 0 → ∃ c, e c = x)

noncomputable def torusSelected :=
  ((torusPullback q).comp (torusAddExtend ℓ σ hσ)).ker

include hv hn hjr hs hj hcard ht hlift in
theorem torus_evaluation_criterion {sT : ℕ} (hsT : Nat.card e.ker = sT) :
    ∃ p : B →+ ↥(torusSelected q ℓ σ hσ), Function.Surjective p ∧
      Nat.card p.ker = sT ∧ ∀ b, torusAddExtend ℓ σ hσ (p b).val = e (j b) := by
  let a := torusPullbackKernelEquiv q v hv hn ℓ σ hσ
  refine ⟨torusEvaluation j r e t _ hjr hs a,
    torusEvaluation_surjective j r e t _ hjr hs a hj hcard ht hlift
      ⟨n,hn,torusPullback_killed q v hv⟩,
    (torusEvaluation_kernel_card j r e t _ hjr hs a hj hcard ht).trans hsT,fun b => ?_⟩
  exact torusExtend_restrict_pullback q v hv hn ℓ σ hσ (torusDetect j r e t _ hjr hs b)

include hv hn hjr hs hj hcard ht hlift in
theorem torus_brauer_criterion [TopologicalSpace X]
    {ι : G → X} {ev : B → X → ℂ} (proj : G → A)
    (hd : DenseRange ι) (hc : ∀ b, IsLocallyConstant (ev b))
    (he : ∀ b g, ev b (ι g) = ((e (j b)).toMul (proj g) : ℂ))
    (h0 : ∀ x, ev 0 x = 1) (hadd : ∀ b c x, ev (b + c) x = ev b x * ev c x)
    {sT β : ℕ} (hsT : Nat.card e.ker = sT) (hb : Fintype.card B = β) :
    ∃ (_ : Fintype ↥(torusSelected q ℓ σ hσ)) (f : ↥(torusSelected q ℓ σ hσ) → X → ℂ),
      (∀ χ, IsLocallyConstant (f χ)) ∧
      (∀ χ g, f χ (ι g) = (torusExtend (B := Circle) ℓ σ hσ χ.val.toMul (proj g) : ℂ)) ∧
      ∀ x, (sT : ℂ) * (∑ χ, f χ x) = (brauerSet ev).indicator (fun _ => (β : ℂ)) x := by
  classical
  obtain ⟨p,hp,hk,ha⟩ :=
    torus_evaluation_criterion q v hv hn ℓ σ hσ j r e t hjr hs hj hcard ht hlift hsT
  haveI := Finite.of_surjective _ hp
  letI := Fintype.ofFinite ↥(torusSelected q ℓ σ hσ)
  refine ⟨inferInstance, torus_brauer_sum
    (val := fun (χ : ↥(torusSelected q ℓ σ hσ)) g => (torusExtend (B := Circle) ℓ σ hσ χ.val.toMul (proj g) : ℂ))
    hp hd hc (fun b g => ?_) h0 hadd hk hb⟩
  rw [he, ← ha b]
  rfl

end Manin
