import Manin.Brauer
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Fintype.BigOperators

/-! Lemma 8.2. Descend locally constant evaluations from the finite
Brauer group to the characters, and compute the multiplicity in the
sum on the whole compactification. -/
namespace Manin
open Set

variable {B E A G : Type*} [AddCommGroup B] [AddCommGroup E]
    {p : B →+ E} {s : E → B}

noncomputable def torusFiberEquiv (p : B →+ E) (s : E → B) (hs : ∀ e, p (s e) = e) :
    B ≃ E × p.ker where
  toFun b := (p b,⟨b - s (p b),by rw [AddMonoidHom.mem_ker,map_sub,hs,sub_self]⟩)
  invFun e := e.2.val + s e.1
  left_inv b := sub_add_cancel b _
  right_inv e := by
    have he : p (e.2.val + s e.1) = e.1 := by rw [map_add,hs,e.2.property,zero_add]
    refine Prod.ext he (Subtype.ext ?_)
    change e.2.val + s e.1 - s (p (e.2.val + s e.1)) = e.2.val
    rw [he,add_sub_cancel_right]

theorem torus_character_multiplicity [Fintype B] [Fintype E]
    (hs : ∀ e, p (s e) = e) (f : E → ℂ) :
    (∑ b, f (p b)) = (Nat.card p.ker : ℂ) * ∑ e, f e := by
  classical
  letI : Fintype p.ker := Fintype.ofFinite _
  rw [Fintype.sum_equiv (torusFiberEquiv p s hs) (fun b => f (p b))
    (fun t => f t.1) (fun _ => rfl),Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,
    Finset.mul_sum]

variable [TopologicalSpace A] {ι : G → A} {ev : B → A → ℂ} {val : E → G → ℂ}

theorem torus_brauer_extension (hp : Function.Surjective p)
    (hd : DenseRange ι) (hc : ∀ b, IsLocallyConstant (ev b))
    (he : ∀ b g, ev b (ι g) = val (p b) g) :
    ∃ e : E → A → ℂ, (∀ χ, IsLocallyConstant (e χ)) ∧
      (∀ χ g, e χ (ι g) = val χ g) ∧ (∀ b, e (p b) = ev b) := by
  obtain ⟨r,hr⟩ := hp.hasRightInverse
  refine ⟨fun χ => ev (r χ),fun χ => hc _,fun χ g => ?_,fun b => ?_⟩
  · change ev (r χ) (ι g) = _
    rw [he,hr χ]
  · apply hd.equalizer (hc _).continuous (hc _).continuous
    funext g
    simp only [Function.comp_apply,he,hr (p b)]

theorem torus_brauer_sum [Fintype B] [Fintype E] (hp : Function.Surjective p)
    (hd : DenseRange ι) (hc : ∀ b, IsLocallyConstant (ev b))
    (he : ∀ b g, ev b (ι g) = val (p b) g)
    (h0 : ∀ a, ev 0 a = 1) (hadd : ∀ b c a, ev (b + c) a = ev b a * ev c a)
    {sT β : ℕ} (hs : Nat.card p.ker = sT) (hb : Fintype.card B = β) :
    ∃ e : E → A → ℂ, (∀ χ, IsLocallyConstant (e χ)) ∧ (∀ χ g, e χ (ι g) = val χ g) ∧
      ∀ a, (sT : ℂ) * (∑ χ, e χ a) = (brauerSet ev).indicator (fun _ => (β : ℂ)) a := by
  obtain ⟨e,hl,hi,hb'⟩ := torus_brauer_extension hp hd hc he
  obtain ⟨r,hr⟩ := hp.hasRightInverse
  refine ⟨e,hl,hi,fun a => ?_⟩
  rw [← hs,← torus_character_multiplicity (p := p) (s := r) hr (fun χ => e χ a),← hb]
  simp only [hb']
  exact sum_brauer_eval h0 hadd a

end Manin
