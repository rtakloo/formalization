import Manin.PadicPoint
import Manin.PadicParameters

/-! Lemma 6.3. Obtain the abstract shell hypotheses from actual p-adic
coordinates and the single character with kernel the integer ring. -/
namespace Manin
open MeasureTheory

variable {p m : ℕ} [Fact p.Prime] {D : Type*} [MeasurableSpace D]
    {μ : Measure D} {U : Set D} {f : D → ℚ_[p]} {θ : AddChar ℚ_[p] ℂ}

theorem shell_point_of_padic (hm : 0 < m)
    {ψ : AddChar (ZMod p) ℂ} {Ψ : AddChar (ZMod (p ^ m)) ℂ}
    (hψ : ∀ a : ℤ_[p], ψ (PadicInt.toZMod a) = θ ((a : ℚ_[p]) / p))
    (hΨ : ∀ a : ℤ_[p], Ψ (PadicInt.toZModPow m a) = θ ((a : ℚ_[p]) / (p : ℚ_[p]) ^ m))
    (h : PadicPoint μ f m U) :
    ShellPoint μ f θ (PadicInt.subring p).toAddSubgroup m
      (ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p)) (p : ZMod (p ^ m)) ψ Ψ U := by
  obtain ⟨w,b,a,ha,hb,hf,hmeas,hvol,hs⟩ := h
  refine ⟨fun x => padicResidue (w x),a,ha,hmeas,?_,padic_leading_coset hm hb hf,?_,?_⟩
  · simpa only [← Nat.card_eq_fintype_card] using hvol
  · intro he x hx
    rw [hf x hx,show (p : ℚ_[p]) ^ m = p from he ▸ pow_one _,← hψ,
      padic_leading_residue,hb x hx,he,pow_one]
  · intro hlarge
    let W : D → (ZMod (p ^ m))ˣ := fun x =>
      Units.map (PadicInt.toZModPow m).toMonoidHom (w x)
    refine ⟨W,fun x => PadicInt.toZModPow m (b x),?_,?_,?_,?_⟩
    · exact fun x _ => padic_reduce_level hm (w x : ℤ_[p])
    · exact fun x hx => (padic_reduce_level hm (b x)).trans (hb x hx)
    · intro x hx
      rw [hf x hx,← hΨ,padicLeading,map_mul,map_pow]
      rfl
    · intro t
      obtain ⟨s,hm',hs'⟩ := hs hlarge t
      refine ⟨s,hm',?_⟩
      intro x hx hr
      obtain ⟨hx',hw,hb'⟩ := hs' x hx hr
      refine ⟨hx',?_,hb'⟩
      change PadicInt.toZModPow m (w (s x) : ℤ_[p]) = _
      rw [hw]
      exact padicDigitShift_mod_pow hlarge (w x)

end Manin
