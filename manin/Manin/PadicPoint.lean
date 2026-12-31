import Manin.PadicCoset
import Manin.PadicShift
import Manin.ShellData

/-! Lemma 6.3. The local phase is the value of the regular numerator
divided by the mth power of p times the normal unit. -/
namespace Manin
open MeasureTheory

variable {p m : ℕ} [Fact p.Prime] {D : Type*} [MeasurableSpace D]
    {μ : Measure D} {U : Set D} {f : D → ℚ_[p]}

noncomputable def padicResidue (w : ℤ_[p]ˣ) : (ZMod p)ˣ :=
  Units.map PadicInt.toZMod.toMonoidHom w

noncomputable def padicLeading (m : ℕ) (w : ℤ_[p]ˣ) (b : ℤ_[p]) : ℤ_[p] :=
  b * (↑w⁻¹ : ℤ_[p]) ^ m

theorem padic_leading_residue (m : ℕ) (w : ℤ_[p]ˣ) (b : ℤ_[p]) :
    PadicInt.toZMod (padicLeading m w b) =
      PadicInt.toZMod b * (padicResidue w : ZMod p)⁻¹ ^ m :=
  padic_toZMod_mul_inv_pow b w m

omit [MeasurableSpace D] in
theorem padic_leading_coset (hm : 0 < m) {w : D → ℤ_[p]ˣ} {b : D → ℤ_[p]} {a : ZMod p}
    (hb : ∀ x ∈ U, PadicInt.toZMod (b x) = a)
    (hf : ∀ x ∈ U, f x = (padicLeading m (w x) (b x) : ℚ_[p]) / (p : ℚ_[p]) ^ m)
    (u : ℚ_[p]) :
    ∃ r : ZMod p, ∀ x, f x - u ∈ (PadicInt.subring p).toAddSubgroup → x ∈ U →
      a * (((padicResidue (w x))⁻¹ : (ZMod p)ˣ) : ZMod p) ^ m = r := by
  by_cases h : ∃ y ∈ U, f y - u ∈ (PadicInt.subring p).toAddSubgroup
  · obtain ⟨y,hy,hy'⟩ := h
    refine ⟨PadicInt.toZMod (padicLeading m (w y) (b y)), ?_⟩
    intro x hx' hx
    have he := (PadicInt.subring p).toAddSubgroup.sub_mem hx' hy'
    rw [sub_sub_sub_cancel_right,hf x hx,hf y hy] at he
    have hc := padic_coset_toZMod hm (a := padicLeading m (w x) (b x))
      (b := padicLeading m (w y) (b y)) he
    rw [padic_leading_residue,hb x hx] at hc
    rw [Units.val_inv_eq_inv_val]
    exact hc
  · exact ⟨0,fun x hx' hx => (h ⟨x,hx,hx'⟩).elim⟩

theorem padic_reduce_level (hm : 0 < m) (a : ℤ_[p]) :
    ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p) (PadicInt.toZModPow m a) =
      PadicInt.toZMod a := by
  obtain ⟨n,hn⟩ := ZMod.intCast_surjective (PadicInt.toZModPow m a)
  have he : (n : ℤ_[p]) - a ∈ RingHom.ker (PadicInt.toZModPow m) := by
    rw [RingHom.mem_ker,map_sub,map_intCast,hn,sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at he
  rw [← hn,map_intCast,← map_intCast (PadicInt.toZMod : ℤ_[p] →+* ZMod p) n,← sub_eq_zero,← map_sub,
    ← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]
  exact (dvd_pow_self _ hm.ne').trans he

def PadicPoint (μ : Measure D) (f : D → ℚ_[p]) (m : ℕ) (U : Set D) : Prop :=
  ∃ (w : D → ℤ_[p]ˣ) (b : D → ℤ_[p]) (a : ZMod p), a ≠ 0 ∧
    (∀ x ∈ U, PadicInt.toZMod (b x) = a) ∧
    (∀ x ∈ U, f x = (padicLeading m (w x) (b x) : ℚ_[p]) / (p : ℚ_[p]) ^ m) ∧
    (∀ t, MeasurableSet {x ∈ U | padicResidue (w x) = t}) ∧
    (∀ t, μ.real {x ∈ U | padicResidue (w x) = t} = μ.real U / Fintype.card (ZMod p)ˣ) ∧
    ∀ hm : 1 < m, ∀ t, ∃ s : D → D,
      MeasurePreserving s (μ.restrict {x ∈ U | padicResidue (w x) = t})
        (μ.restrict {x ∈ U | padicResidue (w x) = t}) ∧
      ∀ x ∈ U, padicResidue (w x) = t → s x ∈ U ∧ w (s x) = padicDigitShift p hm (w x) ∧
        PadicInt.toZModPow m (b (s x)) = PadicInt.toZModPow m (b x)

end Manin
