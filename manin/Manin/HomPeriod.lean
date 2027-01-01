import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! §13, equations (shift) and (period). Fixing the orbit point and
the character coordinates leaves precisely the left translates by the
logarithm kernel. A change of lift acts on the kernel quotient on the
right. The invariant measure and its normalization are external data. -/

namespace Manin
open MeasureTheory
open scoped ENNReal

variable {G H Y A : Type*} [Group G] [Group H] [AddCommGroup A] (ι : H →* G)

/-- The fiber of the orbit map follows from the stabilizer condition. -/
theorem hom_orbit_fiber (act : Y → G → Y) (z : Y)
    (hone : ∀ y, act y 1 = y) (hmul : ∀ y g k, act (act y g) k = act y (g * k))
    (hstab : ∀ k, act z k = z ↔ ∃ h, ι h = k) (g g' : G) :
    act z g' = act z g ↔ ∃ h, ι h * g = g' := by
  constructor
  · intro he
    have h : act z (g' * g⁻¹) = z := by
      rw [← hmul,he,hmul,mul_inv_cancel,hone]
    obtain ⟨k,hk⟩ := (hstab _).mp h
    exact ⟨k,by rw [hk,inv_mul_cancel_right]⟩
  · rintro ⟨h,rfl⟩
    rw [← hmul,(hstab _).mpr ⟨h,rfl⟩]

variable (L : H →* Multiplicative A) {y : G → Y} {a : G → A}
    (hy : ∀ g g', y g' = y g ↔ ∃ h, ι h * g = g')
    (hs : ∀ h g, a (ι h * g) = a g - (L h).toAdd)

include hy hs in
theorem hom_fiber_iff (g g' : G) :
    y g' = y g ∧ a g' = a g ↔ ∃ k : L.ker, ι k.val * g = g' := by
  constructor
  · rintro ⟨he,ha⟩
    obtain ⟨h,rfl⟩ := (hy g g').mp he
    rw [hs,sub_eq_self,toAdd_eq_zero] at ha
    exact ⟨⟨h,ha⟩,rfl⟩
  · rintro ⟨k,rfl⟩
    refine ⟨(hy g _).mpr ⟨k.val,rfl⟩,?_⟩
    rw [hs,show L k.val = 1 from k.property,toAdd_one,sub_zero]

include hy hs in
theorem hom_has_lift (hY : Function.Surjective y) (hL : Function.Surjective L)
    (u : Y) (b : A) : ∃ g, y g = u ∧ a g = b := by
  obtain ⟨g,rfl⟩ := hY u
  obtain ⟨h,hh⟩ := hL (Multiplicative.ofAdd (a g - b))
  refine ⟨ι h * g,(hy g _).mpr ⟨h,rfl⟩,?_⟩
  rw [hs,hh,toAdd_ofAdd,sub_sub_cancel]

variable {Q Z : Type*} {q : L.ker → Q}

/-- Descent of the test to the quotient by the rational stabilizer.
The relation in Mathlib's right cosets is h' h⁻¹ ∈ Γ. -/
theorem hom_period_descends (Γ : Subgroup L.ker) (Ψ : G → Z)
    (hq : ∀ h h', q h = q h' → h' * h⁻¹ ∈ Γ)
    (hΨ : ∀ γ ∈ Γ, ∀ g, Ψ (ι γ.val * g) = Ψ g) :
    ∀ h h', q h = q h' → ∀ g, Ψ (ι h.val * g) = Ψ (ι h'.val * g) := by
  intro h h' he g
  have ht := hΨ (h' * h⁻¹) (hq h h' he) (ι h.val * g)
  rw [← mul_assoc,← map_mul] at ht
  change Ψ (ι ((h' * h⁻¹) * h).val * g) = _ at ht
  rw [inv_mul_cancel_right] at ht
  exact ht.symm

theorem hom_period_coset (Γ : Subgroup L.ker) (Ψ : G → Z)
    (hΨ : ∀ γ ∈ Γ, ∀ g, Ψ (ι γ.val * g) = Ψ g) :
    ∀ h h' : L.ker, Quotient.mk (QuotientGroup.rightRel Γ) h =
      Quotient.mk (QuotientGroup.rightRel Γ) h' →
      ∀ g, Ψ (ι h.val * g) = Ψ (ι h'.val * g) :=
  hom_period_descends ι L (q := Quotient.mk (QuotientGroup.rightRel Γ)) Γ Ψ
    (fun _ _ he => QuotientGroup.rightRel_apply.mp (Quotient.exact he)) hΨ

variable [MeasurableSpace Q] {s s' : Q → L.ker} {T : L.ker → Q ≃ᵐ Q}
    (hs₁ : Function.RightInverse s q) (hs₂ : Function.RightInverse s' q)
    (hT : ∀ h k, T k (q h) = q (h * k)) {g g' : G}

include hs₁ hs₂ hT in
theorem hom_period_translate {Ψ : G → Z}
    (hΨ : ∀ h h', q h = q h' → ∀ g, Ψ (ι h.val * g) = Ψ (ι h'.val * g))
    (k : L.ker) (hk : ι k.val * g = g') :
    (fun t => Ψ (ι (s' t).val * g')) =
      (fun t => Ψ (ι (s t).val * g)) ∘ T k := by
  funext t
  have he : q (s' t * k) = q (s (T k t)) := by
    rw [← hT,hs₂ t,hs₁ (T k t)]
  rw [Function.comp_apply,← hk,← mul_assoc,← map_mul]
  exact hΨ (s' t * k) (s (T k t)) he g

noncomputable def homPeriod (π : Measure Q) (s : Q → L.ker) (Ψ : G → ℝ) (g : G) : ℝ :=
  ∫ t, Ψ (ι (s t).val * g) ∂π

noncomputable def homLPeriod (π : Measure Q) (s : Q → L.ker) (Ψ : G → ℝ≥0∞) (g : G) : ℝ≥0∞ :=
  ∫⁻ t, Ψ (ι (s t).val * g) ∂π

variable {π : Measure Q} (hπ : ∀ k, MeasurePreserving (T k) π π)
    (hg : y g' = y g) (ha : a g' = a g)

include hy hs hs₁ hs₂ hT hπ hg ha

theorem hom_period_eq {Ψ : G → ℝ}
    (hΨ : ∀ h h', q h = q h' → ∀ g, Ψ (ι h.val * g) = Ψ (ι h'.val * g)) :
    homPeriod ι L π s' Ψ g' = homPeriod ι L π s Ψ g := by
  obtain ⟨k,hk⟩ := (hom_fiber_iff ι L hy hs g g').mp ⟨hg,ha⟩
  unfold homPeriod
  rw [hom_period_translate ι L hs₁ hs₂ hT hΨ k hk]
  exact (hπ k).integral_comp' (fun t => Ψ (ι (s t).val * g))

theorem hom_lperiod_eq {Ψ : G → ℝ≥0∞}
    (hΨ : ∀ h h', q h = q h' → ∀ g, Ψ (ι h.val * g) = Ψ (ι h'.val * g)) :
    homLPeriod ι L π s' Ψ g' = homLPeriod ι L π s Ψ g := by
  obtain ⟨k,hk⟩ := (hom_fiber_iff ι L hy hs g g').mp ⟨hg,ha⟩
  unfold homLPeriod
  rw [hom_period_translate ι L hs₁ hs₂ hT hΨ k hk]
  exact (hπ k).lintegral_comp_emb (T k).measurableEmbedding (fun t => Ψ (ι (s t).val * g))

theorem hom_period_integrable_iff {Ψ : G → ℝ}
    (hΨ : ∀ h h', q h = q h' → ∀ g, Ψ (ι h.val * g) = Ψ (ι h'.val * g)) :
    Integrable (fun t => Ψ (ι (s' t).val * g')) π ↔
      Integrable (fun t => Ψ (ι (s t).val * g)) π := by
  obtain ⟨k,hk⟩ := (hom_fiber_iff ι L hy hs g g').mp ⟨hg,ha⟩
  rw [hom_period_translate ι L hs₁ hs₂ hT hΨ k hk]
  exact (hπ k).integrable_comp_emb (T k).measurableEmbedding

end Manin
