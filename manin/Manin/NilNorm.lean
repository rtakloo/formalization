import Manin.NilPresentation

/-! §6. Transfer norm growth and local estimates to an arbitrary subset
of places. The archimedean summand contributes only finitely many exceptions. -/

namespace Manin

open IsDedekindDomain Filter Asymptotics
open scoped NumberField

variable {K T : Type} [Field K]

noncomputable def nilNorm [NumberField K] (v : NilPlace K T) : ℝ :=
  Sum.elim (fun w : HeightOneSpectrum (𝓞 K) => (Ideal.absNorm w.asIdeal : ℝ)) (fun _ => 1) v

variable [Fintype T]

theorem nil_eventually_of_places (P : Set (NilPlace K T)) {Q : NilPlace K T → Prop}
    (h : ∀ᶠ w in cofinite, Q (.inl w)) : ∀ᶠ v : P in cofinite, Q v.val := by
  have hf : {v : NilPlace K T | ¬ Q v}.Finite := by
    have hl := (eventually_cofinite.mp h).image (Sum.inl (β := T))
    have hr := Set.finite_range (Sum.inr (α := HeightOneSpectrum (𝓞 K)) (β := T))
    refine (hl.union hr).subset ?_
    rintro (w | t) hv
    · exact Or.inl ⟨w, hv, rfl⟩
    · exact Or.inr ⟨t, rfl⟩
  exact eventually_cofinite.mpr (hf.preimage (Subtype.val_injective (p := P)).injOn)

variable [NumberField K]

theorem nil_norm_tendsto (P : Set (NilPlace K T)) :
    Tendsto (fun v : P => nilNorm v.val) cofinite atTop := by
  refine tendsto_atTop.2 fun B =>
    nil_eventually_of_places P (Q := fun v => B ≤ nilNorm v) ?_
  have hf := Ideal.finite_setOf_absNorm_le (S := 𝓞 K) ⌊B⌋₊
  have hi : Function.Injective (fun w : HeightOneSpectrum (𝓞 K) => w.asIdeal) :=
    fun _ _ h => HeightOneSpectrum.ext h
  exact (hf.preimage hi.injOn).eventually_cofinite_nmem.mono fun _ h =>
    le_of_not_ge fun hle => h (Nat.le_floor hle)

variable {S : Finset (HeightOneSpectrum (𝓞 K))} {V : ℕ → HeightOneSpectrum (𝓞 K)}

omit [NumberField K] in
theorem nil_eventually_of_listing (hV : Function.Injective V)
    (hcov : ∀ w, w ∉ S ↔ ∃ n, V n = w) {Q : ℕ → Prop}
    (h : ∀ᶠ n in atTop, Q n) (P : Set (NilPlace K T)) :
    ∀ᶠ v : P in cofinite, ∃! n, Sum.inl (V n) = v.val ∧ Q n := by
  rw [← Nat.cofinite_eq_atTop] at h
  refine nil_eventually_of_places P (Q := fun v => ∃! n, Sum.inl (V n) = v ∧ Q n) ?_
  filter_upwards [S.finite_toSet.eventually_cofinite_nmem,
    ((eventually_cofinite.mp h).image V).eventually_cofinite_nmem] with w hw he
  obtain ⟨n, rfl⟩ := (hcov w).mp hw
  refine ⟨n, ⟨rfl, Classical.byContradiction fun hq => he ⟨n, hq, rfl⟩⟩, ?_⟩
  exact fun k hk => hV (Sum.inl.inj hk.1)

theorem nil_error_of_listing (hV : Function.Injective V)
    (hcov : ∀ w, w ∉ S ↔ ∃ n, V n = w) {a : NilPlace K T → ℝ}
    (ha : (fun n => a (.inl (V n))) =O[atTop] (fun n => (placeNorm V n)⁻¹))
    (P : Set (NilPlace K T)) :
    (fun v : P => a v.val) =O[cofinite] (fun v : P => (nilNorm v.val)⁻¹) := by
  obtain ⟨C, _, hc⟩ := ha.exists_nonneg
  refine IsBigO.of_bound C ?_
  filter_upwards [nil_eventually_of_listing hV hcov hc.bound P] with v hv
  obtain ⟨n, ⟨he, h⟩, _⟩ := hv
  rw [← he]
  exact h

end Manin
