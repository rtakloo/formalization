import Manin.PlaceHaar
import Mathlib.RingTheory.AdicCompletion.Basic

/-! Lemma 6.2. The completed integer ring is adically complete at
its maximal ideal, as required to lift smooth residue points. -/
namespace Manin
open IsDedekindDomain IsLocalRing Set
open scoped NumberField

theorem compact_principal_precomplete {O : Type*} [CommRing O] [TopologicalSpace O]
    [IsTopologicalRing O] [CompactSpace O] [T2Space O] (π : O) :
    IsPrecomplete (Ideal.span {π}) O where
  prec' a ha := by
    simp only [SModEq.sub_mem, Algebra.id.smul_eq_mul, Ideal.mul_top,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha ⊢
    let t (n : ℕ) : Set O := {x | π ^ n ∣ a n - x}
    have hs (n : ℕ) : t (n + 1) ⊆ t n := by
      intro x hx
      change π ^ n ∣ a n - x
      rw [← sub_add_sub_cancel (a n) (a (n + 1))]
      exact dvd_add (ha (Nat.le_succ n)) (dvd_trans (pow_dvd_pow π (Nat.le_succ n)) hx)
    have hn (n : ℕ) : (t n).Nonempty :=
      ⟨a n, by change π ^ n ∣ a n - a n; rw [sub_self]; exact dvd_zero _⟩
    have hc (n : ℕ) : IsCompact (t n) := by
      have he : t n = range (fun x => a n - π ^ n * x) := by
        ext x
        exact ⟨fun ⟨b,hb⟩ => ⟨b, by dsimp only; rw [← hb, sub_sub_cancel]⟩,
          fun ⟨b,hb⟩ => ⟨b, by rw [← hb, sub_sub_cancel]⟩⟩
      rw [he]
      exact isCompact_range (continuous_const.sub (continuous_const.mul continuous_id))
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      t hs hn (hc 0) (fun n => (hc n).isClosed)
    exact ⟨x,mem_iInter.mp hx⟩

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem place_adic_complete :
    IsAdicComplete (maximalIdeal (v.adicCompletionIntegers K)) (v.adicCompletionIntegers K) := by
  haveI := place_integer_compact v
  obtain ⟨π,_,hk⟩ := place_uniformizer v
  rw [ker_residue] at hk
  have hπ : ‖(v.adicCompletionIntegers K).subtype π‖ < 1 := by
    rw [Valued.toNormedField.norm_lt_one_iff]
    apply (Valuation.mem_maximalIdeal_iff (v.adicCompletion K) Valued.v).mp
    change π ∈ maximalIdeal (v.adicCompletionIntegers K)
    rw [hk, Ideal.mem_span_singleton]
  rw [hk]
  refine { toIsPrecomplete := compact_principal_precomplete π, haus' := ?_ }
  intro x hx
  simp only [SModEq.sub_mem, Algebra.id.smul_eq_mul, Ideal.mul_top, sub_zero,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
  let i := (v.adicCompletionIntegers K).subtype
  apply Classical.byContradiction
  intro hn
  have hn' : i x ≠ 0 := fun h => hn (Subtype.ext h)
  obtain ⟨n,hlt⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hn') hπ
  obtain ⟨b,hb⟩ := hx n
  have h1 : ‖i b‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.mpr b.property
  apply (not_le.mpr hlt)
  rw [hb, map_mul, map_pow, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) h1

end Manin
