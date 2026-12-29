import HilbertTTCompactSupport
import HilbertTTFixedModulus

/-! §27, v1 lines 6098–6146. Translate both exceptional support
inequalities to the absolute values of global field elements. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain WithZeroMulInt Oscillation
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped nonZeroDivisors
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "e" => FinitePlace.embedding w.maximalIdeal

theorem tt_place_bound (x : F) (A : ℤ) (r : ℕ)
    (hv : Valued.v (e x) = ttVal A) (ha : -(r:ℤ) ≤ A) :
    w x ≤ q^r := by
  rw [← FinitePlace.norm_embedding_eq]
  change ((toNNReal (absNorm_ne_zero w.maximalIdeal) (Valued.v (e x))):ℝ) ≤ _
  have h : ttVal A ≤ ttVal (-(r:ℤ)) := by
    rw [ttVal,ttVal,WithZero.coe_le_coe,Multiplicative.ofAdd_le]
    omega
  rw [hv]
  apply le_trans (NNReal.coe_le_coe.mpr
    ((toNNReal_strictMono (one_lt_absNorm_nnreal w.maximalIdeal)).monotone h))
  rw [ttVal,toNNReal_neg_apply _ WithZero.coe_ne_zero]
  simp

theorem tt_compact_bounds (C : Set (Matrix (Fin 2) (Fin 2) K)) (hc : IsCompact C)
    (hn : ∀ M ∈ C, M.det ≠ 0) (hi : ∀ M ∈ C, ∀ i j, ‖M i j‖ ≤ 1) :
    ∃ D : Finset ℕ, ∀ t : F, t ≠ 0 → t ≠ 1 →
      (∃ z a b : Kˣ, (z:K) • ttRegularMatrix (e t) (a,b) ∈ C) →
      ∃ r ∈ D, ∀ x ∈ ({t/(1-t),1+t/(1-t)} : Set F), w x ≤ q^r := by
  obtain ⟨D,hD⟩ := tt_compact_support w C hc hn hi
  refine ⟨D,?_⟩
  rintro t ht ht1 ⟨z,a,b,h⟩
  have hd := sub_ne_zero.mpr ht1.symm
  have hu := div_ne_zero ht hd
  have hw : 1+t/(1-t) ≠ 0 := by
    rw [show 1+t/(1-t) = (1-t)⁻¹ by field_simp]
    exact inv_ne_zero hd
  have hv (x : F) (hx : x ≠ 0) : ∃ A, Valued.v (e x) = ttVal A :=
    tt_layer_cover Valued.v (Units.mk0 (e x) ((map_ne_zero e).mpr hx))
  obtain ⟨A,hA⟩ := hv _ hu
  obtain ⟨B,hB⟩ := hv _ hw
  have he : e t ≠ 1 := fun hh => ht1 ((FinitePlace.embedding w.maximalIdeal).injective (hh.trans (map_one e).symm))
  obtain ⟨r,hr,_,ha,hb⟩ := hD _ A B z a b he
    (by simpa only [map_div₀,map_sub,map_one] using hA)
    (by simpa only [map_add,map_div₀,map_sub,map_one] using hB) h
  refine ⟨r,hr,?_⟩
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact tt_place_bound w _ A r hA ha
  · exact tt_place_bound w _ B r hB hb

end QuadraticTwists.Hilbert.Hecke
