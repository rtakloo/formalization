import HilbertCompactCover
import HilbertTTShellMass

/-! §27, v1 lines 6098–6146. For a compact set of integral invertible
representatives (in particular primitive ones), the nonzero determinant
norm spheres form an open cover. Keep the actual scalar representative. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain WithZeroMulInt
open NumberField.RingOfIntegers.HeightOneSpectrum
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "O" => w.maximalIdeal.adicCompletionIntegers F
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

theorem tt_compact_det (C : Set M₂) (hc : IsCompact C)
    (hn : ∀ M ∈ C, M.det ≠ 0) (hi : ∀ M ∈ C, ∀ i j, ‖M i j‖ ≤ 1) :
    ∃ D : Finset ℕ, ∀ M ∈ C, ∃ r ∈ D, ttLocalTest Valued.v r M := by
  have hq : 0 < q := by exact_mod_cast zero_lt_one.trans (one_lt_absNorm w.maximalIdeal)
  have hd : Continuous (fun M : M₂ => M.det) := by
    simp only [Matrix.det_fin_two]
    fun_prop
  let U := fun r : ℕ => (fun M : M₂ => M.det) ⁻¹' Metric.sphere 0 (q^(-(r:ℝ)))
  have ho (r : ℕ) : IsOpen (U r) :=
    (IsUltrametricDist.isOpen_sphere _ (Real.rpow_pos_of_pos hq _).ne').preimage hd
  have hh (M : M₂) (h : M ∈ C) (i j : Fin 2) : M i j ∈ O :=
    (completion_le _ _).mp (hi M h i j)
  have hu : C ⊆ ⋃ r, U r := by
    intro M h
    have hm : M.det ∈ O := by
      rw [Matrix.det_fin_two]
      exact sub_mem (mul_mem (hh M h 0 0) (hh M h 1 1)) (mul_mem (hh M h 0 1) (hh M h 1 0))
    obtain ⟨r,hr⟩ := integral_order w M.det ((completion_le _ _).mpr hm) (hn M h)
    exact Set.mem_iUnion.mpr ⟨r, by simpa [U,Metric.mem_sphere,dist_zero_right] using hr⟩
  obtain ⟨D,hD⟩ := hc.elim_finite_subcover U ho hu
  refine ⟨D,?_⟩
  intro M h
  obtain ⟨r,hr,hM⟩ := Set.mem_iUnion₂.mp (hD h)
  refine ⟨r,hr,?_,hh M h⟩
  have he : ‖M.det‖ = q^(-(r:ℝ)) := by simpa [U,Metric.mem_sphere,dist_zero_right] using hM
  obtain ⟨p,hp⟩ := completion_generator w.maximalIdeal
  have hv : Valued.v M.det = Valued.v (algebraMap O K (p^r)) := by
    apply (toNNReal_strictMono (one_lt_absNorm_nnreal w.maximalIdeal)).injective
    exact NNReal.coe_injective (he.trans (completion_power w.maximalIdeal p hp r).symm)
  rw [hv,map_pow,map_pow,show algebraMap O K p = (p:K) from rfl,hp,← WithZero.coe_pow,
    show Multiplicative.ofAdd (-1:ℤ)^r = Multiplicative.ofAdd (-(r:ℤ)) by
      apply Multiplicative.toAdd.injective; simp]
  rfl

theorem tt_compact_support (C : Set M₂) (hc : IsCompact C)
    (hn : ∀ M ∈ C, M.det ≠ 0) (hi : ∀ M ∈ C, ∀ i j, ‖M i j‖ ≤ 1) :
    ∃ D : Finset ℕ, ∀ (t : K) (A B : ℤ) (z a b : Kˣ), t ≠ 1 →
      Valued.v (t/(1-t)) = ttVal A → Valued.v (1+t/(1-t)) = ttVal B →
      (z:K) • ttRegularMatrix t (a,b) ∈ C →
      ∃ r ∈ D, ttLocalTest Valued.v r ((z:K) • ttRegularMatrix t (a,b)) ∧
        -(r:ℤ) ≤ A ∧ -(r:ℤ) ≤ B := by
  obtain ⟨D,hD⟩ := tt_compact_det w C hc hn hi
  refine ⟨D,?_⟩
  intro t A B z a b ht hu hw h
  obtain ⟨r,hr,hm⟩ := hD _ h
  obtain ⟨l,hl⟩ := tt_layer_cover Valued.v z
  obtain ⟨i,ha⟩ := tt_layer_cover Valued.v a
  obtain ⟨j,hb⟩ := tt_layer_cover Valued.v b
  have hs := (tt_local_support Valued.v ht hu hw r l i j z a b hl ha hb).mp hm
  exact ⟨r,hr,hm,by omega,by omega⟩

end QuadraticTwists.Hilbert.Hecke
