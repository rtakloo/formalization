import Manin.UnitaryWholePole
import Manin.UnitaryWholeWedgeTransport
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.ExteriorPower.Pairing
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-! Provisional A168. arXiv:2612.37749v1, §28, lines 6663–6664, 6673–6678 and
6682–6686. Bound the ordered exterior coordinates of a generator wedge and of a
cleared image under a frame operator. The frame and generator bounds, local
divisibility, separation and pole estimates remain application inputs. -/

namespace Manin

open Module NumberField Submodule

variable {F M ι : Type*} [Field F] [NumberField F] [AddCommGroup M] [Module F M]
  [Fintype ι] [LinearOrder ι] {t : ℕ}

/-- The coordinate indexed by an increasing tuple of basis indices is the
evaluation against the corresponding exterior product of dual basis vectors. -/
noncomputable def unitaryWholeWedgeCoord (e : Basis ι F M) (a : Fin t ↪o ι) :
    Dual F (⋀[F]^t M) :=
  exteriorPower.alternatingMapToDual F M t (e.dualBasis ∘ a)

private theorem det_house (A : Matrix (Fin t) (Fin t) F) {H : ℝ}
    (hA : ∀ i j, house (A i j) ≤ H) :
    house A.det ≤ (t.factorial : ℝ) * H ^ t := by
  rw [Matrix.det_apply]
  refine (house_sum_le_sum_house _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin t), H ^ t := by
      apply Finset.sum_le_sum
      intro σ _
      rw [house, Units.smul_def, map_zsmul, ← Units.smul_def, norm_units_zsmul, map_prod]
      calc
        _ ≤ ∏ _i : Fin t, H := (Finset.norm_prod_le _ _).trans
          (Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hA (σ i) i))
        _ = H ^ t := by simp
    _ = _ := by simp [Fintype.card_perm]

/-- For independent generators at least one ordered minor is nonzero. Restrict
dual functionals to the generator span to exhibit a determinant equal to one. -/
theorem unitary_whole_wedge_coord_ne_zero (e : Basis ι F M) {b : Fin t → M}
    (hb : LinearIndependent F b) :
    ∃ a : Fin t ↪o ι, unitaryWholeWedgeCoord e a (exteriorPower.ιMulti F t b) ≠ 0 := by
  classical
  let w := exteriorPower.ιMulti F t b
  let f := (Dual.eval F _ w).compAlternatingMap (exteriorPower.alternatingMapToDual F M t)
  by_contra! hz
  have hf : f = 0 := by
    apply e.dualBasis.ext_alternating
    intro v hv
    let σ := Tuple.sort v
    let a : Fin t ↪o ι := OrderEmbedding.ofStrictMono (v ∘ σ)
      ((Tuple.monotone_sort v).strictMono_of_injective (hv.comp σ.injective))
    have ha : f ((e.dualBasis ∘ v) ∘ σ) = 0 := hz a
    rw [f.map_perm, smul_eq_iff_eq_inv_smul, smul_zero] at ha
    exact ha
  let S := span F (Set.range b)
  let c := Basis.span hb
  obtain ⟨p, hp⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  have hpb : p ∘ b = c := by
    funext i
    rw [Function.comp_apply, ← Basis.span_apply hb i]
    exact LinearMap.congr_fun hp (c i)
  let g : Fin t → Dual F M := fun i ↦ (c.dualBasis i).comp p
  have he : f g = 0 := by rw [hf]; rfl
  change exteriorPower.alternatingMapToDual F M t g (exteriorPower.ιMulti F t b) = 0 at he
  rw [exteriorPower.alternatingMapToDual_apply_ιMulti] at he
  apply (one_ne_zero (α := F)) (Eq.trans ?_ he)
  rw [← Matrix.det_one (n := Fin t)]
  congr 1
  ext i j
  change (1 : Matrix (Fin t) (Fin t) F) i j = c.dualBasis j (p (b i))
  rw [show p (b i) = c i from congrFun hpb i, Basis.dualBasis_apply_self,
    Matrix.one_apply, eq_comm]

/-- A generator wedge has integral ordered coordinates with the Leibniz bound. -/
theorem unitary_whole_wedge_house (e : Basis ι F M) (b : Fin t → M) {H : ℝ}
    (hb : ∀ i j, ∃ x : 𝓞 F, (x : F) = e.repr (b i) j ∧ house (x : F) ≤ H)
    (a : Fin t ↪o ι) :
    ∃ x : 𝓞 F, (x : F) = unitaryWholeWedgeCoord e a (exteriorPower.ιMulti F t b) ∧
      house (x : F) ≤ (t.factorial : ℝ) * H ^ t := by
  choose x hx hH using hb
  let A : Matrix (Fin t) (Fin t) (𝓞 F) := Matrix.of fun i j ↦ x i (a j)
  let φ := algebraMap (𝓞 F) F
  have he : (A.det : F) = (A.map φ).det := φ.map_det A
  refine ⟨A.det, he.trans ?_, he ▸ det_house (A.map φ) (fun i j ↦ hH i (a j))⟩
  rw [unitaryWholeWedgeCoord, exteriorPower.alternatingMapToDual_apply_ιMulti]
  congr 1
  ext i j
  exact (hx i (a j)).trans (e.dualBasis_apply (a j) (b i)).symm

/-- The absolute norm of a nonzero integral coordinate is a nonzero integer
bounded by its house to the field degree. -/
theorem unitary_whole_coordinate_norm (x : 𝓞 F) (hx : x ≠ 0) :
    Algebra.norm ℤ x ≠ 0 ∧ |(Algebra.norm ℤ x : ℝ)| ≤ house (x : F) ^ finrank ℚ F := by
  refine ⟨Algebra.norm_ne_zero_iff.mpr hx, ?_⟩
  have h := congrArg (‖·‖) (Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F))
  dsimp only at h
  rw [← Algebra.coe_norm_int, norm_prod] at h
  calc
    _ = ∏ σ : F →ₐ[ℚ] ℂ, ‖σ (x : F)‖ := by simpa using h
    _ ≤ ∏ _σ : F →ₐ[ℚ] ℂ, house (x : F) := by
      apply Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _)
      intro σ _
      exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom
    _ = _ := by simp [AlgHom.card]

/-- A common denominator for the frame matrix contributes one factor per wedge
vector. The same cleared image gives a line representative and a nonzero entry
for the norm test, with the denominator and field degree explicit. -/
theorem unitary_whole_wedge_cleared_house (e : Basis ι F M) {b : Fin t → M}
    (hb : LinearIndependent F b) {H P : ℝ}
    (hgen : ∀ i j, ∃ x : 𝓞 F, (x : F) = e.repr (b i) j ∧ house (x : F) ≤ H)
    (T : M ≃ₗ[F] M) {d : ℕ} (hd : 0 < d)
    (hT : ∀ i j, ∃ y : 𝓞 F, (y : F) = (d : F) * e.repr (T (e i)) j ∧
      house (y : F) ≤ P) :
    let w := exteriorPower.map t T.toLinearMap (exteriorPower.ιMulti F t b)
    let u := (d : F) ^ t • w
    let B := (t.factorial : ℝ) * ((Fintype.card ι : ℝ) * P * H) ^ t
    u ≠ 0 ∧ (F ∙ u) = (F ∙ w) ∧
      (∀ a : Fin t ↪o ι, ∃ x : 𝓞 F, (x : F) = unitaryWholeWedgeCoord e a u ∧
        house (x : F) ≤ B) ∧
      ∃ (a : Fin t ↪o ι) (x : 𝓞 F), (x : F) = unitaryWholeWedgeCoord e a u ∧
        Algebra.norm ℤ x ≠ 0 ∧ |(Algebra.norm ℤ x : ℝ)| ≤ B ^ finrank ℚ F := by
  dsimp only
  let c := fun i ↦ (d : F) • T (b i)
  have hc : LinearIndependent F c :=
    hb.map' ((d : F) • T.toLinearMap) (LinearMap.ker_eq_bot.mpr fun _ _ h ↦
      T.injective (smul_right_injective _ (Nat.cast_ne_zero.mpr hd.ne') h))
  have he : (d : F) ^ t • exteriorPower.map t T.toLinearMap (exteriorPower.ιMulti F t b) =
      exteriorPower.ιMulti F t c := by
    rw [exteriorPower.map_apply_ιMulti]
    symm
    simpa [c, Function.comp_def] using
      (exteriorPower.ιMulti F t).toMultilinearMap.map_smul_univ (fun _ ↦ (d : F)) (T ∘ b)
  have hcoord : ∀ i j, ∃ x : 𝓞 F, (x : F) = e.repr (c i) j ∧
      house (x : F) ≤ (Fintype.card ι : ℝ) * P * H := by
    intro i j
    choose x hx hH using hgen
    choose y hy hP using hT
    refine ⟨∑ k, y k j * x i k, ?_, ?_⟩
    · change algebraMap (𝓞 F) F _ = e.coord j (c i)
      rw [map_sum]
      unfold c
      rw [← e.sum_repr (b i), map_sum, Finset.smul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_mul]
      change (y k j : F) * (x i k : F) = _
      rw [hy, hx, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      change _ = (d : F) * (e.repr (b i) k * e.repr (T (e k)) j)
      ring
    · change house (algebraMap (𝓞 F) F _) ≤ _
      rw [map_sum]
      refine (house_sum_le_sum_house _ _).trans ?_
      calc
        _ ≤ ∑ _k : ι, P * H := by
          apply Finset.sum_le_sum
          intro k _
          rw [map_mul]
          exact (house_mul_le _ _).trans
            (mul_le_mul (hP k j) (hH i k) (house_nonneg _) ((house_nonneg _).trans (hP k j)))
        _ = _ := by simp [mul_assoc]
  refine ⟨he ▸ unitary_whole_wedge_ne_zero hc, span_singleton_smul_eq
    (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (Nat.cast_ne_zero.mpr hd.ne'))) _, ?_, ?_⟩
  · rw [he]
    exact unitary_whole_wedge_house e c hcoord
  · rw [he]
    obtain ⟨a, ha⟩ := unitary_whole_wedge_coord_ne_zero e hc
    obtain ⟨x, hx, hB⟩ := unitary_whole_wedge_house e c hcoord a
    have hn : x ≠ 0 := by
      intro h
      apply ha
      rw [← hx, h]
      exact map_zero (algebraMap (𝓞 F) F)
    obtain ⟨hD, hnorm⟩ := unitary_whole_coordinate_norm x hn
    exact ⟨a, x, hx, hD, hnorm.trans (pow_le_pow_left₀ (house_nonneg _) hB _)⟩

/-- Apply the norm test to the cleared image under the inverse insertion action.
The local model supplies membership in the degree-one prime when the scalar
order is positive. Separation bounds the norm strictly below that prime. -/
theorem unitary_whole_wedge_pole_strict (e : Basis ι F M) {b : Fin t → M}
    (hb : LinearIndependent F b) {H P : ℝ}
    (hgen : ∀ i j, ∃ x : 𝓞 F, (x : F) = e.repr (b i) j ∧ house (x : F) ≤ H)
    (T : M ≃ₗ[F] M) {d : ℕ} (hd : 0 < d)
    (hT : ∀ i j, ∃ y : 𝓞 F, (y : F) = (d : F) * e.repr (T (e i)) j ∧
      house (y : F) ≤ P)
    {k a v : ℤ} (hk : 0 < k) (hint : 0 ≤ a + v) (I : Ideal (𝓞 F))
    (hmem : 1 ≤ a → ∀ (j : Fin t ↪o ι) (x : 𝓞 F),
      (x : F) = unitaryWholeWedgeCoord e j
        ((d : F) ^ t • exteriorPower.map t T.toLinearMap (exteriorPower.ιMulti F t b)) →
      x ∈ I)
    (hsep : ((t.factorial : ℝ) * ((Fintype.card ι : ℝ) * P * H) ^ t) ^ finrank ℚ F <
      (Ideal.absNorm I : ℝ)) :
    -k < v := by
  obtain ⟨_, _, _, j, x, hx, hD, hbound⟩ :=
    unitary_whole_wedge_cleared_house e hb hgen T hd hT
  refine unitary_whole_pole_strict hk hint
    (fun ha ↦ Ideal.absNorm_dvd_norm_of_mem (hmem ha j x hx)) hD ?_
  exact_mod_cast hbound.trans_lt hsep

end Manin
