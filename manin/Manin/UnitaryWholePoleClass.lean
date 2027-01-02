import Manin.UnitaryWholeBlockStep
import Manin.UnitaryWholePoleExceptional
import Manin.UnitaryWholeWedgeLocal

/-! Provisional A174. arXiv:2612.37749v1, §28, lines 6511–6533 and 6670–6693.
The residual frame and class representative fix the integral line and the two
exceptional entries. Each compatible insertion has its own scalar and cleared
norm. The local comparison supplies the witness data for the original slot law.
The geometric realization, leading row and good-reduction contact estimate
remain inputs. -/

namespace Manin

open Finset IsDedekindDomain Module NumberField Real
open scoped Classical Matrix

variable {F E M ι G : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [AddCommGroup M] [Module F M] [Fintype ι] [LinearOrder ι] [Group G] {t : ℕ}

/-- At the chosen place, the contact matrix takes the inverse full frame
into the integral lattice. The residual matrix recovers the inverse insertion.
The minimum is attained in one coordinate and the scalar has order `a`. -/
structure UnitaryWholePoleLocalModel (q : HeightOneSpectrum (𝓞 F))
    (e : Basis ι F (End F M)) (b : Fin t → End F M)
    (Ad : G →* (End F M)ˣ) (h : G) (w : (Fin t ↪o ι) → q.adicCompletion F)
    (v : ℤ) (H : ℝ) where
  d : ℕ
  P : ℝ
  positive : 0 < d
  entries : ∀ i j, ∃ x : 𝓞 F,
    (x : F) = (d : F) * e.repr ((Ad h).val * e i) j ∧ house (x : F) ≤ P
  separation : ((t.factorial : ℝ) * ((Fintype.card ι : ℝ) * P * H) ^ t) ^ finrank ℚ F <
    (Ideal.absNorm q.asIdeal : ℝ)
  R : Matrix (Fin t ↪o ι) (Fin t ↪o ι) (q.adicCompletion F)
  C : Matrix (Fin t ↪o ι) (Fin t ↪o ι) (q.adicCompletion F)
  residual : ∀ i j, Valued.v (R i j) ≤ 1
  α : q.adicCompletion F
  a : ℤ
  scalar : Valued.v α = ↑(Multiplicative.ofAdd (-a))
  integral : ∀ i, Valued.v ((C *ᵥ (α • w)) i) ≤ 1
  minimum : ∃ i, Valued.v ((C *ᵥ w) i) = ↑(Multiplicative.ofAdd (-v))
  insertion : ∀ i, algebraMap F (q.adicCompletion F)
    (unitaryWholeWedgeCoord e i
      (unitaryWholeWedgeRight Ad t h⁻¹ (exteriorPower.ιMulti F t b))) =
      (R *ᵥ (α • w)) i

/-- Use the actual scalar order and the norm of a nonzero cleared coordinate
of the inverse insertion. The divisibility implication follows from the local
residual action even at primes excluded by the fixed leading coefficient. -/
theorem unitary_whole_pole_local_model (q : HeightOneSpectrum (𝓞 F)) {p : ℕ}
    (hq : Ideal.absNorm q.asIdeal = p)
    (e : Basis ι F (End F M)) {b : Fin t → End F M} (hb : LinearIndependent F b)
    {H : ℝ} (hgen : ∀ i j, ∃ x : 𝓞 F, (x : F) = e.repr (b i) j ∧ house (x : F) ≤ H)
    (Ad : G →* (End F M)ˣ) (h : G) (w : (Fin t ↪o ι) → q.adicCompletion F)
    (hw : ∀ i, Valued.v (w i) ≤ 1) (v : ℤ)
    (m : UnitaryWholePoleLocalModel q e b Ad h w v H) :
    ∃ a D : ℤ, 0 ≤ a + v ∧ (1 ≤ a → (p : ℤ) ∣ D) ∧
      D ≠ 0 ∧ |D| < (p : ℤ) := by
  let A := Ad h
  let T : End F M ≃ₗ[F] End F M :=
    { LinearMap.mulLeft F A.val with
      invFun := fun x ↦ (A⁻¹).val * x
      left_inv := fun x ↦ by simp [← mul_assoc]
      right_inv := fun x ↦ by simp [← mul_assoc] }
  obtain ⟨_, _, _, j, x, hx, hn, hbound⟩ :=
    unitary_whole_wedge_cleared_house e hb hgen T m.positive m.entries
  refine ⟨m.a, Algebra.norm ℤ x, ?_, ?_, hn, ?_⟩
  · obtain ⟨i, hi⟩ := m.minimum
    have hint := m.integral i
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul, m.scalar, hi,
      ← WithZero.coe_mul, WithZero.coe_le_one] at hint
    change -m.a + -v ≤ 0 at hint
    omega
  · intro ha
    have hα : Valued.v m.α < 1 := by
      rw [m.scalar, WithZero.coe_lt_one]
      change -m.a < 0
      omega
    have hmem : x ∈ q.asIdeal := by
      apply unitary_whole_local_coordinate_mem q m.R m.residual w hw hα j (m.d ^ t) x
      have hloc := m.insertion j
      rw [unitaryWholeWedgeRight, inv_inv] at hloc
      rw [hx, map_smul, smul_eq_mul, map_mul, map_pow, map_natCast, Nat.cast_pow]
      change _ * algebraMap F (q.adicCompletion F)
        (unitaryWholeWedgeCoord e j
          (exteriorPower.map t (LinearMap.mulLeft F (Ad h).val) (exteriorPower.ιMulti F t b))) = _
      exact congrArg ((m.d : q.adicCompletion F) ^ t * ·) hloc
    rw [← hq]
    exact Ideal.absNorm_dvd_norm_of_mem hmem
  · rw [← hq]
    exact_mod_cast hbound.trans_lt m.separation

variable {W I P Z H : Type} [Group H] {K : Subgroup G}
  (s : UnitaryWholeBlockSlot W P Z K) (b : UnitaryWholeBlockData W I (ℕ × P) G)
  (l : ℕ) (past : ℕ → I → Option (ℕ × P)) (V : Set G) (red : K →* H)
  (Ad : G →* (End F M)ˣ) (e : Basis ι F (End F M)) (u : Fin t → End F M)
  (pole : Submodule F (⋀[F]^t (End F M)) → ℤ)

/-- The degree-one place and local generator are chosen together. -/
def UnitaryWholePoleLocalPlace (F : Type) [Field F] [NumberField F]
    (ι : Type) [LinearOrder ι] (t : ℕ) :=
  Σ q : HeightOneSpectrum (𝓞 F),
    {w : (Fin t ↪o ι) → q.adicCompletion F // ∀ i, Valued.v (w i) ≤ 1}

/-- For a fixed residual record and representative, all draws use the same
line, leading row and places. The contact estimate is conditional on the
two entries surviving reduction. The witness models may depend on the draw. -/
structure UnitaryWholePoleClassModel (φ : F →+* E) (B C K₀ H₀ : ℝ)
    (z : Z) (h₀ : K) (S : UnitaryWholePoleSlot P) where
  d : ℕ
  size : ℝ
  L : ℝ
  a : ℝ
  β : ℝ
  positive : 0 < d
  frame : ∀ i j, ∃ x : 𝓞 F,
    (x : F) = (d : F) * e.repr ((Ad (s.frame z * h₀)).val * e i) j ∧ house (x : F) ≤ size
  row : (Fin t ↪o ι) → 𝓞 E
  row_bound : ∀ j, house (row j : E) ≤ L
  wedge_bound : (t.factorial : ℝ) * ((Fintype.card ι : ℝ) * size * H₀) ^ t ≤ B ^ a
  leading_bound : (Fintype.card (Fin t ↪o ι) : ℝ) * L *
    ((t.factorial : ℝ) * ((Fintype.card ι : ℝ) * size * H₀) ^ t) ≤ B ^ β
  exponent : (finrank ℚ F : ℝ) * a + (finrank ℚ E : ℝ) * β ≤ C
  leading :
    let v := (d : F) ^ t • unitaryWholeWedgeRight Ad t (s.frame z * h₀)⁻¹
      (exteriorPower.ιMulti F t u)
    ∑ j, (row j : E) * φ (unitaryWholeWedgeCoord e j v) ≠ 0
  place : ℕ → UnitaryWholePoleLocalPlace F ι t
  Q : ℕ → Ideal (𝓞 E)
  norm : ∀ p ∈ S.primes, Ideal.absNorm (place p).1.asIdeal = p
  component_norm : ∀ p ∈ S.primes, Ideal.absNorm (Q p) = p
  contact : ∀ p ∈ S.primes, ∀ (j : Fin t ↪o ι) (x : 𝓞 F) (y : 𝓞 E),
    let v := (d : F) ^ t • unitaryWholeWedgeRight Ad t (s.frame z * h₀)⁻¹
      (exteriorPower.ιMulti F t u)
    (x : F) = unitaryWholeWedgeCoord e j v →
    (y : E) = ∑ i, (row i : E) * φ (unitaryWholeWedgeCoord e i v) →
    x ∉ (place p).1.asIdeal → y ∉ Q p →
    (∑ x ∈ (S.cosets p).filter (fun x ↦ -S.order < S.minimum p x), S.contact p x) ≤
      K₀ / (p : ℝ)
  witness : ∀ p ∈ S.primes, ∀ x ∈ S.cosets p, ∀ h, s.permits b l past V z (p, x) h →
    red h = red h₀ →
    let line := fun y : G ↦ (F ∙ exteriorPower.ιMulti F t u).map
      (unitaryWholeWedgeRight Ad t y⁻¹)
    line (s.frame z * h) = line (s.frame z * h₀) →
    Nonempty (UnitaryWholePoleLocalModel (place p).1 e u Ad (h : G)
      (place p).2.1 (S.minimum p x) H₀)

variable {B C K₀ H₀ : ℝ} (φ : F →+* E)

/-- Fill the residual-class interface of the whole-block step. The template
fixes the original law and the minimum on all cosets. Only its exceptional
integer is replaced, by a choice made at the residual record and representative. -/
theorem unitary_whole_pole_class_data
    (hu : LinearIndependent F u) (hB : 1 ≤ B)
    (hgen : ∀ i j, ∃ x : 𝓞 F, (x : F) = e.repr (u i) j ∧ house (x : F) ≤ H₀)
    (test : Z → K → UnitaryWholePoleSlot P)
    (law : ∀ z ∈ s.residual.records, ∀ h₀, s.insertion b l past V z h₀ →
      UnitaryWholePoleSameLaw (s.slot z) (test z h₀))
    (order : ∀ z ∈ s.residual.records, ∀ h₀, s.insertion b l past V z h₀ →
      let line := fun y : G ↦ (F ∙ exteriorPower.ιMulti F t u).map
        (unitaryWholeWedgeRight Ad t y⁻¹)
      (test z h₀).order = pole (line (s.frame z * h₀)))
    (scale : ∀ z ∈ s.residual.records, ∀ h₀, s.insertion b l past V z h₀ →
      let S := test z h₀
      (∀ p ∈ S.primes, p.Prime ∧ s.scale ≤ (p : ℝ) ∧ (p : ℝ) < 2 * s.scale) ∧
      (∀ p ∈ S.primes, S.weight p ≤ s.scale ^ (-(7 : ℝ) / 8)))
    (model : ∀ z ∈ s.residual.records, ∀ h₀, s.insertion b l past V z h₀ →
      0 < (test z h₀).order →
      Nonempty (UnitaryWholePoleClassModel s b l past V red Ad e u φ B C K₀ H₀ z h₀
        (test z h₀))) :
    let line := fun y : G ↦ (F ∙ exteriorPower.ιMulti F t u).map
      (unitaryWholeWedgeRight Ad t y⁻¹)
    Nonempty (s.PoleData b l past V red line pole B C K₀) := by
  let line := fun y : G ↦ (F ∙ exteriorPower.ιMulti F t u).map
    (unitaryWholeWedgeRight Ad t y⁻¹)
  have hex : ∀ z ∈ s.residual.records, ∀ h₀, s.insertion b l past V z h₀ →
      0 < pole (line (s.frame z * h₀)) →
      ∃ D : ℤ, D ≠ 0 ∧ log |(D : ℝ)| ≤ C * log B ∧
        ∀ p ∈ (test z h₀).primes, ¬(p : ℤ) ∣ D →
          (∑ x ∈ ((test z h₀).cosets p).filter
            (fun x ↦ -(test z h₀).order < (test z h₀).minimum p x),
            (test z h₀).contact p x) ≤ K₀ / (p : ℝ) := by
    intro z hz h₀ hh hp
    let m := Classical.choice (model z hz h₀ hh (by rw [order z hz h₀ hh]; exact hp))
    obtain ⟨_, _, _, j, x, y, D, hx, hy, _, hn, hlog, hsurvive⟩ :=
      unitary_whole_class_exceptional Ad (s.frame z) h₀ e hu (by linarith) hgen
        m.positive m.frame φ m.row m.row_bound m.wedge_bound m.leading_bound m.leading
    refine ⟨D, hn, hlog.trans (mul_le_mul_of_nonneg_right m.exponent (log_nonneg hB)), ?_⟩
    intro p hp' hd
    obtain ⟨h₁, h₂⟩ := hsurvive p hd
    exact m.contact p hp' j x y hx hy (h₁ _ (m.norm p hp')) (h₂ _ (m.component_norm p hp'))
  choose! D hD using hex
  refine ⟨⟨fun z h₀ ↦ { test z h₀ with exceptional := D z h₀ },
    fun z hz h₀ hh _ ↦ law z hz h₀ hh, fun z hz h₀ hh _ ↦ order z hz h₀ hh, ?_⟩⟩
  intro z hz h₀ hh hp
  obtain ⟨ht, hw⟩ := scale z hz h₀ hh
  obtain ⟨hn, hlog, hcontact⟩ := hD z hz h₀ hh hp
  refine ⟨ht, hw, hn, hlog, ?_, hcontact⟩
  intro p hp' x hx h hperm hr he
  let m := Classical.choice (model z hz h₀ hh (by rw [order z hz h₀ hh]; exact hp))
  exact unitary_whole_pole_local_model _ (m.norm p hp') e hu hgen Ad (h : G)
    (m.place p).2.1 (m.place p).2.2 _ (Classical.choice
      (m.witness p hp' x hx h hperm hr he))

end Manin
