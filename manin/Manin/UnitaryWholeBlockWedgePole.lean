import Manin.UnitaryWholeBlockApplication
import Manin.UnitaryWholeBlockUniform

/-! Provisional A181. arXiv:2612.37749v1, §28, lines 6653–6693.
The full representative fixes the exceptional integer for the original slot law.
At each compatible insertion a fixed multiplier clears the inverse insertion
wedge away from the selected place. The smaller cap bounds its house and is
separated from the lower endpoint of the successor slot. -/

namespace Manin

open Finset IsDedekindDomain Module NumberField Real
open scoped Classical Matrix

variable {F E M ι G : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [AddCommGroup M] [Module F M] [Fintype ι] [LinearOrder ι] [Group G] {t : ℕ}

/-- At the selected place the contact minimum is attained and the residual
frame recovers the inverse insertion. The clearing multiplier and house
bound are fixed before choosing a draw. -/
structure UnitaryWholeWedgePoleLocal (q : HeightOneSpectrum (𝓞 F))
    (e : Basis ι F (End F M)) (u : Fin t → End F M)
    (Ad : G →* (End F M)ˣ) (h : G) (w : (Fin t ↪o ι) → q.adicCompletion F)
    (v : ℤ) (d₀ : ℕ) (X c : ℝ) where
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
      (unitaryWholeWedgeRight Ad t h⁻¹ (exteriorPower.ιMulti F t u))) =
      (R *ᵥ (α • w)) i
  away : ∀ i, ∀ r : HeightOneSpectrum (𝓞 F), r ≠ q →
    r.valuation F ((d₀ : F) * unitaryWholeWedgeCoord e i
      (unitaryWholeWedgeRight Ad t h⁻¹ (exteriorPower.ιMulti F t u))) ≤ 1
  house_bound : ∀ i, house ((d₀ : F) * unitaryWholeWedgeCoord e i
    (unitaryWholeWedgeRight Ad t h⁻¹ (exteriorPower.ιMulti F t u))) ≤ X ^ c

variable {W I P Z H : Type} [Group H] {K : Subgroup G}
  (s : UnitaryWholeBlockSlot W P Z K) (b : UnitaryWholeBlockData W I (ℕ × P) G)
  (l : ℕ) (past : ℕ → I → Option (ℕ × P)) (V : Set G) (red : K →* H)
  (Ad : G →* (End F M)ˣ) (e : Basis ι F (End F M)) (u : Fin t → End F M)
  (pole : Submodule F (⋀[F]^t (End F M)) → ℤ)

/-- The full representative, leading row and places are common to a class.
The local comparison may vary with the draw, with the same multiplier and
earlier cap throughout.

For the application, the primitive vector `(place p).2.1` must span the
transported line of `s.frame z * h₀` over the completion at `(place p).1`.
The value `S.minimum p x` must be the minimum order of the coordinates of
that vector after applying the contact matrix for `x`. This identification
is needed on every coset, including those with no compatible insertion.
The field `witness` supplies the local comparison only for compatible draws. -/
structure UnitaryWholeWedgePoleClassModel (φ : F →+* E) (B C K₀ H₀ : ℝ)
    (z : Z) (h₀ : K) (S : UnitaryWholePoleSlot P) (d₀ : ℕ) (X c : ℝ) where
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
  primitive : ∀ p ∈ S.primes, ∃ i, Valued.v ((place p).2.1 i) = 1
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
    Nonempty (UnitaryWholeWedgePoleLocal (place p).1 e u Ad (h : G)
      (place p).2.1 (S.minimum p x) d₀ X c)

variable {B C K₀ H₀ : ℝ} (φ : F →+* E)

/-- Use the full representative for the exceptional integer and the inverse
insertion wedge for the local norm test. The successor slot separates the
cleared coordinate from every prime in its support. -/
theorem unitary_whole_wedge_pole_class_data
    {d₀ : ℕ} {X c sep : ℝ} (hd : 0 < d₀) (hX : 1 < X)
    (hexp : c * (finrank ℚ F : ℝ) < sep) (hgap : X ^ sep ≤ s.scale)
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
      Nonempty (UnitaryWholeWedgePoleClassModel s b l past V red Ad e u φ B C K₀ H₀ z h₀
        (test z h₀) d₀ X c)) :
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
    intro p hp' havoid
    obtain ⟨h₁, h₂⟩ := hsurvive p havoid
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
  let w := Classical.choice (m.witness p hp' x hx h hperm hr he)
  exact unitary_whole_inverse_insertion_norm _ (ht p hp').1 (m.norm p hp') e hu Ad (h : G)
    d₀ hd w.R w.C w.residual (m.place p).2.1 (m.place p).2.2 w.α w.a _ w.scalar
    w.integral w.minimum w.insertion w.away hX (rpow_nonneg (zero_lt_one.trans hX).le c)
    w.house_bound le_rfl hexp (hgap.trans (ht p hp').2.1)

end Manin
