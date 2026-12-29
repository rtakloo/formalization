import HilbertNewvectorTable

/-! §§23–24. For j+c ≤ r the oldvector σ(a(π⁻ʲ)) W₀ is
K₀(pʳ)-fixed. The conjugation is computed on matrix representatives.
The only fixedness input is the conductor-level newvector. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Matrix
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

def levelRep (r : ℕ) (m : InvertibleAt w) : Prop :=
  ‖m.val.det‖ = 1 ∧ ‖m.val 0 0‖ ≤ 1 ∧ ‖m.val 0 1‖ ≤ 1 ∧
  ‖m.val 1 0‖ ≤ (q^r)⁻¹ ∧ ‖m.val 1 1‖ ≤ 1

theorem diagonal_conjugates (a : K) (ha : a ≠ 0) (m : InvertibleAt w) :
    (conjugateRep w a ha m).val =
      !![m.val 0 0,a⁻¹*m.val 0 1;a*m.val 1 0,m.val 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [conjugateRep,Matrix.mul_apply,Fin.sum_univ_two] <;>
    simp [diagAt,mul_comm,mul_left_comm,mul_assoc,ha]

theorem lowered_level {r c j : ℕ} (hj : c+j ≤ r)
    (a : K) (ha : a ≠ 0) (hn : ‖a‖ = q^j)
    (m : InvertibleAt w) (h : levelRep w r m) :
    levelRep w c (conjugateRep w a ha m) := by
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hp := zero_lt_one.trans hq
  obtain ⟨hdet,h00,h01,h10,h11⟩ := h
  have hd : (conjugateRep w a ha m).val.det = m.val.det := by
    change (diagAt w a⁻¹ * m.val * diagAt w a).det = _
    rw [det_mul,det_mul,show (diagAt w a⁻¹).det = a⁻¹ by simp [diagAt,det_fin_two],
      show (diagAt w a).det = a by simp [diagAt,det_fin_two],mul_comm a⁻¹,
      mul_assoc,inv_mul_cancel₀ ha,mul_one]
  unfold levelRep
  rw [hd,diagonal_conjugates]
  refine ⟨hdet,h00,?_,?_,h11⟩
  · change ‖a⁻¹*m.val 0 1‖ ≤ 1
    rw [norm_mul,norm_inv,hn,inv_mul_le_iff₀ (pow_pos hp j),mul_one]
    exact h01.trans (one_le_pow₀ hq.le)
  change ‖a*m.val 1 0‖ ≤ (q^c)⁻¹
  rw [norm_mul,hn]
  refine (mul_le_mul_of_nonneg_left h10 (pow_pos hp j).le).trans ?_
  rw [← div_eq_mul_inv,div_le_iff₀ (pow_pos hp r),inv_mul_eq_div,
    le_div_iff₀ (pow_pos hp c),mul_comm,← pow_add]
  exact pow_le_pow_right₀ hq.le hj

variable {τ : fieldAt w → ℂ} {d : ℕ} (M : KirillovModel (F:=F) w τ d)
  {t : LocalTests F} (R : TestRealization w M t)

def realizedRep (m : InvertibleAt w) := R.e (projAt w m)

theorem torus_intertwines (a : K) (ha : a ≠ 0) (m : InvertibleAt w) :
    realizedRep w M R m * torusAt w M R a ha =
      torusAt w M R a ha * realizedRep w M R (conjugateRep w a ha m) := by
  unfold realizedRep torusAt
  rw [← R.mul,← R.mul]
  apply congrArg R.e
  apply congrArg (projAt w)
  apply Subtype.ext
  change m.val * diagAt w a = diagAt w a * (diagAt w a⁻¹ * m.val * diagAt w a)
  have h : diagAt w a * diagAt w a⁻¹ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagAt,Matrix.mul_apply,Fin.sum_univ_two,ha]
  rw [← mul_assoc,← mul_assoc,h,one_mul]

theorem oldvector_level (σ : M.P.Ω) {r c j : ℕ} (hj : c+j ≤ r)
    (a : K) (ha : a ≠ 0) (hn : ‖a‖ = q^j)
    (v : M.P.X σ) (hf : ∀ m, levelRep w c m → M.P.ρ σ (realizedRep w M R m) v = v)
    (m : InvertibleAt w) (hm : levelRep w r m) :
    M.P.ρ σ (realizedRep w M R m) (M.P.ρ σ (torusAt w M R a ha) v) =
      M.P.ρ σ (torusAt w M R a ha) v := by
  rw [← M.P.rep,torus_intertwines,M.P.rep,hf _ (lowered_level w hj a ha hn m hm)]

/-- Newvector data at σ. The translating element has absolute value
qʲ, as does π⁻ʲ; the input fixes W₀ at level c, with no assumption
that h₀ is fixed. -/
structure LevelTable (σ : M.P.Ω) (c : ℕ) where
  table : NewvectorTable (M.P.X σ) (M.P.h σ) c
  residue : table.q = q
  translate : ∀ j, ∃ (a : K) (ha : a ≠ 0), ‖a‖ = q^j ∧
    oldVector table j = M.P.ρ σ (torusAt w M R a ha) (oldVector table 0)
  fixed : ∀ m, levelRep w c m →
    M.P.ρ σ (realizedRep w M R m) (oldVector table 0) = oldVector table 0

theorem table_fixed (σ : M.P.Ω) {c r : ℕ} (T : LevelTable w M R σ c)
    (hc : c ≤ r) (hr : 2 ≤ r) (m : InvertibleAt w) (hm : levelRep w r m) :
    M.P.ρ σ (realizedRep w M R m) (M.P.h σ) = M.P.h σ := by
  apply shell_fixed T.table (M.P.ρ σ (realizedRep w M R m)).toLinearEquiv.toLinearMap r hr hc
  intro j hj
  obtain ⟨a,ha,hn,he⟩ := T.translate j
  rw [he]
  exact oldvector_level w M R σ hj a ha hn _ T.fixed m hm

theorem level_biinvariant (hu : localUnitary M.P) (r : ℕ) (hr : 2 ≤ r)
    (hc : ∀ σ, M.P.A σ ≠ 0 → ∃ c ≤ r, Nonempty (LevelTable w M R σ c))
    (a b : InvertibleAt w) (ha : levelRep w r a) (hb : levelRep w r b) (g : M.P.G) :
    M.P.f (realizedRep w M R a * g * realizedRep w M R b) = M.P.f g := by
  have hf (m : InvertibleAt w) (hm : levelRep w r m) (σ) (hs : M.P.A σ ≠ 0) :
      M.P.ρ σ (realizedRep w M R m) (M.P.h σ) = M.P.h σ := by
    obtain ⟨c,hc',⟨T⟩⟩ := hc σ hs
    exact table_fixed w M R σ T hc' hr m hm
  exact local_biinvariant M.P hu _ _ _ (hf a ha) (hf b hb)

end QuadraticTwists.Hilbert.Hecke
