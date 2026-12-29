import HilbertLevelOneActions

/-! §23. Matrix computation for Fricke translates. Write a = π⁻¹.
Projectively wᵣ a(aⁱ) = a(aʲ) w_c when c+i+j=r. This gives all
the required positive-index flips from the single newvector sign. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Matrix
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)

def frickeRep (a : K) (ha : a ≠ 0) (r : ℕ) : InvertibleAt w :=
  ⟨!![0,-(a^r);1,0],by simp [det_fin_two,ha]⟩

def shiftRep (a : K) (ha : a ≠ 0) (j : ℕ) : InvertibleAt w :=
  ⟨diagAt w (a^j),by simp [diagAt,det_fin_two,ha]⟩

theorem fricke_matrix (a : K) (ha : a ≠ 0) (r c i j : ℕ) (h : c+i+j = r) :
    (a^i) • ((shiftRep w a ha j).val * (frickeRep w a ha c).val) =
      (frickeRep w a ha r).val * (shiftRep w a ha i).val := by
  subst r
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp only [frickeRep,shiftRep,diagAt,Matrix.smul_apply,Matrix.mul_apply,Fin.sum_univ_two] <;>
    simp [pow_add,mul_comm,mul_left_comm,mul_assoc]

variable {τ : fieldAt w → ℂ} {d : ℕ} (M : KirillovModel (F:=F) w τ d)
  {t : LocalTests F} (R : TestRealization w M t)

def frickeAt (a : K) (ha : a ≠ 0) (r : ℕ) : M.P.G :=
  realizedRep w M R (frickeRep w a ha r)

theorem fricke_intertwines (a : K) (ha : a ≠ 0) (r c i j : ℕ) (h : c+i+j = r) :
    torusAt w M R (a^j) (pow_ne_zero _ ha) * frickeAt w M R a ha c =
      frickeAt w M R a ha r * torusAt w M R (a^i) (pow_ne_zero _ ha) := by
  unfold torusAt frickeAt realizedRep
  rw [← R.mul,← R.mul]
  apply congrArg R.e
  exact Quotient.sound (s:=scalarRel w) ⟨Units.mk0 (a^i) (pow_ne_zero _ ha),
    fricke_matrix w a ha r c i j h⟩

variable {σ : M.P.Ω} {c : ℕ} (L : LevelTable w M R σ c)

/-- The action at the conductor is the Fricke sign of the
newvector (Schmidt §3.2, Thm. 3.2.2). -/
structure FrickeData (ε : ℂ) where
  a : K
  ne : a ≠ 0
  norm : ‖a‖ = q
  sign : ε^2 = 1
  shifts : ∀ j, oldVector L.table j =
    M.P.ρ σ (torusAt w M R (a^j) (pow_ne_zero _ ne)) (oldVector L.table 0)
  eigen : M.P.ρ σ (frickeAt w M R a ne c) (oldVector L.table 0) = ε • oldVector L.table 0

variable {ε : ℂ} (B : FrickeData w M R L ε)

def frickeAction (r : ℕ) : M.P.X σ →ₗ[ℂ] M.P.X σ :=
  (M.P.ρ σ (frickeAt w M R B.a B.ne r)).toLinearEquiv.toLinearMap

theorem fricke_translate (r i j : ℕ) (h : c+i+j = r) :
    frickeAction w M R L B r (oldVector L.table i) = ε • oldVector L.table j := by
  change M.P.ρ σ (frickeAt w M R B.a B.ne r) _ = _
  rw [B.shifts i,← M.P.rep,← fricke_intertwines w M R B.a B.ne r c i j h,
    M.P.rep,B.eigen,map_smul]
  exact congrArg (ε • ·) (B.shifts j).symm

theorem normalized_flip (i j : ℕ) (h : c+i+j = 2) :
    (ε • frickeAction w M R L B 2) (oldVector L.table i) = oldVector L.table j := by
  rw [LinearMap.smul_apply,fricke_translate w M R L B 2 i j h,smul_smul,← sq,B.sign,one_smul]

theorem fricke_unitary (hu : localUnitary M.P) (x y : M.P.X σ) :
    inner (𝕜:=ℂ) ((ε • frickeAction w M R L B 2) x) ((ε • frickeAction w M R L B 2) y) =
      inner (𝕜:=ℂ) x y := by
  have he : inner (𝕜:=ℂ) (frickeAction w M R L B 2 x) (frickeAction w M R L B 2 y) =
      inner (𝕜:=ℂ) x y := hu σ _ x y
  rw [LinearMap.smul_apply,LinearMap.smul_apply,inner_smul_left,inner_smul_right,he]
  rcases sq_eq_one_iff.mp B.sign with h|h <;> simp [h]

include B in
theorem spherical_sign (hc : c = 0) : ε = 1 := by
  have hk : levelRep w c (frickeRep w B.a B.ne c) := by
    simp [hc,levelRep,frickeRep,det_fin_two]
  have hv : oldVector L.table 0 ≠ 0 := by
    intro hz
    have hzero : L.table.W 0 = 0 := L.table.embedding (hz.trans (map_zero L.table.embed).symm)
    obtain ⟨u⟩ := L.table.u
    have hv := L.table.values 0 0 u
    simp [hzero,L.table.zero] at hv
  have e := B.eigen
  unfold frickeAt at e
  rw [L.fixed _ hk] at e
  exact (smul_left_injective ℂ hv) (e.symm.trans (one_smul ℂ _).symm)

theorem matrix_level_fricke (hu : localUnitary M.P) (x : ℂ)
    (hx : c = 0 → L.table.b = (1+(L.table.q:ℂ)⁻¹) * x)
    (hb : c = 1 → L.table.b^2 = ((L.table.q:ℂ)⁻¹)^2) :
    LevelFricke L.table (ε • frickeAction w M R L B 2)
      (frickeAction w M R L B 1) x ε := by
  refine ⟨fricke_unitary w M R L B hu,normalized_flip w M R L B,hx,hb,?_,?_⟩
  · intro hc
    have he := spherical_sign w M R L B hc
    exact ⟨(fricke_translate w M R L B 1 0 1 (by omega)).trans (by rw [he,one_smul]),
      (fricke_translate w M R L B 1 1 0 (by omega)).trans (by rw [he,one_smul])⟩
  intro hc
  exact fricke_translate w M R L B 1 0 0 (by omega)

end QuadraticTwists.Hilbert.Hecke
