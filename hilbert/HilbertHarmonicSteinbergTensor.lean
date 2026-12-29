import HilbertHarmonicSteinbergCells
import HilbertHarmonicIndexedVanishing

/-! §30, lines 7031–7035. At conductor one the spherical average
vanishes in the local representation before evaluation of the tensor.
The Fricke representative is the rational one at the selected prime. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
variable (w : FinitePlace ℚ) {τ : fieldAt w → ℂ} {d : ℕ}
  (L : TracePlace w τ d) (D : MixedFamily w L) (σ : L.D.Ω)
local notation "R" => (fun g => L.D.ρ σ (originalEquiv w L g))
local notation "G" => LocalPGL (fieldAt w)
local notation "Q" => TraceQuotient ℚ
local notation "Λ" => MonoidHom.range (diagonalPGL ℚ)

theorem harmonic_steinberg_local_sum (p : ℕ) (hp : p.Prime)
    (hw : harmonicRatNorm w = p) (hc : (D.label σ).1 = 1) :
    (oldVector (D.family.table σ).table 0 : L.D.X σ) + ∑ j ∈ Finset.range p, R (harmonicSteinbergCell w j) (oldVector (D.family.table σ).table 0) = 0 := by
  have fix (k : G) (hk : k ∈ kOneImage w 1) : R k (oldVector (D.family.table σ).table 0) = (oldVector (D.family.table σ).table 0) := by
    rw [kOneImage_eq] at hk
    obtain ⟨m,hm,rfl⟩ := hk
    change levelRep w 1 m at hm
    rw [← hc] at hm
    exact (D.family.table σ).fixed m hm
  let S := ∑ i : Option (Fin p), R (harmonicCellRep w i) (oldVector (D.family.table σ).table 0)
  let V := invariantSpace L.D (D.family.levels 0) σ
  have hs : S ∈ V := by
    apply (kOne_fixed_iff w L D.family 0 σ S).mpr
    rw [kOneImage_zero]
    intro g hg
    obtain ⟨π,hπ⟩ := harmonic_cell_permutation w p hp hw g hg
    unfold S
    rw [map_sum]
    apply Fintype.sum_equiv π
    intro i
    obtain ⟨k,hk,he⟩ := hπ i
    rw [← L.D.rep,← map_mul,he,map_mul,L.D.rep,fix k hk]
  have hz : S = 0 := by
    letI := D.family.finite 0 σ
    have dim : Module.finrank ℂ V = 1-(D.label σ).1 := D.family.dim 0 σ
    apply Classical.byContradiction
    intro hnz
    have pos : 0 < Module.finrank ℂ V :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨S,hs⟩,fun e => hnz (congrArg Subtype.val e)⟩
    omega
  have one : R 1 (oldVector (D.family.table σ).table 0) = (oldVector (D.family.table σ).table 0) := by
    apply (R 1).injective
    rw [← L.D.rep,← map_mul,one_mul]
  rw [← Fin.sum_univ_eq_sum_range]
  simpa only [S,Fintype.sum_option,harmonicCellRep,one] using hz

theorem harmonic_steinberg_local_fricke (p : ℕ) (hp : p.Prime)
    (hw : harmonicRatNorm w = p) (hc : (D.label σ).1 = 1) :
    R (harmonicSteinbergW w p hp) (oldVector (D.family.table σ).table 0) = (labelSign (D.label σ).2:ℂ) • (oldVector (D.family.table σ).table 0) := by
  let B := D.family.fricke σ
  let y : fieldAt w := (p:fieldAt w) * B.a ^ (D.label σ).1
  have hy : ‖y‖ = 1 := by
    have hq : (harmonicRatNorm w:ℝ) ≠ 0 := by exact_mod_cast (harmonic_rat_prime w).ne_zero
    unfold y
    rw [norm_mul,← hw,harmonic_local_generator,norm_pow,B.norm,hc,pow_one]
    exact inv_mul_cancel₀ hq
  have hn := norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)
  let k := deltaShiftRep w y hn
  have hk : levelRep w (D.label σ).1 k := by
    simp [levelRep,k,deltaShiftRep,diagAt,Matrix.det_fin_two,hy]
  let b := frickeRep w B.a B.ne (D.label σ).1
  let f := frickeRep w (p:fieldAt w)⁻¹ (inv_ne_zero (harmonic_axis_nonzero w p hp.pos)) 1
  have eq : projAt w f =
      projAt w ⟨b.val*k.val,by rw [Matrix.det_mul]; exact mul_ne_zero b.property k.property⟩ := by
    apply Quotient.sound (s:=scalarRel w)
    refine ⟨Units.mk0 y hn,?_⟩
    have ne := harmonic_axis_nonzero w p hp.pos
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [f,k,b,frickeRep,deltaShiftRep,diagAt,Matrix.smul_apply,
        Matrix.mul_apply,Fin.sum_univ_two,y,ne]
    field_simp
  have fixed : L.D.ρ σ (L.H.e (projAt w k)) (oldVector (D.family.table σ).table 0) = (oldVector (D.family.table σ).table 0) := (D.family.table σ).fixed k hk
  change L.D.ρ σ (L.H.e (projAt w f)) (oldVector (D.family.table σ).table 0) = _
  rw [eq,L.H.mul,L.D.rep,fixed]
  exact B.eigen

/-- Varying the selected tensor slot gives a linear functional at every
quotient point. Equivariance is needed only on the chosen new vector. -/
theorem harmonic_steinberg_tensor (p : ℕ) (hp : p.Prime)
    (hw : harmonicRatNorm w = p) (hc : (D.label σ).1 = 1)
    (N : Ideal (𝓞 ℚ)) (φ : Q → ℂ) (T : Q → L.D.X σ →ₗ[ℂ] ℂ)
    (lev : ∀ a ∈ KLLevelSet N, ∀ y, φ (quotientRight Λ (a,1) y) = φ y)
    (eval : ∀ x, T x (oldVector (D.family.table σ).table 0) = φ x)
    (act : ∀ (x : Q) (g : G), φ (quotientRight Λ (ttFiniteInsert w g,1) x) = T x (R g (oldVector (D.family.table σ).table 0))) :
    harmonicSteinbergData p hp N φ (labelSign (D.label σ).2:ℂ) := by
  have he : harmonicRatPlace p = w := by rw [← hw,harmonic_rat_inverse]
  refine ⟨lev,fun x => ?_,fun x => ?_⟩
  · have h := congrArg (T x) (harmonic_steinberg_local_sum w L D σ p hp hw hc)
    rw [map_add,map_sum,map_zero,eval] at h
    rw [he]
    simp_rw [act]
    exact h
  · rw [he,act,harmonic_steinberg_local_fricke w L D σ p hp hw hc,map_smul,eval,smul_eq_mul]

theorem harmonic_steinberg_twisted_tensor (b : L.D.Ω) (p : ℕ) (hp : p.Prime)
    (hw : harmonicRatNorm w = p) (hc : (D.label σ).1 = 1)
    (ψ : fieldAt w →*₀ ℂ) (hs : ∀ x ≠ 0, ψ x ^ 2 = 1)
    (hu : ∀ x, ‖x‖ = 1 → ψ x = 1)
    (U : L.D.X σ ≃ₗᵢ[ℂ] L.D.X b)
    (inter : ∀ m z, L.D.ρ b (L.H.e (projAt w m)) (U z) =
      ψ m.val.det • U (L.D.ρ σ (L.H.e (projAt w m)) z))
    (N : Ideal (𝓞 ℚ)) (φ : Q → ℂ) (T : Q → L.D.X b →ₗ[ℂ] ℂ)
    (lev : ∀ a ∈ KLLevelSet N, ∀ y, φ (quotientRight Λ (a,1) y) = φ y)
    (eval : ∀ x, T x (oldVector (D.family.table b).table 0) = φ x)
    (act : ∀ (x : Q) (g : G), φ (quotientRight Λ (ttFiniteInsert w g,1) x) =
      T x (L.D.ρ b (originalEquiv w L g) (oldVector (D.family.table b).table 0))) :
    harmonicSteinbergData p hp N φ (ψ D.family.a * (labelSign (D.label σ).2:ℂ)) := by
  obtain ⟨hb,he⟩ := harmonic_unramified_profile w L D σ b ψ hs hu
    (harmonic_local_twist_witness w L D σ b ψ U inter)
  rw [hc,pow_one] at he
  rw [← he]
  exact harmonic_steinberg_tensor w L D b p hp hw (hb.trans hc) N φ T lev eval act

end QuadraticTwists.Hilbert.Hecke
