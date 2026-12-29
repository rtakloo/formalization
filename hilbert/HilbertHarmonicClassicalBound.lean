import HilbertHarmonicModularDomain
import HilbertHarmonicAreaTests
import HilbertHarmonicSlashDecay

/-! §22, v1 lines 5090–5093. A pointwise finite strip cover gives the
global weight-normalized bound needed for lifting a classical cusp form. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Matrix
open scoped Classical
local notation "Forms" => ({z : ℂ // 0 < Complex.im z} → ℂ)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℤ
local notation "extU" => harmonicUpperExtension
set_option maxHeartbeats 2500000

/-- A finite list of right coset representatives, with repetitions of
cosets allowed. Agreement of the bottom rows modulo N suffices. -/
theorem harmonic_classical_reps (N : ℕ) (hN : N ≠ 0) :
    ∃ T : Finset Mat, (∀ A ∈ T, A.det = 1) ∧
      ∀ G : Mat, G.det = 1 → ∃ A ∈ T, ∃ B : Mat,
        B.det = 1 ∧ (N:ℤ) ∣ B 1 0 ∧ G = B * A := by
  letI : NeZero N := ⟨hN⟩
  let row₀ : Mat → ZMod N × ZMod N := fun A => (A 1 0,A 1 1)
  let I := {r : ZMod N × ZMod N // ∃ A : Mat, A.det = 1 ∧ row₀ A = r}
  have lift (r : I) : ∃ A : Mat, A.det = 1 ∧ row₀ A = r.val := r.property
  choose R hd hr using lift
  refine ⟨Finset.univ.image R,?_,?_⟩
  · intro A hA
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hA
    exact hd r
  intro G hg
  let r : I := ⟨row₀ G,G,hg,rfl⟩
  let A := R r
  have ha : A.det = 1 := hd r
  have rows : row₀ G = row₀ A := (hr r).symm
  have hc : (G 1 0 : ZMod N) = A 1 0 := congrArg Prod.fst rows
  have hv : (G 1 1 : ZMod N) = A 1 1 := congrArg Prod.snd rows
  refine ⟨A,Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩,G * adjugate A,?_,?_,?_⟩
  · rw [det_mul,hg,det_adjugate,ha,one_pow,one_mul]
  · have entry : (G * adjugate A) 1 0 = G 1 0 * A 1 1 - G 1 1 * A 1 0 := by
      rw [Matrix.mul_apply,Fin.sum_univ_two,adjugate_fin_two]
      simp [sub_eq_add_neg]
    rw [entry,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,
      Int.cast_mul,hc,hv,mul_comm,sub_self]
  rw [Matrix.mul_assoc,adjugate_mul,ha,one_smul,Matrix.mul_one]

/-- This covers every point, including the modular domain boundary.
It does not discard a null set in the fundamental domain argument. -/
theorem harmonic_classical_strip_cover (N : ℕ) (hN : N ≠ 0) :
    ∃ T : Finset Mat, (∀ A ∈ T, A.det = 1) ∧
      ∀ z : ℂ, 0 < z.im → ∃ A ∈ T, ∃ w ∈ harmonicHeightStrip (1/2) 1,
        ∃ B : Mat, B.det = 1 ∧ (N:ℤ) ∣ B 1 0 ∧
          z = harmonicGammaMap B (harmonicGammaMap A w) := by
  obtain ⟨T,det,reps⟩ := harmonic_classical_reps N hN
  refine ⟨T,det,?_⟩
  intro z hz
  obtain ⟨γ,hγ⟩ := harmonic_modular_cover z hz
  obtain ⟨M,dm,_,act⟩ := γ.property
  have inside : harmonicGammaMap M z ∈ harmonicModularDomain := by
    rw [← act]
    exact hγ
  have invdet : (adjugate M).det = 1 := by rw [det_adjugate,dm,one_pow]
  obtain ⟨A,hA,B,db,level,eq⟩ := reps _ invdet
  refine ⟨A,hA,_,harmonic_modular_strip inside,B,db,level,?_⟩
  rw [← harmonic_gamma_mul B A (det A hA),← eq]
  exact ((harmonic_gamma_inverse M dm).1 z).symm

/-- Bound the Petersson square by combining the exponential slash
estimates on finitely many strips with exact invariance at level N. -/
theorem harmonic_classical_petersson_bound {N n : ℕ} {f : Forms}
    (hN : N ≠ 0) (hf : f ∈ harmonicCuspSubspace N n) :
    ∃ C : ℝ, ∀ z : ℂ, 0 < z.im →
      ‖harmonicPetersson (n+1) (extU f) (extU f) z‖ ≤ C := by
  obtain ⟨T,det,cover⟩ := harmonic_classical_strip_cover N hN
  let F := harmonicPetersson (n+1) (extU f) (extU f)
  have each (A : ↥T) : ∃ D : ℝ, ∀ w ∈ harmonicHeightStrip (1/2) 1,
      ‖F (harmonicGammaMap A.val w)‖ ≤ D := by
    have hd := det A.val A.property
    obtain ⟨t,C,ht,decay⟩ := harmonic_high_to_strip (1/2) 1 (by norm_num) N n f hf A.val hd
      (harmonic_transform_decay N n (Nat.pos_of_ne_zero hN) f hf A.val hd)
    refine ⟨(((n+2).factorial:ℝ)*C/t^(n+2))^2,?_⟩
    intro w hw
    have pos : 0 < w.im := lt_trans (by norm_num : (0:ℝ) < 1/2) hw.2
    unfold F
    rw [harmonic_strip_norm (n+1) A.val hd _ w pos]
    exact harmonic_strip_bound _ _ _ _ _ pos ht (norm_nonneg _) (decay w hw)
  choose D bound using each
  refine ⟨∑ A : ↥T, |D A|,?_⟩
  intro z hz
  obtain ⟨A,hA,w,hw,B,db,level,eq⟩ := cover z hz
  have inv (y : ℂ) : F (harmonicGammaMap B y) = F y := by
    rw [harmonicGammaMap]
    split
    · exact harmonic_square_invariant N n f hf B db level y (by assumption)
    · rfl
  change ‖F z‖ ≤ _
  rw [eq,inv]
  exact (bound ⟨A,hA⟩ w hw).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |D i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (⟨A,hA⟩ : ↥T))))

theorem harmonic_classical_height_bound {N n : ℕ} {f : Forms}
    (hN : N ≠ 0) (hf : f ∈ harmonicCuspSubspace N n) :
    ∃ C : ℝ, ∀ z : ℂ, 0 < z.im → z.im^(n+2) * ‖extU f z‖ ≤ C := by
  obtain ⟨C,hC⟩ := harmonic_classical_petersson_bound hN hf
  refine ⟨Real.sqrt C,?_⟩
  intro z hz
  have h := hC z hz
  simp only [harmonicPetersson,norm_mul,norm_pow,Complex.norm_real,Complex.norm_conj,
    Real.norm_eq_abs,abs_of_pos hz] at h
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,← pow_mul,mul_comm (n+2) 2,sq,← mul_assoc]
  exact h

theorem harmonic_classical_bound {N n : ℕ} {f : Forms} {b : ℕ → ℂ}
    (hN : Squarefree N) (cusp : harmonicNormalizedCusp N (2*(n+2)) f b) :
    ∃ C : ℝ, ∀ u : {z : ℂ // 0 < z.im}, (Real.sqrt u.val.im)^(2*(n+2)) * ‖f u‖ ≤ C := by
  obtain ⟨C,hC⟩ := harmonic_classical_height_bound hN.ne_zero (harmonic_normalized_subspace cusp)
  refine ⟨C,?_⟩
  intro u
  rw [pow_mul,Real.sq_sqrt u.property.le]
  have h := hC u.val u.property
  rw [harmonicUpperExtension,dif_pos u.property] at h
  exact h

end QuadraticTwists.Hilbert.Hecke
