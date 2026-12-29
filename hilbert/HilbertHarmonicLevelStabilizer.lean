import HilbertHarmonicRationalIdeal

/-! §24, lines 5505–5512, for the rational chart of §30.
The finite projective level forces a unimodular integral lift.
Positivity at infinity then selects determinant one. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
local notation "I" => (fun n : ℕ => Ideal.span ({(n : 𝓞 ℚ)} : Set (𝓞 ℚ)))

/-- Clearing denominators can be done in the given projective class. -/
theorem harmonic_level_clear_matrix (q : LocalPGL ℚ) :
    ∃ (A : (LocalMat ℚ)ˣ) (a b c d : ℤ),
      q = localClass A ∧ A.val = !![(a:ℚ),b;c,d] := by
  obtain ⟨M,hM⟩ := QuotientGroup.mk_surjective q
  change localClass M = q at hM
  let f := fun z : Fin 2 × Fin 2 => (M.val z.1 z.2).den
  let D := ∏ z, f z
  have hd : D ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => Rat.den_ne_zero _
  have hz : (D:ℚ) ≠ 0 := by exact_mod_cast hd
  have entry (i j : Fin 2) : ∃ a : ℤ, (D:ℚ) * M.val i j = a := by
    obtain ⟨r,hr⟩ := (show (M.val i j).den ∣ D from dvd_prod_of_mem f (mem_univ (i,j)))
    refine ⟨(M.val i j).num * (r:ℤ),?_⟩
    have he : M.val i j * ((M.val i j).den : ℚ) = ((M.val i j).num : ℚ) :=
      Rat.mul_den_eq_num _
    rw [hr,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_comm _ (M.val i j),← mul_assoc,he]
  obtain ⟨a,ha⟩ := entry 0 0
  obtain ⟨b,hb⟩ := entry 0 1
  obtain ⟨c,hc⟩ := entry 1 0
  obtain ⟨d,hd'⟩ := entry 1 1
  let A : (LocalMat ℚ)ˣ := Matrix.GeneralLinearGroup.mkOfDetNeZero ((D:ℚ) • M.val)
    (by rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ hz) (local_det_ne M))
  refine ⟨A,a,b,c,d,hM.symm.trans ((local_class_iff M A).mpr ⟨Units.mk0 _ hz,rfl⟩),?_⟩
  change (D:ℚ) • M.val = _
  ext i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact hd'

/-- At a prime dividing the integral determinant, the projective level
condition forces every entry into the maximal ideal. -/
theorem harmonic_level_prime_entries (p : ℕ) (hp : p.Prime) (r : ℕ)
    (A : (LocalMat ℚ)ˣ) (a b c d : ℤ) (mat : A.val = !![(a:ℚ),b;c,d])
    (lev : finiteDiagonal ℚ (localClass A) (harmonicRatPlace p) ∈
      kOneImage (harmonicRatPlace p) r)
    (dv : (p:ℤ) ∣ a*d-b*c) :
    (p:ℤ) ∣ a ∧ (p:ℤ) ∣ b ∧ (p:ℤ) ∣ c ∧ (p:ℤ) ∣ d := by
  let w := harmonicRatPlace p
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨e,he⟩ := harmonic_completion (p:=p)
  have test (x : ℤ) : ‖(x:fieldAt w)‖ < 1 ↔ (p:ℤ) ∣ x := by
    rw [← he,map_intCast]
    exact padicNormE.norm_int_lt_one_iff_dvd x
  rw [kOneImage_eq] at lev
  obtain ⟨u,hu,eq⟩ := lev
  change levelRep w r u at hu
  change localClass (detUnit u) = localClass (mapUnits₂ (finiteEmbedding w) A) at eq
  obtain ⟨s,hs⟩ := local_class_scale eq
  have mapped : (mapUnits₂ (finiteEmbedding w) A).val =
      !![(a:fieldAt w),b;c,d] := by
    rw [mapUnits₂_val,mat]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply]
  rw [mapped,detUnit_val] at hs
  have small : ‖s.val‖^2 < 1 := by
    have low := (test _).mpr dv
    have det : (!![(a:fieldAt w),b;c,d] : LocalMat (fieldAt w)).det =
        ((a*d-b*c:ℤ) : fieldAt w) := by simp [Matrix.det_fin_two]
    rw [← det,hs,Matrix.det_smul,Fintype.card_fin,norm_mul,norm_pow,hu.1,mul_one] at low
    exact low
  have lt : ‖s.val‖ < 1 := by nlinarith
  have entry (i j : Fin 2) (h : ‖u.val i j‖ ≤ 1) :
      ‖(!![(a:fieldAt w),b;c,d] : LocalMat (fieldAt w)) i j‖ < 1 := by
    rw [hs,Matrix.smul_apply,smul_eq_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) h).trans_lt lt
  have hq : 1 < (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  exact ⟨(test a).mp (entry 0 0 hu.2.1),(test b).mp (entry 0 1 hu.2.2.1),
    (test c).mp (entry 1 0 (hu.2.2.2.1.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hq.le)))),
    (test d).mp (entry 1 1 hu.2.2.2.2)⟩

/-- At every ideal level, minimize the absolute determinant over all
integral lifts. A prime divisor would allow another division by that prime. -/
theorem harmonic_level_unimodular (J : Ideal (𝓞 ℚ)) (q : LocalPGL ℚ)
    (hf : finiteDiagonal ℚ q ∈ KLLevelSet J) :
    ∃ (A : (LocalMat ℚ)ˣ) (a b c d : ℤ), q = localClass A ∧
      A.val = !![(a:ℚ),b;c,d] ∧ (a*d-b*c).natAbs = 1 := by
  let P := fun n : ℕ => ∃ (A : (LocalMat ℚ)ˣ) (a b c d : ℤ), q = localClass A ∧
    A.val = !![(a:ℚ),b;c,d] ∧ (a*d-b*c).natAbs = n
  have init : ∃ n, P n := by
    obtain ⟨A,a,b,c,d,eq,mat⟩ := harmonic_level_clear_matrix q
    exact ⟨_,A,a,b,c,d,eq,mat,rfl⟩
  obtain ⟨A,a,b,c,d,eq,mat,minimal⟩ := Nat.find_spec init
  refine ⟨A,a,b,c,d,eq,mat,?_⟩
  by_contra bad
  obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd bad
  rw [eq] at hf
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,t,ht⟩ :=
    harmonic_level_prime_entries p hp _ A a b c d mat (hf (harmonicRatPlace p))
      (Int.natCast_dvd.mpr dv)
  have scale : A.val = (p:ℚ) • (!![(x:ℚ),y;z,t] : LocalMat ℚ) := by
    rw [mat,hx,hy,hz,ht]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have nz : (!![(x:ℚ),y;z,t] : LocalMat ℚ).det ≠ 0 := by
    have h := local_det_ne A
    rw [scale,Matrix.det_smul] at h
    exact right_ne_zero_of_mul h
  let B : (LocalMat ℚ)ˣ := Matrix.GeneralLinearGroup.mkOfDetNeZero _ nz
  have same : q = localClass B := eq.trans ((local_class_iff B A).mpr
    ⟨Units.mk0 (p:ℚ) (by exact_mod_cast hp.ne_zero),scale.symm⟩).symm
  have lower : Nat.find init ≤ (x*t-y*z).natAbs :=
    Nat.find_min' init ⟨B,x,y,z,t,same,rfl,rfl⟩
  have pos : 0 < (x*t-y*z).natAbs := by
    apply Int.natAbs_pos.mpr
    intro zero
    apply nz
    rw [Matrix.det_fin_two]
    change (x:ℚ) * t - (y:ℚ) * z = 0
    exact_mod_cast zero
  have det : a*d-b*c = (p:ℤ)^2 * (x*t-y*z) := by rw [hx,hy,hz,ht]; ring
  rw [← minimal,det,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at lower
  exact not_lt_of_ge lower
    (lt_mul_of_one_lt_left pos (one_lt_pow₀ hp.one_lt (by decide : (2:ℕ) ≠ 0)))

/-- A positive rational class in the principal level has an integral
determinant-one representative with lower-left entry divisible by N. -/
theorem harmonic_level_stabilizer (N : ℕ) (hn : N ≠ 0)
    (q : LocalPGL ℚ) (hf : finiteDiagonal ℚ q ∈ KLLevelSet (I N))
    (j : InfinitePlace ℚ)
    (hp : ∃ g : RealMatˣ, 0 < g.val.det ∧ realClass g = realDiagonalPGL ℚ q j) :
    ∃ (a b c d : ℤ) (det : a*d-b*c = 1), (N:ℤ) ∣ c ∧
      q = localClass (harmonicIntegralUnit ℚ a b c d det) := by
  obtain ⟨A,a,b,c,d,eq,mat,habs⟩ := harmonic_level_unimodular (I N) q hf
  obtain ⟨g,hg,he⟩ := hp
  rw [eq] at he
  change realClass g = realClass (mapUnits₂ (realEmbedding j) A) at he
  obtain ⟨s,hs⟩ := real_class_scale he
  have pos : 0 < ((a*d-b*c:ℤ) : ℝ) := by
    have h : 0 < (mapUnits₂ (realEmbedding j) A).val.det := by
      rw [hs,Matrix.det_smul,Fintype.card_fin]
      exact mul_pos (sq_pos_of_ne_zero s.ne_zero) hg
    rw [mapUnits₂_val,← RingHom.map_det,mat] at h
    simpa [Matrix.det_fin_two] using h
  have det : a*d-b*c = 1 := by
    have p : 0 < a*d-b*c := by exact_mod_cast pos
    have h := congrArg (fun n : ℕ => (n:ℤ)) habs
    simpa only [Int.natCast_natAbs,abs_of_pos p,Nat.cast_one] using h
  have same : q = localClass (harmonicIntegralUnit ℚ a b c d det) :=
    eq.trans (congrArg localClass (Units.ext mat))
  rw [same] at hf
  exact ⟨a,b,c,d,det,(harmonic_rat_integral_iff N hn a b c d det).mp hf,same⟩

end QuadraticTwists.Hilbert.Hecke
