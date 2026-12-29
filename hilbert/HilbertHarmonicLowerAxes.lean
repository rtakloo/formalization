import HilbertHarmonicPeterssonNew
import HilbertHarmonicCuspSlash
import HilbertHarmonicPacketModular
import HilbertHarmonicGoodLocal
import HilbertLevelIdeal
import HilbertLocalShift

/-! §22, line 5094. The two degeneracies on upper axes. A vector spherical
at p gives a cusp form of level N/p. Its local shift gives the dilation
by p with the weight factor, including when the axis vanishes. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter
open scoped Classical
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar finitePGLHaar_isHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5000
local notation "P" => FinitePlace ℚ
local notation "U" => {z : ℂ // 0 < Complex.im z}
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL ℚ))

/-- Match the local oldvector shift with the inverse rational diagonal. -/
theorem harmonic_lower_shift (w : P) (p : ℕ) (hp : p.Prime) (ha : (p:fieldAt w)⁻¹ ≠ 0) :
    shiftAt w (p:fieldAt w)⁻¹ ha =
      harmonicGoodAt w 0 (p:ℚ)⁻¹ (inv_ne_zero (by exact_mod_cast hp.ne_zero)) := by
  rw [shiftAt,pglAt_lift,harmonicGoodAt]
  apply congrArg localClass
  apply Units.ext
  rw [detUnit_val,detUnit_val]
  change (!![(p:fieldAt w)⁻¹,0;0,1] : LocalMat (fieldAt w)) =
    !![finiteEmbedding w (p:ℚ)⁻¹,-((0:ℕ):fieldAt w);0,1]
  simp

variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure] (n : ℕ)
local notation "k" => (fun _ : InfinitePlace ℚ => 2*(n+1)+1)
local notation "V" => harmonicFiniteSmooth ν k
local notation "R" => traceRight (finitePGLHaar ℚ) ν
local notation "Axis" => (fun t : V => harmonicUpperAxis (n+1) (harmonicRealization ν k t))

/-- Cusp membership at a positive integral level, without rescaling the axis. -/
theorem harmonic_axis_cusp_level (m : ℕ) (hm : 0 < m) (I : Ideal (𝓞 ℚ))
    (lev : ∀ j : P, localExponent I j ≤ m.factorization (harmonicRatNorm j))
    (y : V) (fixed : y.val ∈ KLFixed ν (harmonicArchSpace ν k) I) :
    (fun u : U => Axis y u.val) ∈ harmonicCuspSubspace m n := by
  let φ := harmonicRealization ν k y
  have arch := harmonic_realization_point ν k y
  have act := harmonic_integral_action m I lev φ ((harmonic_realization_level ν k I y).mp fixed)
  have extU : harmonicUpperExtension (fun u : U => Axis y u.val) = harmonicUpperAxis (n+1) φ := by
    funext z
    by_cases hz : 0 < z.im
    · exact dif_pos hz
    rw [harmonicUpperExtension,dif_neg hz]
    simp [harmonicUpperAxis,Real.sqrt_eq_zero_of_nonpos (not_lt.mp hz)]
  refine ⟨?_,?_,?_⟩
  · rw [extU]
    exact harmonic_upper_hol (n+1) φ arch
  · rw [extU]
    intro A det dv z hz
    rw [Matrix.det_fin_two] at det
    exact (harmonic_integral_upper n φ arch (A 0 0) (A 0 1) (A 1 0) (A 1 1) det
      (act _ _ _ _ det dv) z hz).2
  intro A det
  rw [extU]
  rw [Matrix.det_fin_two] at det
  have decay := (harmonic_cusp_slash ν (n+1) y m hm act
    (A 0 0) (A 0 1) (A 1 0) (A 1 1) det 1).2
  simpa only [ZeroAtFilter,harmonicMobius,div_one,show 2*(n+1)+2 = 2*(n+2) by omega] using decay

/-- Sphericity allows us to drop p while keeping the very same vector. -/
theorem harmonic_lower_axis (N p : ℕ) (hn : N ≠ 0) (hp : p.Prime) (dv : p ∣ N)
    (I : Ideal (𝓞 ℚ)) (lev : ∀ j : P, localExponent I j = N.factorization (harmonicRatNorm j))
    (y : V) (fixed : y.val ∈ KLFixed ν (harmonicArchSpace ν k) I)
    (unit : y.val ∈ harmonicUnitSpace (harmonicRatPlace p) ν) :
    (fun u : U => Axis y u.val) ∈ harmonicCuspSubspace (N/p) n := by
  let m := N/p
  let w := harmonicRatPlace p
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) dv) hp.pos
  have prod : p*m = N := Nat.mul_div_cancel' dv
  let S := m.primeFactors.image harmonicRatPlace
  let d := fun j : ↥S => m.factorization (harmonicRatNorm j.val)
  let L := wwLevelIdeal S d
  have expL (j : P) : localExponent L j = m.factorization (harmonicRatNorm j) := by
    rw [show L = wwLevelIdeal S d from rfl,wwLevelIdeal_exponent]
    split
    · rfl
    next hj =>
      symm
      apply Nat.factorization_eq_zero_of_not_dvd
      intro h
      exact hj (Finset.mem_image.mpr ⟨harmonicRatNorm j,
        Nat.mem_primeFactors.mpr ⟨harmonic_rat_prime j,h,hm.ne'⟩,harmonic_rat_inverse j⟩)
  have same (j : P) (hj : j ≠ w) : localExponent I j = localExponent L j := by
    have ne : p ≠ harmonicRatNorm j := fun e =>
      hj ((harmonic_rat_inverse j).symm.trans (congrArg harmonicRatPlace e.symm))
    rw [lev,expL,← prod,Nat.factorization_mul hp.ne_zero hm.ne',Finsupp.add_apply,
      hp.factorization,Finsupp.single_eq_of_ne ne,zero_add]
  apply harmonic_axis_cusp_level ν n m hm L (fun j => (expL j).le) y
  refine ⟨fixed.1,?_⟩
  intro a ha
  let b := a * (ttFiniteInsert w (a w))⁻¹
  have hb : b ∈ KLLevelSet I := by
    intro j
    by_cases hj : j = w
    · subst j
      change a w * (ttFiniteInsert w (a w) w)⁻¹ ∈ _
      rw [tt_finsert_same,mul_inv_cancel]
      exact harmonic_kl_one I w
    change a j * (ttFiniteInsert w (a w) j)⁻¹ ∈ kOneImage j (localExponent I j)
    rw [tt_finsert_other _ _ hj,inv_one,mul_one,same j hj]
    exact ha j
  have e : ((a,1) : TraceGroup ℚ) = (b,1) * (ttFiniteInsert w (a w),1) :=
    Prod.ext (inv_mul_cancel_right _ _).symm (one_mul _).symm
  change R (a,1) y.val = y.val
  rw [e,traceRight_mul,unit _ (harmonic_level_unit_mem w L ha),fixed.2 _ hb]

/-- Evaluation of the inverse p-diagonal insertion, with no eigenvalue
or sphericity condition at p. -/
theorem harmonic_dilated_axis (p : ℕ) (hp : p.Prime) (I : Ideal (𝓞 ℚ))
    (y : V) (fixed : y.val ∈ KLFixed ν (harmonicArchSpace ν k) I) :
    let w := harmonicRatPlace p
    let u := ttFiniteInsert w (harmonicGoodAt w 0 (p:ℚ)⁻¹
      (inv_ne_zero (by exact_mod_cast hp.ne_zero)))
    let t : V := ⟨R (u,1) y.val, harmonic_finite_translate ν k u y⟩
    ∀ z : U, Axis t z.val = (p:ℂ)^(n+2) * Axis y ((p:ℂ)*z.val) := by
  intro w u t
  rintro ⟨z,hz⟩
  let φ := harmonicRealization ν k y
  let ψ := harmonicRealization ν k t
  let x := q (harmonicRealLift (z-Complex.I))
  have hi (v : P) (h : v ≠ w) : ‖finiteEmbedding v (p:ℚ)⁻¹‖ = 1 := by
    rw [map_inv₀,norm_inv,map_natCast,harmonic_local_other v p hp
      (fun e => h ((harmonic_rat_inverse v).symm.trans (congrArg harmonicRatPlace e))),inv_one]
  have hlast := harmonic_good_insert I φ ((harmonic_realization_level ν k I y).mp fixed)
    w 0 (p:ℚ)⁻¹ (inv_ne_zero (by exact_mod_cast hp.ne_zero)) hi x
  rw (config := {occs := .pos [1]}) [Nat.cast_zero] at hlast
  have pos := hp.pos
  have hr : (p:ℝ) ≠ 0 := by positivity
  have hd : 0 < ((p:ℂ)*z).im := by simp; positivity
  have eq : ψ x = φ (q (harmonicRealLift ((p:ℂ)*z-Complex.I))) := by
    refine (harmonic_realization_translate ν k u y x).trans (hlast.symm.trans ?_)
    exact congrArg φ (harmonic_good_project 0 (p:ℚ)⁻¹
      (inv_ne_zero (by exact_mod_cast hp.ne_zero)) z ((p:ℂ)*z) hz hd
      (by simp [mul_comm (p:ℝ),mul_assoc,hr]) (by simp [mul_comm (p:ℝ),mul_assoc,hr]))
  unfold x at eq
  rw [harmonic_good_weight (n+1) ψ z hz,harmonic_good_weight (n+1) φ _ hd] at eq
  simp only [Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,add_zero,
    Complex.ofReal_mul,Complex.ofReal_natCast,mul_pow] at eq
  change harmonicUpperAxis (n+1) ψ z = (p:ℂ)^(n+2) * harmonicUpperAxis (n+1) φ ((p:ℂ)*z)
  apply mul_left_cancel₀ (pow_ne_zero (n+2) (Complex.ofReal_ne_zero.mpr hz.ne'))
  exact eq.trans ((mul_assoc _ _ _).trans (mul_left_comm _ _ _))

end QuadraticTwists.Hilbert.Hecke
