import HilbertHarmonicAdelizationCoverage
import HilbertHarmonicGaussScalar
import HilbertHarmonicPacketEigen
import HilbertHarmonicTranslateConverse

/-! §22, lines 5090–5097. Good-prime operators on upper half-plane
functions. The normalized classical form and the upper axis of each
level projection satisfy scalar equations for the same linear maps.
A projected axis is allowed to vanish. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Function.Periodic
open scoped Classical
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar finitePGLHaar_isHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5000
local notation "P" => FinitePlace ℚ
local notation "m₀" => finitePGLHaar ℚ
local notation "Upper" => {z : ℂ // 0 < Complex.im z}
local notation "Forms" => ({z : ℂ // 0 < Complex.im z} → ℂ)

/-- Classical good-prime operator in weight 2(n+2). -/
def harmonicAxisHecke (n p : ℕ) : Forms →ₗ[ℂ] Forms where
  toFun f u := (p:ℂ)⁻¹ *
    (∑ j ∈ Finset.range p, harmonicUpperExtension f ((u.val+j)/p)) +
    (p:ℂ)^(2*(n+1)+1) * harmonicUpperExtension f (p*u.val)
  map_add' f g := by
    have eq : harmonicUpperExtension (f+g) =
        fun z => harmonicUpperExtension f z + harmonicUpperExtension g z := by
      funext z
      unfold harmonicUpperExtension
      split <;> simp
    funext u
    simp only [eq,Pi.add_apply,Finset.sum_add_distrib,mul_add]
    ring
  map_smul' c f := by
    have eq : harmonicUpperExtension (c • f) = fun z => c * harmonicUpperExtension f z := by
      funext z
      unfold harmonicUpperExtension
      split <;> simp
    funext u
    simp only [eq,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← Finset.mul_sum]
    ring

theorem harmonic_axis_hecke_iff (n p : ℕ) (f : Forms) (e : ℂ) :
    harmonicAxisHecke n p f = e • f ↔
      harmonicTranslateLaw (harmonicUpperExtension f) p ((p:ℂ)^(2*(n+1)+1)) e := by
  constructor
  · intro h z hz
    rw [show harmonicUpperExtension f z = f ⟨z,hz⟩ from dif_pos hz]
    exact congrFun h ⟨z,hz⟩
  intro h
  funext u
  have hu := h u.val u.property
  rw [show harmonicUpperExtension f u.val = f u from dif_pos u.property] at hu
  exact hu

/-- Normalization gives a nonzero function by uniqueness of its positive coefficients. -/
theorem harmonic_axis_new_ne {N n : ℕ} {U : Submodule ℂ Forms} {f : Forms} {b : ℕ → ℂ}
    (hf : harmonicClassicalNew N n U f b) : f ≠ 0 := by
  intro van
  have zero : ∀ u : Upper, HasSum (fun m : ℕ => (0:ℂ) *
      Complex.exp (2*Real.pi*Complex.I*((m:ℂ)+1)*u.val)) (f u) := by
    intro u
    simp only [zero_mul,van,Pi.zero_apply]
    exact hasSum_zero
  have bad := harmonic_packet_unique b (fun _ => 0) f hf.2.1.2.2.1 zero 1 one_pos
  rw [hf.2.1.2.1] at bad
  exact one_ne_zero bad

/-- Convert the coefficient recurrence at p into the actual linear action on f. -/
theorem harmonic_axis_new_hecke {N n : ℕ} {U : Submodule ℂ Forms} {f : Forms} {b : ℕ → ℂ}
    (hf : harmonicClassicalNew N n U f b) (p : ℕ) (hp : p.Prime) (good : ¬ p ∣ N) :
    harmonicAxisHecke n p f = b p • f := by
  let g := harmonicUpperExtension f
  let a := fun m => if m = 0 then (0:ℂ) else b m
  have h0 : a 0 = 0 := if_pos rfl
  have hs : ∀ z : ℂ, 0 < z.im → HasSum (fun m => a m * qParam 1 z ^ m) (g z) := by
    intro z hz
    let u := fun m : ℕ => a m * qParam 1 z ^ m
    have tail : HasSum (fun m => u (m+1)) (g z) := by
      rw [show g z = f ⟨z,hz⟩ from dif_pos hz]
      convert hf.2.1.2.2.1 ⟨z,hz⟩ using 1
      funext m
      simp only [u,a,Nat.succ_ne_zero,if_false]
      unfold qParam
      rw [← Complex.exp_nat_mul]
      congr 2
      push_cast
      ring
    rw [hasSum_nat_add_iff] at tail
    simpa only [u,Finset.sum_range_one,h0,zero_mul,add_zero,zero_add] using tail
  apply (harmonic_axis_hecke_iff n p f (b p)).mpr
  apply (harmonic_translate_converse g a h0 hs p hp.pos _ _).mpr
  intro m hm
  have eq := hf.2.2 p hp good m hm
  by_cases dv : p ∣ m
  · simpa only [a,if_pos dv,if_neg hm.ne',if_neg (Nat.mul_pos hp.pos hm).ne',
      if_neg (Nat.div_pos (Nat.le_of_dvd hm dv) hp.pos).ne'] using eq
  simpa only [a,if_neg dv,if_neg hm.ne',if_neg (Nat.mul_pos hp.pos hm).ne',mul_zero] using eq

variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "k" => (fun n : ℕ => fun _ : InfinitePlace ℚ => 2*(n+1)+1)

/-- Restrict the continuous realization to the upper half-plane, retaining its scale. -/
def harmonicAxisImage (n : ℕ) : harmonicFiniteSmooth ν (k n) →ₗ[ℂ] Forms where
  toFun z u := harmonicUpperAxis (n+1) (harmonicRealization ν (k n) z) u.val
  map_add' z t := by
    funext u
    simp only [map_add,harmonicUpperAxis,ContinuousMap.add_apply,Pi.add_apply,mul_add]
  map_smul' c z := by
    funext u
    simp only [map_smul,harmonicUpperAxis,ContinuousMap.smul_apply,Pi.smul_apply,
      RingHom.id_apply,smul_eq_mul]
    ring

/-- At every prime away from the level, all axes in a given irreducible
summand obey the same scalar equation. Only a nonzero vector is needed
to detect the unramified label, and the zero vector is handled separately. -/
theorem harmonic_axis_block_hecke (N n : ℕ)
    (A : Ideal (𝓞 ℚ))
    (lev : ∀ w : P, localExponent A w = N.factorization (harmonicRatNorm w))
    (M : ∀ w : P, TracePlace w (mixedTraceChar w)
      (localExponent (differentIdeal ℤ (𝓞 ℚ)) w))
    (J : ∀ w, MixedFamily w (M w)) (σ : ∀ w, (M w).D.Ω)
    (T : Submodule ℂ (Lp ℂ 2 (traceVolume m₀ ν)))
    (red : harmonicReducing ν T)
    (irr : ∀ Y, Y ≤ T → Y ≠ ⊥ → harmonicReducing ν Y → Y = T)
    (slice : ∀ w, harmonicHasSlice w (M w) m₀ ν T (σ w))
    (z : harmonicFiniteSmooth ν (k n))
    (fixed : z.val ∈ KLFixed ν (harmonicArchSpace ν (k n)) A)
    (mem : z.val ∈ T)
    (p : ℕ) (hp : p.Prime) (good : ¬ p ∣ N) :
    let w := harmonicRatPlace p
    harmonicAxisHecke n p (harmonicAxisImage ν n z) =
      ((p:ℂ)^(n+1) * (Real.sqrt p:ℂ) *
        (harmonicEigen w (M w) (J w) (σ w):ℂ)) • harmonicAxisImage ν n z := by
  intro w
  by_cases ne : z.val = 0
  · have zero : z = 0 := Subtype.ext ne
    rw [zero,map_zero,map_zero,smul_zero]
  let v : KLFixed ν (harmonicArchSpace ν (k n)) A := ⟨z.val,fixed⟩
  have hw : harmonicRatNorm w = p := (harmonic_rat_place p hp).2
  have away : localExponent A w = 0 := by
    rw [lev,hw,Nat.factorization_eq_zero_of_not_dvd good]
  have sph := harmonic_gauss_level_fixed ν w (n+1) A v away
  have unram := harmonic_slice_unramified w ν (M w) (J w) (σ w) T red irr
    (slice w) ⟨v.val,mem,sph,ne⟩
  obtain ⟨y,hy,fy,ny,he⟩ :=
    harmonic_slice_new_eigen w ν (M w) (J w) (σ w) T (slice w) unram
  have all := (harmonic_cartan_occurrence w ν (M w) (J w) (σ w) unram T y hy ny fy he).2
  let q := (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
  have hq : 0 < q := by
    change (0:ℝ) < (harmonicRatNorm w:ℝ)
    rw [hw]
    exact_mod_cast hp.pos
  have scale : ((q:ℂ)+1)*((J w).x (σ w):ℂ) =
      (Real.sqrt q:ℂ)*(harmonicEigen w (M w) (J w) (σ w):ℂ) := by
    have hr := Real.sqrt_pos.mpr hq
    rw [← Complex.ofReal_one,← Complex.ofReal_add,← Complex.ofReal_mul,← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    rw [harmonicEigen,← mul_assoc,mul_add,← pow_two,Real.sq_sqrt hq.le,mul_inv_cancel₀ hr.ne']
  have eigen : harmonicDegreeOne w ν v.val =
      ((Real.sqrt p:ℂ)*(harmonicEigen w (M w) (J w) (σ w):ℂ)) • v.val := by
    refine (all red.1 red.2 (fun Y h hn cl inv => irr Y h hn ⟨cl,inv⟩) _ mem sph).trans ?_
    have eq : q = (p:ℝ) := congrArg Nat.cast hw
    rw [show Real.sqrt p = Real.sqrt q by rw [eq],← scale]
  let φ := harmonicRealization ν (k n) z
  have extU : harmonicUpperExtension (harmonicAxisImage ν n z) = harmonicUpperAxis (n+1) φ := by
    funext u
    by_cases hu : 0 < u.im
    · exact dif_pos hu
    rw [harmonicUpperExtension,dif_neg hu]
    simp [harmonicUpperAxis,Real.sqrt_eq_zero_of_nonpos (not_lt.mp hu)]
  rw [harmonic_axis_hecke_iff,extU]
  exact harmonic_good_pointwise ν w A (n+1) v φ φ.continuous
    (harmonic_realization_ae ν (k n) z) away p hp hw
    (harmonicEigen w (M w) (J w) (σ w):ℂ) eigen

end QuadraticTwists.Hilbert.Hecke
