import HilbertTTTraceMass
import HilbertTTLatticeFrequency

/-!
# §26, TeX lines 5923–5946. The annihilator of the diagonal field

Reduce to integral finite components and recover the infinite component
as a trace dual frequency. After subtracting this frequency, every
rational multiple reduces to another dual frequency. A common denominator
therefore makes every multiple integral at all finite places.
-/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset Oscillation
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "Af" => FiniteAdeleRing (𝓞 F) F
local notation "V" => InfinitePlace F
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
local notation "ι" => algebraMap F A
local notation "Ψ" => (mixedDomainChar (F:=F) mixedTraceChar)
local notation "C" => (cylinder (F:=F) ∅)
local notation "D" => groupOf (FractionalIdeal.dual ℤ ℚ (1:J))
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

theorem tt_annihilator_integer (y : A) (hy : y ∈ C)
    (hp : ∀ a : F, Ψ (ι a * y) = 1)
    (a : F) (ha : a ∈ groupOf (1:J)) :
    ∃ n : ℤ, (n:ℝ) = ∑ j, upperProj y j * arch IsTotallyReal.isReal a j := by
  have hi : ι a ∈ C := (trace_finite_integer _).mpr ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp ha)
  have hf (w : FinitePlace F) : mixedTraceChar w ((ι a*y).2 w.maximalIdeal) = 1 := by
    apply mixed_trace_char_one
    apply (completion_le _ _).mpr
    exact mul_mem (hi _ (by simp)) (hy _ (by simp))
  have hj (j : V) : archCoord j ((ι a*y).1 j) =
      upperProj y j * arch IsTotallyReal.isReal a j := by
    change realAxisCoord j (ι a*y) = _
    rw [map_mul,mul_comm]
    exact congrArg (upperProj y j * ·)
      (InfinitePlace.Completion.extensionEmbedding_of_isReal_coe (IsTotallyReal.isReal j) a)
  have he := hp a
  rw [mixedDomainChar,finprod_eq_one_of_forall_eq_one hf,one_mul] at he
  have hprod (f : V → ℝ) : (∏ i, charOne (f i)) = charOne (∑ i, f i) := by
    simp only [charOne,Complex.ofReal_sum,mul_sum,sum_mul,Complex.exp_sum]
  simp_rw [hj] at he
  rw [hprod,charOne,freq,Complex.exp_eq_one_iff] at he
  obtain ⟨n,hn⟩ := he
  refine ⟨n,Complex.ofReal_injective ?_⟩
  rw [Complex.ofReal_intCast]
  apply mul_right_cancel₀ (show (2 * (Real.pi:ℂ) * Complex.I) ≠ 0 by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  rw [← hn]
  ring

theorem tt_annihilator_arch (y : A) (hy : y ∈ C)
    (hp : ∀ a : F, Ψ (ι a * y) = 1) :
    ∃ b : F, b ∈ D ∧ (ι b).1 = y.1 := by
  let I : Jˣ := 1
  have h (v : V) : ∃ n : ℤ, (n:ℝ) = ∑ j, upperProj y j * ttTorusBasis I v j := by
    rw [tt_torus_basis_arch]
    exact tt_annihilator_integer y hy hp _ (tt_basis_mem I _)
  choose n hn using h
  obtain ⟨b,hb⟩ := tt_freq_surjective I n
  refine ⟨b.val,b.property,?_⟩
  funext w
  have h1 := tt_pair_expand I (arch IsTotallyReal.isReal b.val) (Pi.single w 1)
  have h2 := tt_pair_expand I (upperProj y) (Pi.single w 1)
  simp_rw [← tt_freq_spec] at h1
  simp_rw [← hn] at h2
  rw [hb,← h2] at h1
  apply (archCoord w).injective
  rw [show archCoord w ((ι b.val).1 w) = arch IsTotallyReal.isReal b.val w from
    InfinitePlace.Completion.extensionEmbedding_of_isReal_coe (IsTotallyReal.isReal w) b.val]
  change _ = upperProj y w
  simpa [Pi.single_apply] using h1

theorem tt_annihilator_translate (x : A) (hp : ∀ a : F, Ψ (ι a*x) = 1) (b : F) :
    ∀ a : F, Ψ (ι a * (ι b + x)) = 1 := by
  intro a
  rw [add_comm (ι b),trace_frequency_period,hp]

theorem tt_annihilator_reduce (x : A) (hp : ∀ a : F, Ψ (ι a*x) = 1)
    (hx : x.1 = 0) : ∃ b : F, b ∈ D ∧ ι b + x ∈ C := by
  obtain ⟨a,ha⟩ := trace_finite_reduce x
  obtain ⟨b,hb,he⟩ := tt_annihilator_arch _ ha (tt_annihilator_translate x hp a)
  have e : b = a := by
    let w := Classical.arbitrary V
    have hw (c : F) : archCoord w ((ι c).1 w) = arch IsTotallyReal.isReal c w :=
      InfinitePlace.Completion.extensionEmbedding_of_isReal_coe (IsTotallyReal.isReal w) c
    have h1 : (ι b).1 = (ι a).1 := he.trans (by change (ι a).1 + x.1 = _; rw [hx,add_zero])
    apply (InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w)).injective
    exact ((hw b).symm.trans (congrArg (fun z => archCoord w (z w)) h1)).trans (hw a)
  exact ⟨a,e ▸ hb,ha⟩

omit [IsTotallyReal F] in
theorem tt_annihilator_local (v : HeightOneSpectrum (𝓞 F)) (z : v.adicCompletion F)
    (hz : ∀ a : F, ‖FinitePlace.embedding v a * z‖ ≤ 1) : z = 0 := by
  have hd : DenseRange (FinitePlace.embedding v) := UniformSpace.Completion.denseRange_coe
  have h (b : v.adicCompletion F) : ‖b * z‖ ≤ 1 :=
    hd.induction_on (p:=fun x => ‖x*z‖ ≤ 1) b
      (isClosed_le (continuous_id.mul continuous_const).norm continuous_const) hz
  by_contra h0
  obtain ⟨b,hb⟩ : ∃ b : v.adicCompletion F, 1 < ‖b‖ := by
    letI := completionNorm v
    exact NormedField.exists_lt_norm _ _
  exact (not_le_of_gt hb) (by simpa only [div_mul_cancel₀ _ h0] using h (b/z))

theorem tt_annihilator_finite (x : A) (hp : ∀ a : F, Ψ (ι a*x) = 1)
    (hx : x.1 = 0) : x = 0 := by
  obtain ⟨d,hd,hclear⟩ := clear_group (FractionalIdeal.dual ℤ ℚ (1:J) + 1)
  have hi (a : F) : ι a * x ∈ C := by
    let t := a/d
    have hz : (ι t*x).1 = 0 := by change (ι t).1 * x.1 = _; rw [hx,mul_zero]
    obtain ⟨b,hb,hint⟩ := tt_annihilator_reduce (ι t*x)
      (fun c => by rw [← mul_assoc,← map_mul,hp]) hz
    have e : ι d * (ι b + ι t*x) = ι (d*b) + ι a*x := by
      rw [mul_add,← map_mul,← mul_assoc,← map_mul,show d*t = a by
        unfold t; rw [mul_div_cancel₀ _ hd]]
    have hh : ι (d*b) ∈ C := (trace_finite_integer _).mpr (hclear b
      ((FractionalIdeal.mem_add _ _ _).mpr ⟨b,hb,0,FractionalIdeal.zero_mem _,add_zero _⟩))
    have hd' : ι d ∈ C := by
      obtain ⟨k,hk⟩ := hclear 1 ((FractionalIdeal.mem_add _ _ _).mpr
        ⟨0,FractionalIdeal.zero_mem _,1,(FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨1,map_one _⟩,zero_add _⟩)
      rw [mul_one] at hk
      exact (trace_finite_integer _).mpr ⟨k,hk⟩
    have hmul : ι d * (ι b + ι t*x) ∈ C := fun v hv => mul_mem (hd' v hv) (hint v hv)
    rw [e] at hmul
    simpa using (C).sub_mem hmul hh
  refine Prod.ext hx ?_
  apply RestrictedProduct.ext
  intro v
  apply tt_annihilator_local v
  intro a
  exact (completion_le v _).mpr (hi a v (by simp))

/-- The annihilator for the positive global trace phase is exactly F. -/
theorem tt_trace_separate (x : A) :
    (∀ a : F, Ψ (ι a*x) = 1) ↔ ∃ b : F, ι b = x := by
  constructor
  · intro hp
    obtain ⟨a,ha⟩ := trace_finite_reduce x
    have hp' := tt_annihilator_translate x hp a
    obtain ⟨b,_,hb⟩ := tt_annihilator_arch _ ha hp'
    have h0 : (ι (-b) + (ι a + x)).1 = 0 := by
      rw [map_neg]
      change -(ι b).1 + (ι a + x).1 = 0
      rw [hb,neg_add_cancel]
    have he := tt_annihilator_finite _ (tt_annihilator_translate _ hp' (-b)) h0
    rw [map_neg,neg_add_eq_zero] at he
    exact ⟨b-a,by rw [map_sub,he]; abel⟩
  rintro ⟨b,rfl⟩ a
  rw [← map_mul,mixed_trace_diagonal]

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
variable [Countable F]

theorem tt_trace_separated_poisson
    (ν : Measure Af) [ν.IsAddHaarMeasure]
    (cal : ν (integralAdeles F) =
      ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
    (h : V → ℕ) (hh : ∀ j, 2 ≤ h j)
    (ε : V → ℝ) (hε : ∀ j, |ε j| = 1) (f : Af → ℂ) (hf : Continuous f)
    (hfs : HasCompactSupport f)
    (hg : Continuous (ttRadialDual ν ttPeriodPhase f h))
    (hgs : HasCompactSupport (ttRadialDual ν ttPeriodPhase f h))
    (z : Aˣ) (scale : (ttRadialAdditive ν).map (fun x => x * (z⁻¹).val) =
      ENNReal.ofReal (mellinNorm z) • ttRadialAdditive ν) :
    (mellinNorm z : ℂ) * (∑' a : F, ttRadialTest true h ε
      (ttRadialDual ν ttPeriodPhase f h) (ι a * z.val)) =
        ∑' a : F, ttRadialTest false h ε f (ι a * (z⁻¹).val) :=
  tt_trace_mass_poisson ν cal (fun x => (tt_trace_separate x).mp)
    h hh ε hε f hf hfs hg hgs z scale

end QuadraticTwists.Hilbert.Hecke
