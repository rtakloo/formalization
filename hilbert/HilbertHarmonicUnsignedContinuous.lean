import HilbertHarmonicImageBox
import HilbertHarmonicUnsignedCount

/-! §29, lines 7016–7021. Unsigned test convergence on the entire weight
sequence, independently of which subsequences have positive root number. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open QuadraticTwists.Hilbert.Density
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel
variable {F ι : Type} [Field F] [NumberField F]
set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open Polynomial QuadraticTwists.Arithmetic.Transfer QuadraticTwists.Typical
local notation "P" => FinitePlace F
variable (L : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (D : ∀ w, MixedFamily w (L w)) (component : ∀ w, ℕ → ι → (L w).D.Ω)

theorem harmonic_unsigned_polynomial
    (E : Finset P) (twist : ∀ v, (L v).D.Ω → (L v).D.Ω)
    (Q : P → JointLabel → Prop) (r c₀ : P → ℕ)
    (data : ∀ v, harmonicRelativeInput v (L v) (D v) (twist v) (r v))
    (fixed : ∀ v p, Q v p → p.1.1 = c₀ v ∨ p.2.1 = c₀ v)
    (norm : ∀ v ∉ E, (L v).D.μ ((D v).family.levels 0) = 1)
    (sph : ∀ v ∉ E, ∀ x, Q v (twistPair (D v).label (twist v) x) ↔ ((D v).label x).1 = 0)
    (T : Finset (FinitePlace F)) (hdis : Disjoint E T)
    (χ : FinitePlace F → ℝ) (hχ : ∀ v, |χ v| = 1) (p : FinitePlace F → ℝ[X])
    (M : FinitePlace F → ℝ) (hM : ∀ v, 0 < M v)
    (bound : ∀ v, ∀ t : ℝ, |t| ≤ 2 → (p v).eval t ^ 2 ≤ M v)
    (K : ℕ → ℝ) (hK : Tendsto K atTop atTop) (adm : ℕ → ι → Prop)
    {R : Finset (FinitePlace F)} (hE : E ⊆ R) (hT : T ⊆ R)
    {s Ω : ℕ → Finset ι} {mass : ℕ → ι → ℝ}
    (ambient : ∀ k i, i ∈ s k ↔ adm k i ∧ ∀ v ∉ R, ((D v).label (component v k i)).1 = 0)
    (packet : ∀ k i, i ∈ Ω k ↔ adm k i ∧ ∀ v,
      Q v (twistPair (D v).label (twist v) (component v k i)))
    (rows : harmonicUnsignedTests L component R K s mass) :
    let μ := fun v => (L v).pl.real {x | Q v (twistPair (D v).label (twist v) x)}
    let g := fun v => (∫ t : Set.Icc (-2:ℝ) 2, ((p v).eval t.val)^2
        ∂harmonicModel (Ideal.absNorm v.maximalIdeal.asIdeal)) / M v
    let G := fun k i => ∏ v ∈ T,
      ((p v).eval (χ v * ((Real.sqrt (Ideal.absNorm v.maximalIdeal.asIdeal) +
        (Real.sqrt (Ideal.absNorm v.maximalIdeal.asIdeal))⁻¹) *
          (D v).x (component v k i))))^2 / M v
    Tendsto (fun k => ∑ i ∈ Ω k, mass k i * G k i) atTop
      (𝓝 ((∏ v ∈ E, μ v) * ∏ v ∈ T, g v)) := by
  intro μ g G
  let S := fun v => {x | Q v (twistPair (D v).label (twist v) x)}
  let Gv := fun (v : FinitePlace F) (x : (L v).D.Ω) =>
    ((p v).eval (χ v * ((Real.sqrt (Ideal.absNorm v.maximalIdeal.asIdeal) +
      (Real.sqrt (Ideal.absNorm v.maximalIdeal.asIdeal))⁻¹) * (D v).x x)))^2 / M v
  have hnE : ∀ v ∈ T, v ∉ E := fun v hv hE' => Finset.disjoint_left.mp hdis hE' hv
  choose Bl Cc _ subL hC approx lim _ using fun v =>
    harmonic_relative_sequence v (L v) (D v) (twist v) (r v) (c₀ v) (Q v) (data v) (fixed v)
  let η := fun n : ℕ => 1 / ((n:ℝ)+1)
  have he (n) : 0 ≤ η n := by unfold η; positivity
  have ht : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have kl := harmonic_kl_auxiliary L D E T mixed_trace_exact norm hdis
  choose Bp hBp using fun (v : FinitePlace F) (hv : v ∈ T) =>
    harmonic_polynomial_tests_exact v (L v) (D v) (mixed_trace_exact v) (norm v (hnE v hv)) (kl v hv)
      (χ v) (hχ v) (p v) (M v) (hM v) (bound v)
  let B : ∀ v, ℕ → SpectralTest (L v).D (L v).h :=
    fun v => if hv : v ∈ T then Bp v hv else Bl v
  obtain ⟨_,hpr,_⟩ := harmonic_spherical_enlarge E L D norm S sph
  let b := fun v => if v ∈ T then g v else μ v
  let Jv := fun (v : FinitePlace F) (x : (L v).D.Ω) =>
    if v ∈ T then (if ((D v).label x).1 = 0 then Gv v x else 0)
      else (if x ∈ S v then (1:ℝ) else 0)
  let J := fun (k : ℕ) (i : ι) (v : FinitePlace F) =>
    if v ∈ R then Jv v (component v k i) else 1
  let δ := fun n => η n + ∑ v ∈ T,
    satakeRadius (Ideal.absNorm v.maximalIdeal.asIdeal) ^ (2*(n+1))
  have hrad (v : FinitePlace F) := satake_radius (q:=(Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
    (by exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)
  have hsum (n : ℕ) : 0 ≤ ∑ v ∈ T,
      satakeRadius (Ideal.absNorm v.maximalIdeal.asIdeal) ^ (2*(n+1)) :=
    sum_nonneg fun v _ => pow_nonneg (hrad v).1 _
  have hδ : ∀ n, 0 ≤ δ n := fun n => add_nonneg (he n) (hsum n)
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ∑ v ∈ T,
        satakeRadius (Ideal.absNorm v.maximalIdeal.asIdeal) ^ (2*(n+1))) atTop
        (𝓝 (∑ v ∈ T, (0:ℝ))) :=
      tendsto_finset_sum T fun v _ =>
        (tendsto_pow_atTop_nhds_zero_of_lt_one (hrad v).1 (hrad v).2).comp
          (tendsto_atTop_mono (fun m => (by omega : m ≤ 2*(m+1))) tendsto_id)
    have h2 := ht.add h1
    simpa only [sum_const_zero,add_zero] using h2
  have hGv0 (v : FinitePlace F) (x : (L v).D.Ω) : 0 ≤ Gv v x :=
    div_nonneg (sq_nonneg _) (hM v).le
  have sel : ∀ k, ∀ i ∈ s k, (∏ v ∈ R, J k i v) = if i ∈ Ω k then G k i else 0 := by
    intro k i hi
    by_cases hΩ : i ∈ Ω k
    · rw [if_pos hΩ,← Finset.prod_sdiff hT]
      obtain ⟨_,hq⟩ := (packet k i).mp hΩ
      have e1 : (∏ v ∈ R \ T, J k i v) = 1 :=
        prod_eq_one fun v hv => by
          obtain ⟨hvR,hvT⟩ := mem_sdiff.mp hv
          simp only [J,Jv,if_pos hvR,if_neg hvT]
          exact if_pos (hq v)
      have e2 : (∏ v ∈ T, J k i v) = G k i :=
        prod_congr rfl fun v hv => by
          simp only [J,Jv,if_pos (hT hv),if_pos hv]
          exact if_pos ((sph v (hnE v hv) _).mp (hq v))
      rw [e1,e2,one_mul]
    · rw [if_neg hΩ]
      obtain ⟨had,hout⟩ := (ambient k i).mp hi
      have hex : ∃ v, ¬ Q v (twistPair (D v).label (twist v) (component v k i)) := by
        by_contra hall
        push_neg at hall
        exact hΩ ((packet k i).mpr ⟨had,hall⟩)
      obtain ⟨v,hv⟩ := hex
      have hvR : v ∈ R := by
        by_contra hvR
        exact hv ((sph v (fun h' => hvR (hE h')) _).mpr (hout v hvR))
      apply prod_eq_zero hvR
      by_cases hvT : v ∈ T
      · simp only [J,Jv,if_pos hvR,if_pos hvT]
        exact if_neg fun h0 => hv ((sph v (hnE v hvT) _).mpr h0)
      · simp only [J,Jv,if_pos hvR,if_neg hvT]
        exact if_neg hv
  have localTests : ∀ n k, ∀ i ∈ s k, ∀ v ∈ R,
      (0 ≤ (B v n).A (component v k i) ∧
        (B v n).A (component v k i) ≤ 1) ∧ |J k i v| ≤ 1 ∧
      ((Cc v).A (component v k i) = 0 ∨
        (Cc v).A (component v k i) = 1) ∧
      ((Cc v).A (component v k i) = 0 →
        (B v n).A (component v k i) = 0 ∧ J k i v = 0) ∧
      |(B v n).A (component v k i) - J k i v| ≤ δ n := by
    intro n k i _ v hvR
    simp only [hC,Set.mem_setOf_eq,J,if_pos hvR]
    by_cases hvT : v ∈ T
    · obtain ⟨hle,hAll,-,-⟩ := hBp v hvT
      have hx := hAll n (component v k i)
      simp only [B,Jv,dif_pos hvT,if_pos hvT]
      have hJ : 0 ≤ (if ((D v).label (component v k i)).1 = 0 then Gv v (component v k i) else 0) ∧
          (if ((D v).label (component v k i)).1 = 0 then Gv v (component v k i) else 0) ≤ 1 := by
        split
        next h0 => exact ⟨hGv0 v _,hle _ h0⟩
        next => exact ⟨le_refl _,zero_le_one⟩
      refine ⟨hx.1,by rw [abs_of_nonneg hJ.1]; exact hJ.2,by split <;> simp,?_,?_⟩
      · intro hz
        have hlab : ((D v).label (component v k i)).1 ≠ 0 := by
          intro h0
          rw [if_pos (by rw [h0]; exact Nat.zero_le _)] at hz
          exact one_ne_zero hz
        exact ⟨hx.2.1 hlab,if_neg hlab⟩
      · refine hx.2.2.trans ?_
        have hs1 := single_le_sum (f:=fun u : FinitePlace F =>
          satakeRadius (Ideal.absNorm u.maximalIdeal.asIdeal) ^ (2*(n+1)))
          (fun u _ => pow_nonneg (hrad u).1 _) hvT
        simp only [δ]
        linarith [he n]
    · have hx := approx v n (component v k i)
      have sub : S v ⊆ {x | ((D v).label x).1 ≤ max 2 (c₀ v+2*r v)} := subL v
      simp only [B,Jv,dif_neg hvT,if_neg hvT]
      refine ⟨hx.1,by split <;> simp,by split <;> simp,?_,?_⟩
      · intro hz
        have hxT : component v k i ∉ {x | ((D v).label x).1 ≤ max 2 (c₀ v+2*r v)} := by
          intro hxT
          have hxT' : ((D v).label (component v k i)).1 ≤ max 2 (c₀ v+2*r v) := hxT
          rw [if_pos hxT'] at hz
          exact one_ne_zero hz
        exact ⟨hx.2.1 hxT,if_neg (fun hs' => hxT (sub hs'))⟩
      · refine hx.2.2.trans ?_
        simp only [δ]
        linarith [hsum n]
  have hm : ∀ v ∈ R, Tendsto (fun n => ∫ x, (B v n).A x ∂(L v).pl)
      atTop (𝓝 (b v)) := by
    intro v _
    by_cases hv : v ∈ T
    · simp only [B,b,dif_pos hv,if_pos hv]
      exact (hBp v hv).2.2.1
    · simp only [B,b,dif_neg hv,if_neg hv]
      exact lim v
  have sub' : E ⊆ R \ T := fun v hv => mem_sdiff.mpr ⟨hE hv,fun h' => hnE v h' hv⟩
  have hprod : (∏ v ∈ R, b v) = (∏ v ∈ E, μ v) * ∏ v ∈ T, g v := by
    rw [← Finset.prod_sdiff hT]
    have e1 : (∏ v ∈ R \ T, b v) = ∏ v ∈ R \ T, μ v :=
      prod_congr rfl fun v hv => by simp only [b,if_neg (mem_sdiff.mp hv).2]
    have e2 : (∏ v ∈ T, b v) = ∏ v ∈ T, g v :=
      prod_congr rfl fun v hv => by simp only [b,if_pos hv]
    rw [e1,e2]
    exact congrArg (· * ∏ v ∈ T, g v) (hpr (R \ T) sub')
  have prime := fun p hp => (adjoint_base_primes R p hp).2.ne_top
  have capUnit : ∀ v ∈ R, ∀ x, 0 ≤ (Cc v).A x ∧ (Cc v).A x ≤ 1 := by
    intro v _ x
    rw [hC]
    split <;> simp
  have unit (n : ℕ) : ∀ v ∈ R, ∀ x, 0 ≤ (B v n).A x ∧ (B v n).A x ≤ 1 := by
    intro v _ x
    unfold B
    split
    next hv => exact ((hBp v hv).2.1 n x).1
    next => exact (approx v n x).1
  have main := (harmonic_weighted_approximation prime hK R mass rows.1 J
    (fun k i v => (Cc v).A (component v k i))
    (fun n k i v => (B v n).A (component v k i)) δ hδ hδ0 localTests b
    (fun n v => ∫ x, (B v n).A x ∂(L v).pl) hm (fun _ _ => True)
    ⟨_,rows.2 Cc capUnit⟩ (fun n => rows.2 (fun v => B v n) (unit n))).1
  rw [hprod] at main
  refine main.congr' (Eventually.of_forall fun k => ?_)
  have filt : (s k).filter (fun i => i ∈ Ω k) = Ω k := by
    ext i
    rw [mem_filter,and_iff_right_iff_imp]
    intro hi
    obtain ⟨had,hq⟩ := (packet k i).mp hi
    exact (ambient k i).mpr ⟨had,fun v hv => (sph v (fun h' => hv (hE h')) _).mp (hq v)⟩
  dsimp only
  conv_rhs => rw [← filt,sum_filter]
  exact sum_congr rfl fun i hi => by rw [sel k i hi,mul_ite,mul_zero]


theorem harmonic_unsigned_normalize (E : Finset P) (Ω : ℕ → Finset ι)
    (m : ℕ → ι → Finset P → ℝ) (scale : ℕ → ℝ)
    (transfer : ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ᶠ n in atTop, ∀ u : ι → ℂ,
      (∀ i ∈ Ω n, ‖u i‖ ≤ 1) →
        ‖(scale n:ℂ) * ∑ i ∈ Ω n, u i -
          ∑ i ∈ Ω n, u i * (m n i (adjointCutoff E R):ℂ)‖ < ε)
    (b : ℝ) (hb : 0 < b)
    (mass : ∀ᶠ R in atTop, Tendsto (fun n => ∑ i ∈ Ω n, m n i (adjointCutoff E R))
      atTop (𝓝 b))
    (f : ℕ → ι → ℝ) (bound : ∀ n, ∀ i ∈ Ω n, |f n i| ≤ 1) (a : ℝ)
    (weighted : ∀ᶠ R in atTop, Tendsto (fun n => ∑ i ∈ Ω n, m n i (adjointCutoff E R) * f n i)
      atTop (𝓝 (b * a))) :
    Tendsto (fun n => ∑ i ∈ Ω n, (1 / (Ω n).card : ℝ) * f n i) atTop (𝓝 a) := by
  have pass (g : ℕ → ι → ℝ) (hg : ∀ n, ∀ i ∈ Ω n, |g n i| ≤ 1) (c : ℝ)
      (lim : ∀ᶠ R in atTop, Tendsto (fun n => ∑ i ∈ Ω n, m n i (adjointCutoff E R) * g n i)
        atTop (𝓝 c)) :
      Tendsto (fun n => scale n * ∑ i ∈ Ω n, g n i) atTop (𝓝 c) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨R,hR,hlim⟩ := ((transfer (ε/2) (half_pos he)).and lim).exists
    filter_upwards [hR,Metric.tendsto_nhds.mp hlim (ε/2) (half_pos he)] with n hn near
    have small := hn (fun i => (g n i:ℂ)) (fun i hi => by simpa using hg n i hi)
    let y := ∑ i ∈ Ω n, m n i (adjointCutoff E R) * g n i
    have err : dist (scale n * ∑ i ∈ Ω n, g n i) y < ε/2 := by
      rw [Real.dist_eq,← Real.norm_eq_abs,← Complex.norm_real]
      simp only [y,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_sum]
      simpa only [mul_comm] using small
    exact (dist_triangle _ y _).trans_lt ((add_lt_add err near).trans_eq (add_halves ε))
  have total : Tendsto (fun n => scale n * (Ω n).card) atTop (𝓝 b) := by
    simpa using pass (fun _ _ => 1) (by simp) b (by simpa using mass)
  have div := (pass f bound _ weighted).div total hb.ne'
  rw [mul_div_cancel_left₀ _ hb.ne'] at div
  refine div.congr' ?_
  filter_upwards [total.eventually_const_lt hb] with n hn
  rw [Pi.div_apply,mul_div_mul_left _ _ (left_ne_zero_of_mul hn.ne'),← mul_sum]
  simp [div_eq_mul_inv,mul_comm]


/-- Pass to the full packet mean for every continuous test. The event in
the approximation lemma is taken to be the full packet itself. -/
theorem harmonic_unsigned_continuous
    (E : Finset P) (t : ∀ v, (L v).D.Ω → (L v).D.Ω)
    (Q : P → JointLabel → Prop) (r c : P → ℕ)
    (data : ∀ v, harmonicRelativeInput v (L v) (D v) (t v) (r v))
    (fixed : ∀ v p, Q v p → p.1.1 = c v ∨ p.2.1 = c v)
    (compatible : ∀ v ∈ E, ∃ x, Q v (twistPair (D v).label (t v) x))
    (norm : ∀ v ∉ E, (L v).D.μ ((D v).family.levels 0) = 1)
    (sph : ∀ v ∉ E, ∀ x, Q v (twistPair (D v).label (t v) x) ↔ ((D v).label x).1 = 0)
    (K : ℕ → ℝ) (hK : Tendsto K atTop atTop) (Ω : ℕ → Finset ι)
    (adm : ℕ → ι → Prop) (m : ℕ → ι → Finset P → ℝ)
    (packet : ∀ k i, i ∈ Ω k ↔ adm k i ∧ ∀ v,
      Q v (twistPair (D v).label (t v) (component v k i)))
    (products : ∀ᶠ R in atTop, ∃ s : ℕ → Finset ι,
      (∀ k i, i ∈ s k ↔ adm k i ∧
        ∀ v ∉ adjointCutoff E R, ((D v).label (component v k i)).1 = 0) ∧
      harmonicUnsignedTests L component (adjointCutoff E R) K s
        (fun k i => m k i (adjointCutoff E R)))
    (scale : ℕ → ℝ)
    (transfer : ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ᶠ n in atTop, ∀ u : ι → ℂ,
      (∀ i ∈ Ω n, ‖u i‖ ≤ 1) →
        ‖(scale n:ℂ) * ∑ i ∈ Ω n, u i -
          ∑ i ∈ Ω n, u i * (m n i (adjointCutoff E R):ℂ)‖ < ε) :
    ∀ T : Finset (FinitePlace F), Disjoint E T →
    ∀ θ : FinitePlace F → ℝ, (∀ w, |θ w| = 1) →
    let y : ℕ → ι → T → Set.Icc (-2:ℝ) 2 := fun n i w =>
      Set.projIcc (-2:ℝ) 2 (by norm_num)
        (θ w.val * harmonicEigen w.val (L w.val) (D w.val) (component w.val n i))
    let νT := Measure.pi fun w : T => harmonicModel (Ideal.absNorm w.val.maximalIdeal.asIdeal)
    IsProbabilityMeasure νT ∧
    ∀ f : C((T → Set.Icc (-2:ℝ) 2),ℝ),
      Tendsto (fun n => ∑ i ∈ Ω n, (1 / (Ω n).card:ℝ) * f (y n i)) atTop
        (𝓝 (∫ x, f x ∂νT)) := by
  intro T dis θ hθ y νT
  obtain ⟨hb,mass⟩ := harmonic_unsigned_masses L D component E t Q r c data fixed
    compatible norm sph K hK Ω adm m packet products
  let q := fun w : T => Ideal.absNorm w.val.maximalIdeal.asIdeal
  have hq : ∀ w, 2 ≤ q w := fun w =>
    NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.val.maximalIdeal
  haveI : ∀ w : T, IsProbabilityMeasure (harmonicModel (q w)) := fun w => harmonic_model_probability (hq w)
  refine ⟨inferInstance,?_⟩
  have coord (n i) (hi : i ∈ Ω n) (w : T) :
      (y n i w).val = θ w.val * harmonicEigen w.val (L w.val) (D w.val) (component w.val n i) := by
    have he : w.val ∉ E := fun hw => disjoint_left.mp dis hw w.property
    have hz := ((packet n i).mp hi).2 w.val
    have hz' := (sph w.val he _).mp hz
    have bd : |θ w.val * harmonicEigen w.val (L w.val) (D w.val) (component w.val n i)| ≤ 2 := by
      rw [abs_mul,hθ,one_mul]
      exact (harmonic_satake_coordinate w.val (L w.val) (D w.val) _ hz').1
    unfold y
    rw [Set.projIcc_of_mem _ (abs_le.mp bd)]
  have aux : ∀ᶠ R in atTop, T ⊆ adjointCutoff E R := by
    have all := (eventually_all_finset T).mpr
      (fun w _ => eventually_ge_atTop (adjointQ w))
    filter_upwards [all] with R hR
    intro w hw'
    exact (mem_sdiff.mp ((adjoint_cutoff_mem E R w).2.mpr
      ⟨fun he => disjoint_left.mp dis he hw',hR w hw'⟩)).1
  suffices all : ∀ f : C((T → Set.Icc (-2:ℝ) 2),ℝ),
      Tendsto (fun n => ∑ i ∈ Ω n, (1 / (Ω n).card:ℝ) * f (y n i)) atTop
        (𝓝 (1 * ∫ x, f x ∂νT)) by simpa only [one_mul] using all
  refine (harmonic_box_rescale Ω Ω (fun _ => Subset.rfl)
    (fun n _ => 1 / (Ω n).card) (fun _ _ _ => by positivity) y q hq 1 zero_le_one ?_).1
  intro p M hM bound
  let pol := fun w => if hw : w ∈ T then p ⟨w,hw⟩ else 1
  let B := fun w => if hw : w ∈ T then M ⟨w,hw⟩ else 1
  have hB : ∀ w, 0 < B w := by
    intro w
    unfold B
    split
    · exact hM _
    · exact zero_lt_one
  have hpol : ∀ w, ∀ a : ℝ, |a| ≤ 2 → (pol w).eval a ^ 2 ≤ B w := by
    intro w a ha'
    by_cases hw : w ∈ T
    · simpa only [pol,B,dif_pos hw] using bound ⟨w,hw⟩ a ha'
    · simp [pol,B,hw]
  let g := fun n i => ∏ w : T, ((p w).eval (y n i w : ℝ))^2 / M w
  have nn (n i) : 0 ≤ g n i := prod_nonneg fun w _ => div_nonneg (sq_nonneg _) (hM w).le
  have unit (n i) (_hi : i ∈ Ω n) : |g n i| ≤ 1 := by
    rw [abs_of_nonneg (nn n i)]
    exact prod_le_one (fun w _ => div_nonneg (sq_nonneg _) (hM w).le)
      fun w _ => (div_le_one (hM w)).mpr (bound w _ (abs_le.mpr (y n i w).property))
  rw [one_mul]
  let a := ∏ w : T, (∫ z : Set.Icc (-2:ℝ) 2, ((p w).eval (z : ℝ))^2
    ∂harmonicModel (q w)) / M w
  have law : Tendsto (fun n => ∑ i ∈ Ω n, (1 / (Ω n).card:ℝ) * g n i) atTop (𝓝 a) := by
    refine harmonic_unsigned_normalize E Ω m scale transfer _ hb mass g unit a ?_
    filter_upwards [aux,products] with R hT hR
    obtain ⟨s,ambient,rows⟩ := hR
    have result := harmonic_unsigned_polynomial L D component E t Q r c data fixed norm sph
      T dis θ hθ pol B hB hpol K hK adm subset_union_left hT ambient packet rows
    have prodT (f : FinitePlace F → ℝ) : (∏ w ∈ T, f w) = ∏ w : T, f w.val := by
      simpa only [attach_eq_univ] using (prod_attach T f).symm
    dsimp only at result
    simp only [prodT,pol,B,dif_pos (Subtype.property _)] at result
    refine result.congr' (Eventually.of_forall fun n => ?_)
    refine sum_congr rfl fun i hi => ?_
    simp only [g,coord n i hi]
    rfl
  refine ⟨law,?_⟩
  have ha : 0 ≤ a := ge_of_tendsto law (Eventually.of_forall fun n =>
    sum_nonneg fun i _ => mul_nonneg (by positivity) (nn n i))
  intro z hz
  change z < a / 4 at hz
  exact law.eventually_const_lt (show z < a by linarith)

end QuadraticTwists.Hilbert.Hecke
