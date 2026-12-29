import HilbertHarmonicWeightedTrace
import HilbertHarmonicPolynomialMean
import HilbertHarmonicLocalQuarter

/-! §30, lines 6988–7019 (with §28, lines 6687–6710). Both parts of
(harm) with a product of normalized polynomial squares in the twisted
Hecke coordinates at finitely many places outside S₀ inserted. The
tests are the indicator approximants at the remaining places of the
cutoff and the polynomial convolution tests at the chosen places. They
vanish off the fixed conductor majorant, converge uniformly, and their
Plancherel means and signed means have the limits b_Ω∏ν_q(p²)/M and
its sign multiple. The trace rows are those of the cutoff for arbitrary
spectral tests. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset Polynomial QuadraticTwists.Moments
open QuadraticTwists.Arithmetic.Transfer QuadraticTwists.Typical
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

/-- The polynomial convolution tests with exact vanishing off the
spherical part, bounds on the limiting weight, and both mean limits. -/
theorem harmonic_polynomial_tests_exact {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d) (D : MixedFamily w L)
    (hc : BallConductor (F:=F) w τ d)
    (mass : L.D.μ (D.family.levels 0) = 1)
    (kl : ∀ r σ, ∀ v ∈ invariantSpace L.D (D.family.levels 0) σ,
      (∫ g, harmonicShell w L r g • L.D.ρ σ g v ∂L.D.μ) =
        (U r ((Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal) +
          (Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal))⁻¹) * D.x σ):ℂ) • v)
    (χ : ℝ) (hχ : |χ| = 1) (p : ℝ[X]) (M : ℝ) (hp : 0 < M)
    (bound : ∀ t : ℝ, |t| ≤ 2 → p.eval t ^ 2 ≤ M) :
    ∃ B : ℕ → SpectralTest L.D L.h,
    (∀ σ, (D.label σ).1 = 0 →
      (p.eval (χ * ((Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal) +
          (Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal))⁻¹) * D.x σ)))^2 / M ≤ 1) ∧
    (∀ m σ, (0 ≤ (B m).A σ ∧ (B m).A σ ≤ 1) ∧ ((D.label σ).1 ≠ 0 → (B m).A σ = 0) ∧
      |(B m).A σ - (if (D.label σ).1 = 0 then
        (p.eval (χ * ((Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal) +
          (Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal))⁻¹) * D.x σ)))^2 / M else 0)| ≤
        satakeRadius (Ideal.absNorm w.maximalIdeal.asIdeal) ^ (2*(m+1))) ∧
    Tendsto (fun m => ∫ σ, (B m).A σ ∂L.pl) atTop
      (𝓝 ((∫ t : Set.Icc (-2:ℝ) 2, (p.eval t.val)^2
        ∂harmonicModel (Ideal.absNorm w.maximalIdeal.asIdeal)) / M)) ∧
    Tendsto (fun m => ∫ σ, (B m).A σ * labelSign (D.label σ).2 ∂L.pl) atTop
      (𝓝 ((∫ t : Set.Icc (-2:ℝ) 2, (p.eval t.val)^2
        ∂harmonicModel (Ideal.absNorm w.maximalIdeal.asIdeal)) / M)) := by
  choose B hB using fun m : ℕ =>
    harmonic_polynomial_test w L D hc χ hχ p M hp bound (m+1) (Nat.succ_pos m)
  have hq : (1:ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  obtain ⟨hr,hr'⟩ := satake_radius hq
  have off (m σ) (hσ : (D.label σ).1 ≠ 0) : (B m).A σ = 0 := by
    rw [(hB m σ).1,if_neg hσ]
  have near (m σ) (hσ : (D.label σ).1 = 0) := by
    have h := (hB m σ).2.2.2
    rw [if_pos hσ] at h
    exact h
  have me (m) := harmonic_polynomial_mean_error w L D mass kl χ hχ p M
    (satakeRadius (Ideal.absNorm w.maximalIdeal.asIdeal) ^ (2*(m+1))) (B m) (off m) (near m)
  have hz : Tendsto (fun m : ℕ =>
      satakeRadius (Ideal.absNorm w.maximalIdeal.asIdeal) ^ (2*(m+1))) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').comp
      (tendsto_atTop_mono (fun m => (by omega : m ≤ 2*(m+1))) tendsto_id)
  have lim : Tendsto (fun m => ∫ σ, (B m).A σ ∂L.pl) atTop
      (𝓝 ((∫ t : Set.Icc (-2:ℝ) 2, (p.eval t.val)^2
        ∂harmonicModel (Ideal.absNorm w.maximalIdeal.asIdeal)) / M)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun m => by rw [Real.norm_eq_abs]; exact (me m).1) hz
  refine ⟨B,?_,fun m σ => ⟨(hB m σ).2.1,off m σ,(hB m σ).2.2.2⟩,lim,?_⟩
  · intro σ hs
    have hy : |χ * ((Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal) +
        (Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal))⁻¹) * D.x σ)| ≤ 2 := by
      rw [abs_mul,hχ,one_mul]
      exact (harmonic_satake_coordinate w L D σ hs).1
    exact (div_le_one hp).mpr (bound _ hy)
  simpa only [(me _).2] using lim

theorem harmonic_polynomial_trace_quarter {F ι : Type} [Field F] [NumberField F]
    {τ : ∀ v : FinitePlace F, fieldAt v → ℂ} {d : FinitePlace F → ℕ}
    (L : ∀ v, TracePlace v (τ v) (d v)) (D : ∀ v, MixedFamily v (L v))
    (component : ∀ v, ℕ → ι → (L v).D.Ω)
    (E : Finset (FinitePlace F)) (twist : ∀ v, (L v).D.Ω → (L v).D.Ω)
    (Q : FinitePlace F → JointLabel → Prop) (r c₀ : FinitePlace F → ℕ) (η : ℕ → ℝ)
    (ε : ℝ) (σ : FinitePlace F → ℝ) (adm : ℕ → ι → Prop)
    (hc₀ : ∀ v, BallConductor (F:=F) v (τ v) (d v))
    (he : ∀ n, 0 ≤ η n) (ht : Tendsto η atTop (𝓝 0))
    (tests : ∀ v n, localTestConclusion (L v).D (D v).label (L v).h
      (twist v) (r v) (c₀ v) (Q v) (η n))
    (norm : ∀ v ∉ E, (L v).D.μ ((D v).family.levels 0) = 1)
    (sph : ∀ v ∉ E, ∀ x, Q v (twistPair (D v).label (twist v) x) ↔ ((D v).label x).1 = 0)
    (hs : ∀ v ∈ E, ∀ x, Q v (twistPair (D v).label (twist v) x) →
      labelSign ((D v).label x).2 = σ v)
    (sign : ε * (∏ v ∈ E, σ v) = 1)
    (T : Finset (FinitePlace F)) (hdis : Disjoint E T)
    (kl : ∀ v ∈ T, ∀ k x, ∀ u ∈ invariantSpace (L v).D ((D v).family.levels 0) x,
      (∫ g, harmonicShell v (L v) k g • (L v).D.ρ x g u ∂(L v).D.μ) =
        (U k ((Real.sqrt (Ideal.absNorm v.maximalIdeal.asIdeal) +
          (Real.sqrt (Ideal.absNorm v.maximalIdeal.asIdeal))⁻¹) * (D v).x x):ℂ) • u)
    (χ : FinitePlace F → ℝ) (hχ : ∀ v, |χ v| = 1) (p : FinitePlace F → ℝ[X])
    (M : FinitePlace F → ℝ) (hM : ∀ v, 0 < M v)
    (bound : ∀ v, ∀ t : ℝ, |t| ≤ 2 → (p v).eval t ^ 2 ≤ M v)
    {κ A₀ δ₀ N : ℝ} (hκ : 0 < κ) (hd : 0 < δ₀) (hd' : δ₀ ≤ 1) (ha : 0 ≤ A₀)
    (count : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ A₀ * Y ^ (1 - δ₀))
    (hp : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - Real.log Y| ≤ N)
    (K h : ℕ → ℝ) (hK : Tendsto K atTop atTop) (hh : Tendsto h atTop atTop)
    {R : Finset (FinitePlace F)} (hE : E ⊆ R) (hT : T ⊆ R)
    {s Ω : ℕ → Finset ι} {mass : ℕ → ι → ℝ} {Z : ℕ → ι → ℂ}
    (ambient : ∀ k i, i ∈ s k ↔ adm k i ∧ ∀ v ∉ R, ((D v).label (component v k i)).1 = 0)
    (packet : ∀ k i, i ∈ Ω k ↔ adm k i ∧ ∀ v,
      Q v (twistPair (D v).label (twist v) (component v k i)))
    (rows : harmonicLocalRows L D component R κ ε K s Ω mass Z) :
    let μ := fun v => (L v).pl.real {x | Q v (twistPair (D v).label (twist v) x)}
    let g := fun v => (∫ t : Set.Icc (-2:ℝ) 2, ((p v).eval t.val)^2
        ∂harmonicModel (Ideal.absNorm v.maximalIdeal.asIdeal)) / M v
    let G := fun k i => ∏ v ∈ T,
      ((p v).eval (χ v * ((Real.sqrt (Ideal.absNorm v.maximalIdeal.asIdeal) +
        (Real.sqrt (Ideal.absNorm v.maximalIdeal.asIdeal))⁻¹) *
          (D v).x (component v k i))))^2 / M v
    Tendsto (fun k => ∑ i ∈ Ω k, mass k i * G k i) atTop
      (𝓝 ((∏ v ∈ E, μ v) * ∏ v ∈ T, g v)) ∧
    Lower (fun k => ∑ i ∈ harmonicFullEvent K h Ω Z k, mass k i * G k i)
      (((∏ v ∈ E, μ v) * ∏ v ∈ T, g v) / 4) := by
  intro μ g G
  let S := fun v => {x | Q v (twistPair (D v).label (twist v) x)}
  let Gv := fun (v : FinitePlace F) (x : (L v).D.Ω) =>
    ((p v).eval (χ v * ((Real.sqrt (Ideal.absNorm v.maximalIdeal.asIdeal) +
      (Real.sqrt (Ideal.absNorm v.maximalIdeal.asIdeal))⁻¹) * (D v).x x)))^2 / M v
  have hnE : ∀ v ∈ T, v ∉ E := fun v hv hE' => Finset.disjoint_left.mp hdis hE' hv
  choose Bl hBl using fun v => harmonic_local_limits v (L v) (D v) (hc₀ v)
    (twist v) (r v) (c₀ v) (Q v) η he ht (tests v)
  choose Cc hC using fun v => harmonic_packet_cutoff v (L v) (D v) (hc₀ v) (r v) (c₀ v)
  choose Bp hBp using fun (v : FinitePlace F) (hv : v ∈ T) =>
    harmonic_polynomial_tests_exact v (L v) (D v) (hc₀ v) (norm v (hnE v hv)) (kl v hv)
      (χ v) (hχ v) (p v) (M v) (hM v) (bound v)
  let B : ∀ v, ℕ → SpectralTest (L v).D (L v).h :=
    fun v => if hv : v ∈ T then Bp v hv else Bl v
  obtain ⟨_,hpr,sg⟩ := harmonic_spherical_enlarge E L D norm S sph
  obtain ⟨sgn,eq⟩ := sg σ hs
  let σ' := fun v => if v ∈ E then σ v else 1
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
  obtain ⟨pos,a,V,unit,euler,tr⟩ := rows
  have hΩs : ∀ k, Ω k ⊆ s k := by
    intro k i hi
    obtain ⟨had,hq⟩ := (packet k i).mp hi
    exact (ambient k i).mpr ⟨had,fun v hv => (sph v (fun h' => hv (hE h')) _).mp (hq v)⟩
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
      (0 ≤ (if hv : v ∈ R then (B v n).A (component v k i) else 1) ∧
        (if hv : v ∈ R then (B v n).A (component v k i) else 1) ≤ 1) ∧ |J k i v| ≤ 1 ∧
      ((if hv : v ∈ R then (Cc v).A (component v k i) else 1) = 0 ∨
        (if hv : v ∈ R then (Cc v).A (component v k i) else 1) = 1) ∧
      ((if hv : v ∈ R then (Cc v).A (component v k i) else 1) = 0 →
        (if hv : v ∈ R then (B v n).A (component v k i) else 1) = 0 ∧ J k i v = 0) ∧
      |(if hv : v ∈ R then (B v n).A (component v k i) else 1) - J k i v| ≤ δ n := by
    intro n k i _ v hvR
    simp only [dif_pos hvR,hC,J,if_pos hvR]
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
    · have hx := (hBl v).2.2.2.1 n (component v k i)
      have sub : S v ⊆ {x | ((D v).label x).1 ≤ max 2 (c₀ v+2*r v)} := (hBl v).2.1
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
  have hm : ∀ v ∈ R, Tendsto (fun n => if hv : v ∈ R then ∫ x, (B v n).A x ∂(L v).pl else 1)
      atTop (𝓝 (b v)) := by
    intro v hvR
    simp only [dif_pos hvR]
    by_cases hv : v ∈ T
    · simp only [B,b,dif_pos hv,if_pos hv]
      exact (hBp v hv).2.2.1
    · simp only [B,b,dif_neg hv,if_neg hv]
      exact (hBl v).2.2.2.2.1
  have hz : ∀ v ∈ R, Tendsto (fun n => if hv : v ∈ R then
      ∫ x, (B v n).A x * labelSign ((D v).label x).2 ∂(L v).pl else 1) atTop
      (𝓝 (σ' v * b v)) := by
    intro v hvR
    simp only [dif_pos hvR]
    by_cases hv : v ∈ T
    · simp only [B,b,σ',dif_pos hv,if_pos hv,if_neg (hnE v hv),one_mul]
      exact (hBp v hv).2.2.2
    · simp only [B,b,dif_neg hv,if_neg hv]
      exact (hBl v).2.2.2.2.2 (σ' v) (sgn v)
  have hsign : ε * (∏ v ∈ R, σ' v) = 1 := by rw [(eq R hE).1]; exact sign
  have sub' : E ⊆ R \ T := fun v hv => mem_sdiff.mpr ⟨hE hv,fun h' => hnE v h' hv⟩
  have hprod : (∏ v ∈ R, b v) = (∏ v ∈ E, μ v) * ∏ v ∈ T, g v := by
    rw [← Finset.prod_sdiff hT]
    have e1 : (∏ v ∈ R \ T, b v) = ∏ v ∈ R \ T, μ v :=
      prod_congr rfl fun v hv => by simp only [b,if_neg (mem_sdiff.mp hv).2]
    have e2 : (∏ v ∈ T, b v) = ∏ v ∈ T, g v :=
      prod_congr rfl fun v hv => by simp only [b,if_pos hv]
    rw [e1,e2]
    exact congrArg (· * ∏ v ∈ T, g v) (hpr (R \ T) sub')
  have hG : ∀ k, ∀ i ∈ Ω k, 0 ≤ G k i := fun k i _ => prod_nonneg fun v _ => hGv0 v _
  have main := harmonic_weighted_trace_cutoff R hκ hd hd' ha count hp K h hK hh Ω mass b Z G hG
    s J (fun k i v => if hv : v ∈ R then (Cc v).A (component v k i) else 1)
    (fun n k i v => if hv : v ∈ R then (B v n).A (component v k i) else 1) δ
    (fun n v => if hv : v ∈ R then ∫ x, (B v n).A x ∂(L v).pl else 1)
    (fun n v => if hv : v ∈ R then
      ∫ x, (B v n).A x * labelSign ((D v).label x).2 ∂(L v).pl else 1)
    ε σ' V pos hΩs sel hδ hδ0 localTests hm hsign hz euler a unit
    ⟨_,(tr (fun v _ => Cc v)).1⟩ (fun n => (tr (fun v _ => B v n)).1)
    (fun n => (tr (fun v _ => B v n)).2.1) (fun n => (tr (fun v _ => B v n)).2.2)
  rw [hprod] at main
  exact main

end QuadraticTwists.Hilbert.Hecke
