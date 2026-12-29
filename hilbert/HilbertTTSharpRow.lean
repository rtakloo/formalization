import HilbertTTUniformLaurent
import HilbertAdjointPacketSieve
import HilbertTTQuarterRegular
import HilbertMixedBPlusReal
import HilbertMixedEulerContinuation
import HilbertHarmonicTraceQuarter
import HilbertMollifierSpectralFirst

/-! §§24, 26, 28, lines 5455–5472, 5975–5988 and 6464–6487.
The paired geometric limit of the normalized double torus integral is
an explicit outstanding input. Both special cells have the same test
and weights as the regular remainder. Only the latter enters the
quarter blocks, with the divisor coefficient unchanged by extension
of its indexing set from the mollifier cutoff to the trace cutoff. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Filter Topology
open scoped Classical ComplexConjugate ENNReal
attribute [local instance] localMeas localBorel localProper hHaar
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000
variable {F ι : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "I" => Ideal (𝓞 F)
local notation "𝔇" => differentIdeal ℤ (𝓞 F)

theorem tt_sharp_divisor_extension {S : Set I} {X K : ℝ} (hx : X ≤ K)
    (u : Places S X → ℕ) (hu : idealIndex u ∈ awayIdeals S K) :
    tau (heckeExponents (S:=S) (K:=K) (idealIndex u)) = tau u := by
  let j : Places S X → Places S K := fun q =>
    ⟨q.val,q.property.1,q.property.2.1,q.property.2.2.1,q.property.2.2.2.trans hx⟩
  have hj : Function.Injective j := fun _ _ e => Subtype.ext
    (congrArg (fun q : Places S K => q.val) e)
  let r := Function.extend j u (fun _ => 0)
  have eq (q) : r (j q) = u q := hj.extend_apply _ _ _
  have hz (q) (hq : q ∉ univ.image j) : r q = 0 :=
    Function.extend_apply' _ _ _ (fun ⟨a,ha⟩ => hq (mem_image.mpr ⟨a,mem_univ _,ha⟩))
  have he : idealIndex r = idealIndex u := by
    unfold idealIndex
    rw [← prod_subset (subset_univ (univ.image j)) (fun q _ hq => by rw [hz q hq,pow_zero]),
      prod_image hj.injOn]
    exact prod_congr rfl fun q _ => by rw [eq]
  have h : idealIndex (heckeExponents (S:=S) (K:=K) (idealIndex u)) = idealIndex r :=
    (ww_away_index hu).trans he.symm
  have er := funext fun q => le_antisymm ((idealIndex_dvd _ _).mp (dvd_of_eq h) q)
    ((idealIndex_dvd _ _).mp (dvd_of_eq h.symm) q)
  rw [er,tau,tau,← prod_subset (subset_univ (univ.image j))
    (fun q _ hq => by simp [hz q hq]),prod_image hj.injOn]
  exact prod_congr rfl fun q _ => by rw [eq]

theorem tt_quarter_re {S : Set I} {K D η : ℝ} (R : I → ℂ)
    (h : quarterBlocks S K D η (fun m => ‖R m‖)) :
    quarterBlocks S K D η (fun m => (R m).re) := by
  intro X hx hu n hn
  refine le_trans (sum_le_sum fun m _ => ?_) (h X hx hu n hn)
  rw [abs_norm]
  exact div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (Real.sqrt_nonneg _)

theorem tt_sharp_real (E : Finset P) (n : V → ℕ)
    (s : Finset ι) (ρ : ι → ℂ) (A : ι → ℝ) (α : ι → P → ℂˣ)
    (ha : ∀ i ∈ s, ∀ w ∉ E, ‖(α i w : ℂ)‖ = 1)
    (L : ι → ℂ) (hl : ∀ i ∈ s, conj (L i) = L i) (m : I) :
    (spectralSum E n s ρ (fun i => (A i : ℂ))
      (fun i => wwEulerCoeff E (fun w => (α i w : ℂ)) m * L i ^ 2)).re =
    ∑ i ∈ s, (spectralMass E n (ρ i) * A i) * (L i).re ^ 2 * harmonicTraceCoeff E (α i) m := by
  rw [spectralSum,Complex.re_sum]
  refine sum_congr rfl fun i hi => ?_
  have him : (L i).im = 0 := by
    have e := congrArg Complex.im (hl i hi)
    rw [Complex.conj_im] at e
    linarith
  simp only [harmonicTraceCoeff,pow_two,Complex.mul_re,Complex.mul_im,Complex.ofReal_im,
    Complex.ofReal_re,him,first_euler_real E (α i) (ha i hi)]
  ring

theorem tt_sharp_packet (E : Finset P) (n l : V → ℕ) (hl : ∀ v, 2 ≤ l v)
    (s : Finset ι) (ρ : ι → ℂ) (A L : ι → ℝ) (a : ι → I → ℝ)
    (k B C : ℝ) (R : I → ℝ) :
    let K := ∏ v, 2*(l v:ℝ)
    (∀ X : ℝ, X ≤ K → X^2 ≤ K →
      sharpTTHyp (mixedPrimeSet E) X K k B C s (fun i => spectralMass E n (ρ i) * A i) L a R) →
    ∀ (θ : ℝ), 0 < θ → θ < 1/3 → ∀ b : ι → Finset P → ℝ,
    (∀ i ∈ s, A i ≠ 0 → b i E = ‖ρ i‖^2) →
    sharpTTHyp (mixedPrimeSet E) (K^θ) K k B C s
      (fun i => adjointMass (b i) (Real.sqrt (absDiscWW F) * ∏ v, projMass (n v)) E * A i)
      L a R := by
  intro K row θ _ hθ b hb
  have hk : 1 ≤ K := by
    simpa only [prod_const_one] using prod_le_prod (s:=univ)
      (f:=fun _ : V => (1:ℝ)) (g:=fun v => 2*(l v:ℝ))
      (fun _ _ => zero_le_one) (fun v _ => by
        have h : 2 ≤ (l v:ℝ) := by exact_mod_cast hl v
        change (1:ℝ) ≤ 2*(l v:ℝ)
        linarith)
  have hx : (K^θ)^2 ≤ K := by
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hk)]
    exact Real.rpow_le_self_of_one_le hk (by norm_num; linarith)
  intro u hu
  refine Eq.trans (sum_congr rfl ?_)
    (row _ (Real.rpow_le_self_of_one_le hk (by linarith)) hx u hu)
  intro i hi
  by_cases hz : A i = 0
  · simp only [hz,mul_zero,zero_mul]
  simp only [adjoint_packet_mass E n (b i) (ρ i) (hb i hi hz)]

variable [IsTotallyReal F]

theorem tt_scaled_main_real (r t d B x : ℝ) (C : ℂ) :
    (2 * (r : ℂ) * ((t : ℂ) / d) * ((B : ℂ) * x + C)).re =
      2*r*t/d * (B*x + C.re) := by
  rw [← Complex.ofReal_div,← Complex.ofReal_mul B x,
    show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,← Complex.ofReal_mul,← Complex.ofReal_mul,
    Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re,
    Complex.add_re,Complex.ofReal_re]
  ring

def ttPairedCells (E : Finset P) (U : Bool → Bool → E → ℂ → ℂ)
    (Z : ℂ → ℂ) (n l : V → ℕ) (K : ℝ) (a : I) (s : ℂ) : ℂ :=
  let Q := ttDivisorMellin (mixedPrimeSet E) K a
  ttLaurentPair E n l Z (ttGammaMellin n l 1) Q
    (ttBadMellin E U false false) (ttBadMellin E U false true) s +
  ttLaurentPair E n l Z (ttGammaMellin n l (archPhase n)) Q
    (ttBadMellin E U true false) (ttBadMellin E U true true) s

attribute [local instance] mixedIdeleMeas mixedIdeleBorel

theorem tt_sharp_row (E : Finset P)
    (cover : ∀ w : P, w.maximalIdeal.asIdeal ∣ 𝔇 → w ∈ E)
    (L : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent 𝔇 w))
    (D : ∀ w hw, MixedFamily w (L w hw))
    (μ : Measure ℝˣ) [μ.IsHaarMeasure]
    (hm : μ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (ν : ∀ w : P, Measure (fieldAt w)ˣ) [∀ w, (ν w).IsHaarMeasure]
    (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (U : Bool → Bool → E → ℂ → ℂ)
    (hd : ∀ i j w, DifferentiableAt ℂ (U i j w) 0)
    (hu : ∀ i j w, U i j w 0 = ttBadAtZero E mixedTraceChar L i w)
    (Z : ℂ → ℂ) (κ : ℝ) (hk : 0 < κ) (hz : Z 0 = κ) (hZ : DifferentiableAt ℂ Z 0)
    {η : ℝ} (he : 0 < η) :
    let S := mixedPrimeSet E
    let f := traceTests E mixedTraceChar L
    let M := fun v => if hv : v ∈ E then ∫ x, (L v hv).B.A x ∂(L v hv).pl else 1
    let W := fun v => if hv : v ∈ E then
      ∫ x, (L v hv).B.A x * labelSign ((D v hv).label x).2 ∂(L v hv).pl else 1
    ∃ J H : ℝ, 0 ≤ H ∧
    ∀ n l : V → ℕ, (∀ v, 3 ≤ n v) → (∀ v, n v + 1 = l v + l v) →
    let K := ∏ v, 2 * (l v:ℝ)
    let B := (∏ v ∈ E, M v) + (∏ v, (-1:ℝ)^((n v+1)/2)) * (∏ v ∈ E, W v)
    let R := ttRegularRemainder E S μ f ν (absDiscWW F) (zetaWW E) l
    ∃ C : ℝ, |C| ≤ J ∧ quarterBlocks S K H η (fun m => (R m).re) ∧
    ∀ (p : Finset ι) (component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω)
      (ρ : ι → ℂ) (α : ι → P → ℂˣ) (Lfin : ι → ℂ → ℂ)
      (φ : ι → TraceQuotient F → ℂ) (dm : Measure (mellinClass F)) [SFinite dm]
      (kernel : I → TraceQuotient F → TraceQuotient F → ℂ),
    let A := fun i => ∏ w ∈ E, if hw : w ∈ E then (L w hw).B.A (component w hw i) else 1
    let central := fun i => Lfin i (1/2)
    let lam := fun m i => wwEulerCoeff E (fun w => (α i w : ℂ)) m
    (∀ i ∈ p, ∀ w ∉ E, ‖(α i w : ℂ)‖ = 1) →
    (∀ i ∈ p, Differentiable ℂ (Lfin i) ∧ MixedEulerRay E (α i) (Lfin i)) →
    (∀ i ∈ p, Integrable (fun y => φ i (mellinPoint (F:=F) y)) dm) →
    (∀ i ∈ p, (∫ y, φ i (mellinPoint (F:=F) y) ∂dm) =
      ρ i * (spectralGamma l : ℂ) * central i) →
    (∀ m ∈ awayIdeals S K, ∀ x y, kernel m x y =
      ∑ i ∈ p, (A i : ℂ) * lam m i * (φ i x * conj (φ i y))) →
    (∀ m ∈ awayIdeals S K, Tendsto (fun z => ttPairedCells E U Z n l K m z + R m)
      (𝓝[≠] 0) (𝓝 ((∫ z, spectralAxisTT (kernel m) z ∂dm.prod dm) /
        (↑(spectralDen E n * spectralGamma l ^ 2) : ℂ)))) →
    (∀ X : ℝ, X ≤ K → X^2 ≤ K →
    sharpTTHyp S X K (excludedResidue (removedPrimeIdeals E) κ) B C p
      (fun i => spectralMass E n (ρ i) * A i) (fun i => (central i).re)
      (fun i => harmonicTraceCoeff E (α i)) (fun m => (R m).re)) ∧
    (∀ θ : ℝ, 0 < θ → θ < 1/3 → ∀ b : ι → Finset P → ℝ,
      (∀ i ∈ p, A i ≠ 0 → b i E = ‖ρ i‖^2) →
      sharpTTHyp S (K^θ) K (excludedResidue (removedPrimeIdeals E) κ) B C p
        (fun i => adjointMass (b i) (Real.sqrt (absDiscWW F) * ∏ v, projMass (n v)) E * A i)
        (fun i => (central i).re) (fun i => harmonicTraceCoeff E (α i)) (fun m => (R m).re)) := by
  intro S f M W
  have hf : ∀ w : E, IsLocallyConstant (f.test w.val) := by
    intro w
    unfold f
    rw [test_at E mixedTraceChar L w.val w.property]
    exact (L w.val w.property).B.smooth.1.comp_continuous (placeHomeo w.val _).continuous
  obtain ⟨J,special⟩ := tt_uniform_laurent E mixedTraceChar L
    (mixed_different_support E cover) U hd hu Z κ hk hz hZ
  obtain ⟨H,hH,regular⟩ := tt_quarter_regular E μ f ν mass hm hf he
  refine ⟨J,H,hH,?_⟩
  intro n l hn hl K B R
  have hl' (v) : 2 ≤ l v := by have := hn v; have := hl v; omega
  have even : ∀ v, Even (n v + 1) := fun v => ⟨l v,hl v⟩
  have hb : mixedBProduct E mixedTraceChar L false +
      archPhase n * mixedBProduct E mixedTraceChar L true = (B : ℂ) :=
    (mixed_bplus_real E mixedTraceChar L n even (fun w _ => mixed_trace_exact w) D).1
  obtain ⟨C,hC,lim⟩ := special n l hn hl
  refine ⟨C.re,(Complex.abs_re_le_norm C).trans hC,
    tt_quarter_re R (regular l hl').1,?_⟩
  intro p component ρ α Lfin φ dm inst kernel A central lam ha ray it ht kernelEq paired
  suffices row : ∀ X : ℝ, X ≤ K → X^2 ≤ K →
      sharpTTHyp S X K (excludedResidue (removedPrimeIdeals E) κ) B C.re p
        (fun i => spectralMass E n (ρ i) * A i) (fun i => (central i).re)
        (fun i => harmonicTraceCoeff E (α i)) (fun m => (R m).re) from
    ⟨row,tt_sharp_packet E n l hl' p ρ A _ _ _ B C.re _ row⟩
  intro X hx hx2 u hu'
  have real (i) (hi : i ∈ p) : conj (central i) = central i := by
    have h := mixed_ray_real E (α i) (ha i hi) (Lfin i) (ray i hi).1 (ray i hi).2 (1/2)
    simpa only [central,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using h
  let m := idealIndex u
  have hmem : m ∈ awayIdeals S K := by
    apply (awayIdeals_mem _).mpr
    refine ⟨prod_ne_zero_iff.mpr (fun q _ => pow_ne_zero _ q.property.1),
      hu'.trans hx2,?_⟩
    exact fun q hq => index_good u q hq (adjoint_base_primes E q hq).1 (adjoint_base_primes E q hq).2
  have htau := tt_sharp_divisor_extension hx u hmem
  have axes := (spectralAxes_TT E n hn p ρ (fun i => (A i : ℂ)) (lam m) φ (kernel m)
    (kernelEq m hmem) l (fun v => by have := hl' v; omega) dm central it ht real).2
  have hlim := (lim K m hmem).add_const (R m)
  have eq := tendsto_nhds_unique (paired m hmem) hlim
  rw [axes,htau,hb] at eq
  have re := congrArg Complex.re eq
  rw [tt_sharp_real E n p ρ A α ha central real m,Complex.add_re,
    show (Real.log (∏ v, 2 * (l v:ℝ)) : ℂ) - (Real.log (Ideal.absNorm m) : ℂ) / 2 =
      ((Real.log K - Real.log (Ideal.absNorm m) / 2 : ℝ) : ℂ) by
        rw [Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_ofNat],
    tt_scaled_main_real] at re
  exact re

end QuadraticTwists.Hilbert.Hecke
