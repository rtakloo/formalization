import HilbertHarmonicGaussCommon

/-! §22, line 5097. The canonical multiplied tuple and its positive Fourier coefficients. -/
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
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "Ω" => traceVolume (finitePGLHaar ℚ) ν
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) ν)
local notation "R" => traceRight (finitePGLHaar ℚ) ν
local notation "Q" => TraceQuotient ℚ
local notation "Λ" => MonoidHom.range (diagonalPGL ℚ)
local notation "G" => TraceGroup ℚ
open Finset IsDedekindDomain.HeightOneSpectrum
open Function.Periodic
local notation "q" => leftProjection Λ
section
variable {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (n : ℕ)
local notation "k" => (fun _ : InfinitePlace ℚ => 2*n+1)
local notation "V" => harmonicFiniteSmooth ν k
local notation "F" => harmonicRealization ν k
variable (x y : harmonicFiniteSmooth ν (fun _ => 2*n+1))
local notation "f" => harmonicUpperAxis n (F x)
local notation "g" => harmonicUpperAxis n (F y)
local notation "t" => harmonicUpperAxis n (harmonicFiniteGauss χ (F x))
local notation "τ" => gaussSum χ ZMod.stdAddChar

theorem harmonic_gauss_upper_realized (Ξ : G →* ℂ) (A : H ≃ₗᵢ[ℂ] H)
    (hc : Continuous Ξ) (sq : ∀ b, Ξ b ^ 2 = 1)
    (tr : ∀ b v, R b (A v) = Ξ b • A (R b v))
    (ψ : Q → ℂ) (hψ : Continuous ψ) (lift : ∀ b : G, ψ (q b) = Ξ b)
    (hm : ∀ v, ∀ᵐ b ∂Ω, A v b = ψ b * v b)
    (c : ℂ) (he : A (harmonicGaussLpVector ν χ x.val) = c • y.val) :
    (∀ b : Q, c * F y b = ψ b * harmonicFiniteGauss χ (F x) b) ∧
    ∀ w : ℂ, c * g w = t w := by
  have h := harmonic_gauss_smooth_realization ν k χ Ξ A hc sq tr ψ hψ hm x
  have ha : (⟨_,harmonic_gauss_smooth ν k χ Ξ A hc sq tr x⟩ : V) = c • y := Subtype.ext he
  rw [ha,map_smul] at h
  have hb (b : Q) : c * F y b = ψ b * harmonicFiniteGauss χ (F x) b := congrFun h b
  refine ⟨hb,?_⟩
  intro w
  by_cases hw : 0 < w.im
  · obtain ⟨b,heq⟩ := harmonic_lift_square w hw
    have e : ψ (q (harmonicRealLift (w-Complex.I))) = 1 := by rw [lift,heq,map_pow,sq]
    unfold harmonicUpperAxis
    rw [mul_left_comm,hb,e,one_mul]
  simp [harmonicUpperAxis,Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hw)]

theorem harmonic_gauss_expansion_coeff (hp : χ.IsPrimitive) (hq : χ.IsQuadratic)
    (N : Ideal (𝓞 ℚ)) (hv : x.val ∈ KLFixed ν (harmonicArchSpace ν k) N)
    (c : ℂ) (hn : c ≠ 0) (he : ∀ w : ℂ, c * g w = t w)
    (hf : harmonicAxisPositive f 1 ≠ 0) :
    c * harmonicAxisPositive g 1 = τ * harmonicAxisPositive f 1 ∧
    harmonicAxisPositive g 1 ≠ 0 ∧
    ∀ m : ℕ, 0 < m →
      c * harmonicAxisPositive g m = χ m * (τ * harmonicAxisPositive f m) ∧
      harmonicAxisPositive g m / harmonicAxisPositive g 1 =
        χ m * (harmonicAxisPositive f m / harmonicAxisPositive f 1) := by
  have per := harmonic_axis_period n (F x) N ((harmonic_realization_level ν k N x).mp hv)
  have hol := harmonic_upper_hol n (F x) (harmonic_realization_point ν k x)
  have hc := harmonic_strip_zero _ per (harmonic_upper_strip ν n x)
  obtain ⟨pt,ht,ct⟩ := harmonic_gauss_analytic χ n (F x) per hol hc
  have pg : Function.Periodic g 1 := fun w => mul_left_cancel₀ hn (by rw [he,he,pt])
  have hg := harmonic_upper_hol n (F y) (harmonic_realization_point ν k y)
  have cg := harmonic_strip_zero _ pg (harmonic_upper_strip ν n y)
  let b := fun i : ℕ => c * harmonicTaylor g i - harmonicTaylor t i
  have hb : b = 0 := by
    apply harmonic_translate_unique
    · simp [b,harmonicTaylor,cuspFunction_zero_of_zero_at_inf one_pos cg,
        cuspFunction_zero_of_zero_at_inf one_pos ct]
    intro w hw
    have hs := ((harmonic_taylor_expansion g pg hg cg w hw).mul_left c).sub
      (harmonic_taylor_expansion t pt ht ct w hw)
    rw [he,sub_self] at hs
    simpa only [b,sub_mul,mul_assoc] using hs
  have hs (m : ℕ) (hm : 0 < m) : c * harmonicAxisPositive g m = harmonicAxisPositive t m := by
    simpa only [harmonic_taylor_positive _ hm] using sub_eq_zero.mp (show b m = 0 from congrFun hb m)
  obtain ⟨h₁,h₂,h₃⟩ := harmonic_gauss_level_normalize χ n ν x N hv hp hq hf
  refine ⟨(hs 1 one_pos).trans h₁,right_ne_zero_of_mul ((hs 1 one_pos).trans_ne h₂),?_⟩
  intro m hm
  refine ⟨(hs m hm).trans (harmonic_gauss_coeff hp hq per hol hc pt ht ct m hm),?_⟩
  rw [← h₃ m hm,← hs m hm,← hs 1 one_pos,mul_div_mul_left _ _ hn]

end
variable {D : ℤ}
local notation "P" => FinitePlace ℚ
local notation "W" => harmonicRatPlace
variable (M : ∀ v : FinitePlace ℚ, TracePlace v (mixedTraceChar v)
    (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (J : ∀ v, MixedFamily v (M v)) (a σ : ∀ v, (M v).D.Ω)
set_option quotPrecheck false
local notation "X" => (fun v : P => (M v).D.X (a v))
local notation "Y" => (fun v : P => (M v).D.X (σ v))
local notation "u" => harmonicAxisNew M J a
local notation "z" => harmonicAxisNew M J σ
local notation "B" => D.natAbs.primeFactors
local notation "Q₀" => rationalModulus D
variable (hD : rationalFundamental D)
variable [NeZero D.natAbs] [∀ p : ↥D.natAbs.primeFactors, NeZero (rationalModulus D p)]
    [∀ p : ↥D.natAbs.primeFactors, Fact (Nat.Prime p.val)]
variable (E : Finset P) (sub : ∀ p ∈ D.natAbs.primeFactors, harmonicRatPlace p ∈ E)
local notation "L" => E \ (B).image W
local notation "i₀" => (fun p : ↥B => (⟨W p, sub p p.property⟩ : ↥E))
local notation "j₀" => (fun l : ↥L => (⟨l.val,(mem_sdiff.mp l.property).1⟩ : ↥E))
theorem harmonic_gauss_expansion (U : ∀ v : ↥E, X v ≃ₗᵢ[ℂ] Y v)
    (Φ : MultilinearMap ℂ (fun v : ↥E => X v) H)
    (act : ∀ (v : ↥E) (g : LocalPGL (fieldAt v.val)) (x : ∀ t : ↥E, X t),
      R (ttFiniteInsert v.val g,1) (Φ x) = Φ (Function.update x v
        ((M v).D.ρ (a v) (originalEquiv v.val (M v) g) (x v))))
    (N : Ideal (𝓞 ℚ))
    (lev : ∀ b ∈ KLLevelSet N, R (b,1) (Φ (fun v => u v)) = Φ (fun v => u v))
    (tw : ∀ (p : ↥B) (b : InvertibleAt (W p)) x,
      (M (W p)).D.ρ (σ (W p)) ((M (W p)).H.e (projAt (W p) b)) (U (i₀ p) x) =
        harmonicPadicChar hD p.property
          (((harmonic_completion (p:=p.val)).choose).mapMatrix b.val).det •
          U (i₀ p) ((M (W p)).D.ρ (a (W p)) ((M (W p)).H.e (projAt (W p) b)) x))
    (irr : ∀ p : ↥B, ∀ t, harmonicHilbertIrred (M (W p)).D t)
    (ha : ∀ p : ↥B, ((J (W p)).label (a (W p))).1 ≤ 1)
    (e : ↥L → ℤˣ)
    (un : ∀ (v : ↥L) (b : InvertibleAt v.val) x,
      (M v).D.ρ (σ v) ((M v).H.e (projAt v.val b)) (U (j₀ v) x) =
        harmonicRatUnram v.val (e v) b.val.det •
          U (j₀ v) ((M v).D.ρ (a v) ((M v).H.e (projAt v.val b)) x))
    (n : ℕ) (hn : N ≠ 0) (j : InfinitePlace ℚ)
    (x : harmonicFiniteSmooth ν (fun _ => 2*n+1))
    (hx : x.val = Φ (fun v => u v)) (hne : x.val ≠ 0)
    (law : ∀ p : ℕ, p.Prime → ∃ b d : ℂ,
      harmonicTranslateLaw (harmonicUpperAxis n (harmonicRealization ν (fun _ => 2*n+1) x)) p b d) :
    ∃ (χ : DirichletCharacter ℂ D.natAbs) (c : ℂ) (A : H ≃ₗᵢ[ℂ] H)
      (ψ : Q → ℂ) (y : harmonicFiniteSmooth ν (fun _ => 2*n+1)),
      χ.IsPrimitive ∧ χ.IsQuadratic ∧ (∀ i : ℕ, 0 < i → χ i = (rationalKronecker D i : ℂ)) ∧
      c ≠ 0 ∧ Continuous ψ ∧
      (∀ b : (AdeleRing (𝓞 ℚ) ℚ)ˣ, ψ (q (mellinRepresentative b)) =
        (harmonicIdeleClass hD j (b : mellinClass ℚ)).val) ∧
      (∀ v, ∀ᵐ b ∂Ω, A v b = ψ b * v b) ∧
      y.val = A (Φ (fun v => (U v).symm (z v))) ∧
      let F := harmonicRealization ν (fun _ => 2*n+1)
      let f := harmonicUpperAxis n (F x)
      let g := harmonicUpperAxis n (F y)
      (∀ b : Q, c * F y b = ψ b * harmonicFiniteGauss χ (F x) b) ∧
      (∀ w : ℂ, c * g w = harmonicUpperAxis n (harmonicFiniteGauss χ (F x)) w) ∧
      c * harmonicAxisPositive g 1 = gaussSum χ ZMod.stdAddChar * harmonicAxisPositive f 1 ∧
      harmonicAxisPositive g 1 ≠ 0 ∧
      ∀ i : ℕ, 0 < i →
        c * harmonicAxisPositive g i = (rationalKronecker D i : ℂ) *
          (gaussSum χ ZMod.stdAddChar * harmonicAxisPositive f i) ∧
        harmonicAxisPositive g i / harmonicAxisPositive g 1 =
          (rationalKronecker D i : ℂ) * (harmonicAxisPositive f i / harmonicAxisPositive f 1) := by
  let k := fun _ : InfinitePlace ℚ => 2*n+1
  obtain ⟨χ,c,hp,hq,hk,hc,_,smooth⟩ :=
    harmonic_gauss_common ν M J a σ hD E sub U Φ act N lev tw irr ha e un
  obtain ⟨Ξ,ψ,A,cont,sq,tor,_,hψ,lift,_,inv,hm,tr⟩ := harmonic_gauss_multiplier ν hD j
  obtain ⟨he,_,hy,_⟩ := smooth k Ξ A cont sq tr inv (hx ▸ x.property)
  let y : harmonicFiniteSmooth ν k := ⟨_,hy⟩
  have eq : A (harmonicGaussLpVector ν χ x.val) = c • y.val := by rw [hx]; exact he
  obtain ⟨pt,upper⟩ := harmonic_gauss_upper_realized ν χ n x y Ξ A cont sq tr ψ hψ lift hm c eq
  have hv : x.val ∈ KLFixed ν (harmonicArchSpace ν k) N :=
    ⟨x.property.1,by rw [hx]; exact lev⟩
  let v : KLFixed ν (harmonicArchSpace ν k) N := ⟨_,hv⟩
  have nz : v ≠ 0 := fun h => hne (congrArg Subtype.val h)
  have hf := harmonic_level_first ν n N hn v nz _ (harmonicRealization ν k x).continuous
    (harmonic_realization_ae ν k x) law
  obtain ⟨first,nonzero,coeff⟩ := harmonic_gauss_expansion_coeff ν χ n x y hp hq N hv c hc upper hf
  refine ⟨χ,c,A,ψ,y,hp,hq,hk,hc,hψ,fun b => (lift _).trans (tor b),hm,rfl,pt,upper,first,nonzero,?_⟩
  intro i hi
  rw [← hk i hi]
  exact coeff i hi

end QuadraticTwists.Hilbert.Hecke
