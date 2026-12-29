import HilbertHarmonicQuadraticRows
import HilbertHarmonicIndexedResidue

/-! §29, lines 6740–6757. The original adjoint lifts give the translated
Euler models and residues of the supplied Rankin functions. The deletion
scalar is determined before any norm law or choice of shell. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open QuadraticTwists.Hilbert.Density
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 200000

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst
  axisMeas axisInv hHaar trace_product_haar projMeas projBorel


attribute [local instance] localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
local notation "P" => FinitePlace F
local notation "m₀" => finitePGLHaar F
variable (E : Finset (FinitePlace F)) (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (Y₀ : ∀ w : FinitePlace F, HarmonicKirillovData w)
local notation "L" => (fun w => harmonicKirillovPlace w (Y₀ w))
variable (x : ∀ w, ι → (harmonicKirillovPlace w (Y₀ w)).D.Ω) (H : ℕ → InfinitePlace F → ℕ)
    (D : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y₀ w)))
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
local notation "adm" => (fun k i => harmonicArchAdmission η (Q i) (H k))
local notation "n₀" => (fun k j => 2*H k j-1)
local notation "α₀" => (fun (_ : ℕ) i w => harmonicClassAlpha w (L w) (D w) (x w i))
local notation "Z" => harmonicCompletedGerm F
local notation "Y" => AdeleRing (𝓞 F) F

/-- Extend the exceptional polynomials consistently across overlapping
indices. Recover the quotient and the selected deletion scalar on the
original rows, and the Euler and residue data on the image. -/
theorem harmonic_selected_residue {Λ : Type}
    (ξ : Measure (AdeleRing (𝓞 F) F)) (s : Set (AdeleRing (𝓞 F) F))
    (η₁ : Measure (TraceGroup F)) (μ : ∀ w : P, Measure (fieldAt w)ˣ)
    (hh₀ : ∀ k j, 2 ≤ H k j)
    (t : ∀ w, (L w).D.Ω → (L w).D.Ω)
    (r : P → ℕ) (hr : ∀ w ∉ E, r w = 0)
    (χ : mellinClass F →* ℂˣ) (hs : ∀ u, χ u ^ 2 = 1)
    (fc : ∀ y : Yˣ, adjointRayIdele r y → χ (y : mellinClass F) = 1)
    (V : ∀ v i, (L v).D.X i ≃ₗᵢ[ℂ] (L v).D.X (t v i))
    (inter : ∀ v a (m : InvertibleAt v) (y : Yˣ),
      (∀ j, 0 < (mellinRealUnit j y).val) → (mellinFiniteUnit v y).val = m.val.det →
      (∀ j : P, j ≠ v → mellinFiniteUnit j y = 1) →
      ∀ z, (L v).D.ρ (t v a) ((L v).H.e (projAt v m)) (V v a z) =
        (χ (y : mellinClass F)).val • V v a ((L v).D.ρ a ((L v).H.e (projAt v m)) z))
    (N : Ideal (𝓞 F)) (hN : N ≠ 0) (support : ∀ w : P, w.maximalIdeal.asIdeal ∣ N → w ∈ E)
    (γ : P → Bool) (e : P → Option Bool) (d : P → Option ℕ)
    (ρ : ℕ → Finset ι) (tw : ι → ι)
    (original : ∀ k i, i ∈ ρ k ↔ harmonicOriginal E (localExponent N) γ e d adm
        (fun w i => (D w).label (x w i)) (fun w i => (D w).label (t w (x w i))) k i)
    (classes : ∀ k i, adm k i → ∀ w, x w (tw i) = t w (x w i))
    (ht : Function.Involutive tw)
    (cusp : Λ → Prop) (central : Λ → ℝ → ℂ) (cond : Λ → ℝ)
    (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ)
    (criterion : ∀ B u, u ∈ family B ↔ cusp u ∧
      (∀ y : ℝ, 0 < y → central u y = 1) ∧ cond u ≤ B)
    (entire : ∀ B u, u ∈ family B → Differentiable ℂ (full u))
    (pol₀ : ℕ → ι → P → ℂ → ℂ) (other : ℕ → ι → ℂ → ℂ)
    (places : ℕ → ι → Finset P) (cost : ℕ → ι → P → ℝ)
    (lifts : ℕ → ι → Λ)
    (β : Λ → P × Fin 3 → ℂ)
    (satake : ∀ᶠ j in atTop, ∀ i ∈ ρ j, cusp (lifts j i) → ∀ w ∉ E,
      (Matrix.diagonal (fun l => β (lifts j i) (w,l))).charpoly =
        (Matrix.diagonal (harmonicSatakeThree (α₀ j i w))).charpoly)
    (bad₀ : ∀ᶠ j in atTop, ∀ i ∈ ρ j, cusp (lifts j i) → ∀ w ∈ E, ∀ z : ℂ,
      pol₀ j i w z = Polynomial.eval z (Matrix.diagonal (fun l => β (lifts j i) (w,l))).charpoly.reverse)
    (euler : ∀ u, cusp u → adjointFullRay (β u) (full u))
    (parameters₀ : ∀ᶠ k in atTop, ∀ i ∈ ρ k,
      E ⊆ places k i ∧
      (∀ w ∈ places k i, harmonicReciprocalWD χ hs w (cost k i w)
        (if w ∈ E then (localExponent N w : ℝ) else 0) (pol₀ k i w) (pol₀ k (tw i) w) (w ∈ E) (tw i ∈ ρ k)) ∧
      (¬ cusp (lifts k i) → Differentiable ℂ (other k i) ∧
        ∃ β' : P × Fin 3 → ℂ, adjointFullRay β' (other k i) ∧
          (∀ w ∉ E, (Matrix.diagonal (fun l => β' (w,l))).charpoly =
            (Matrix.diagonal (harmonicSatakeThree (α₀ k i w))).charpoly) ∧
          ∀ w ∈ E, ∀ z : ℂ, pol₀ k i w z =
            Polynomial.eval z (Matrix.diagonal (fun l => β' (w,l))).charpoly.reverse))
    (regular : ∀ᶠ j in atTop, ∀ i ∈ ρ j, cusp (lifts j i) →
      ∀ y : ℝ, 0 < y → central (lifts j i) y = 1)
    (R : ℕ → ι → ℂ → ℂ)
    (rankin : ∀ᶠ k in atTop, ∀ i ∈ ρ k,
      (∃ mr : MeromorphicAt (R k (tw i)) 1, mr.order = ((-1:ℤ) : WithTop ℤ)) ∧
      (∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
        R k (tw i) z = adjointCompleteZeta F z *
          (adjointGammaFactor (fun v => 2*H k v) z *
            (if cusp (lifts k i) then full (lifts k i) else other k i) z))) :
    ∃ pol : ℕ → ι → P → ℂ → ℂ,
      (∀ k, ∀ i ∈ ρ k, pol k i = pol₀ k i) ∧
    (∀ᶠ j in atTop, ∀ i ∈ ρ j, cusp (lifts j i) → ∀ w ∈ E, ∀ z : ℂ,
      pol j i w z = Polynomial.eval z (Matrix.diagonal (fun l => β (lifts j i) (w,l))).charpoly.reverse) ∧
    (∀ᶠ k in atTop, ∀ i ∈ ρ k,
      E ⊆ places k i ∧
      (∀ w ∈ places k i, harmonicPairedParameter w (cost k i w)
        (if w ∈ E then (localExponent N w : ℝ) else 0) (pol k i w) (pol k (tw i) w) (w ∈ E)) ∧
      (¬ cusp (lifts k i) → Differentiable ℂ (other k i) ∧
        ∃ β' : P × Fin 3 → ℂ, adjointFullRay β' (other k i) ∧
          (∀ w ∉ E, (Matrix.diagonal (fun l => β' (w,l))).charpoly =
            (Matrix.diagonal (harmonicSatakeThree (α₀ k i w))).charpoly) ∧
          ∀ w ∈ E, ∀ z : ℂ, pol k i w z =
            Polynomial.eval z (Matrix.diagonal (fun l => β' (w,l))).charpoly.reverse)) ∧
    (∀ᶠ k in atTop, ∀ i ∈ ρ k,
      let g := if cusp (lifts k i) then full (lifts k i) else other k i
      harmonicRankinQuotient (R k (tw i)) Z 1 =
        g 1 * adjointGammaFactor (fun v => 2*H k v) 1 ∧ g 1 ≠ 0) ∧
    (∀ᶠ k in atTop, ∀ i ∈ ρ k,
      let g := if cusp (lifts k i) then full (lifts k i) else other k i
      (∀ w ∈ E, pol k (tw i) w = pol₀ k i w) ∧
      harmonicRankinQuotient (R k (tw i)) Z 1 /
          adjointGammaFactor (fun v => 2*H k v-1+1) 1 *
          (∏ w ∈ E, harmonicDenAtOne (pol k (tw i)) w) =
        g 1 * ∏ w ∈ E, harmonicDenAtOne (pol₀ k i) w) ∧
    ∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw,
      harmonicIndexedEuler E H α₀ k i (harmonicScalarExtension (pol k i)) (R k i) 0 ∧
      limUnder (𝓝[≠] (1:ℂ)) (fun z => (z-1)*R k i z) / Complex.exp 0 =
        (idealClassResidue F : ℂ) * harmonicRankinQuotient (R k i) Z 1 := by
  let ok (k : ℕ) (p : ι → P → ℂ → ℂ) :=
    (∀ i ∈ ρ k, ∀ w ∈ E, p (tw i) w = pol₀ k i w) ∧
    ∀ i ∈ ρ k, ∀ w ∈ places k i, harmonicPairedParameter w (cost k i w)
      (if w ∈ E then (localExponent N w : ℝ) else 0) (p i w) (p (tw i) w) (w ∈ E)
  have eventual : ∀ᶠ k in atTop, ∃ p, (∀ i ∈ ρ k, p i = pol₀ k i) ∧ ok k p := by
    filter_upwards [parameters₀] with k hk
    exact harmonic_quadratic_assignment E (ρ k) tw ht (places k) (cost k)
      (fun w => localExponent N w) (pol₀ k) (fun i hi => (hk i hi).1)
      (fun i hi w hw => harmonic_reciprocal_wd χ hs w _ _ _ _ _ _ ((hk i hi).2.1 w hw))
  have all (k) : ∃ p, (∀ i ∈ ρ k, p i = pol₀ k i) ∧
      ((∃ q, (∀ i ∈ ρ k, q i = pol₀ k i) ∧ ok k q) → ok k p) := by
    by_cases h : ∃ q, (∀ i ∈ ρ k, q i = pol₀ k i) ∧ ok k q
    · obtain ⟨p,hp,hq⟩ := h
      exact ⟨p,hp,fun _ => hq⟩
    exact ⟨pol₀ k,fun _ _ => rfl,fun ex => (h ex).elim⟩
  choose pol keep extend using all
  have bad : ∀ᶠ j in atTop, ∀ i ∈ ρ j, cusp (lifts j i) → ∀ w ∈ E, ∀ z : ℂ,
      pol j i w z = Polynomial.eval z (Matrix.diagonal (fun l => β (lifts j i) (w,l))).charpoly.reverse := by
    filter_upwards [bad₀] with k hk
    intro i hi
    rw [keep k i hi]
    exact hk i hi
  have parameters : ∀ᶠ k in atTop, ∀ i ∈ ρ k,
      E ⊆ places k i ∧
      (∀ w ∈ places k i, harmonicPairedParameter w (cost k i w)
        (if w ∈ E then (localExponent N w : ℝ) else 0) (pol k i w) (pol k (tw i) w) (w ∈ E)) ∧
      (¬ cusp (lifts k i) → Differentiable ℂ (other k i) ∧
        ∃ β' : P × Fin 3 → ℂ, adjointFullRay β' (other k i) ∧
          (∀ w ∉ E, (Matrix.diagonal (fun l => β' (w,l))).charpoly =
            (Matrix.diagonal (harmonicSatakeThree (α₀ k i w))).charpoly) ∧
          ∀ w ∈ E, ∀ z : ℂ, pol k i w z =
            Polynomial.eval z (Matrix.diagonal (fun l => β' (w,l))).charpoly.reverse) := by
    filter_upwards [parameters₀,eventual] with k hk he
    intro i hi
    refine ⟨(hk i hi).1,(extend k he).2 i hi,?_⟩
    rw [keep k i hi]
    exact (hk i hi).2.2
  obtain ⟨tensorRows,quotient⟩ := harmonic_rankin_factorization E η Y₀ x H D Q
    hh₀ t r hr χ hs fc V inter N hN support γ e d ρ tw original classes ht
    cusp central cond family full criterion entire pol other places cost lifts β
    satake bad euler parameters regular R rankin
  refine ⟨pol,keep,bad,parameters,quotient,?_,?_⟩
  · filter_upwards [eventual,quotient] with k he hq
    intro i hi g
    have agree := (extend k he).1 i hi
    have prod : (∏ w ∈ E, harmonicDenAtOne (pol k (tw i)) w) =
        ∏ w ∈ E, harmonicDenAtOne (pol₀ k i) w := by
      refine prod_congr rfl fun w hw => ?_
      simp only [harmonicDenAtOne,agree w hw]
    have wt : (fun j => 2*H k j-1+1) = (fun j => 2*H k j) := by
      funext j
      have := hh₀ k j
      omega
    have ng : adjointGammaFactor (fun j => 2*H k j-1+1) 1 ≠ 0 :=
      (adjoint_arch_pole (n₀ k)).2
    rw [wt] at ng
    refine ⟨agree,?_⟩
    rw [(hq i hi).1,wt,prod,mul_div_cancel_right₀ _ ng]
  obtain ⟨mz,pole,zeta⟩ := harmonic_completed_germ F
  have unit (k i) (w : P) (_ : w ∉ E) : ‖(α₀ k i w : ℂ)‖ = 1 :=
    harmonic_class_alpha_norm w (L w) (D w) (x w i)
  obtain ⟨f,choice⟩ := harmonic_lift_entire E η Y₀ x H D Q t r hr χ hs fc V inter
    N hN support γ e d ρ tw original classes ht cusp central cond family full criterion
    entire lifts other pol
  have rows : ∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw,
      harmonicAdjointPolynomials E (pol k i) ∧
      Differentiable ℂ (f k i) ∧
      (∃ B : ℝ, ∀ t : ℝ, B < t → f k i t =
        (∏' w : {w : P // w ∉ E}, adjointEulerFactor w.val (α₀ k i w.val) t) *
        (∏ w ∈ E, pol k i w (adjointPrimePower w t))⁻¹) ∧
      (∃ mr : MeromorphicAt (R k i) 1, mr.order = ((-1:ℤ) : WithTop ℤ)) ∧
      (∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
        R k i z = harmonicTensorRankin E (n₀ k) (α₀ k i) (pol k i) z) := by
    filter_upwards [tensorRows,parameters,regular,satake,bad] with k hk hp hc hs₁ hb
    have src := choice k (by
      intro j hj
      refine ⟨fun h => ⟨hc j hj h,?_⟩,fun h => ?_⟩
      · exact harmonic_satake_det_ray E _ _ _ _ (unit k j) (hs₁ j hj h) (hb j hj h)
          (euler _ h)
      obtain ⟨df,β',hray,good,except⟩ := (hp j hj).2.2 h
      exact ⟨df,harmonic_satake_det_ray E _ β' _ _ (unit k j) good except hray⟩)
    intro i hi
    have rank := hk i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨sub,wd,_⟩ := hp j hj
    obtain ⟨_,_,_,dg,_,_,_,tr,_,_,_,_,_,_,img,_⟩ :=
      src j hj (places k j) (cost k j) sub wd
    exact ⟨img,dg,tr,rank⟩
  let A := fun k i => harmonicRankinQuotient (R k i) Z
  let B := fun k i (z : ℂ) => Complex.exp (0*z) * (Z z * A k i z)
  have sub : 𝓝[{z : ℂ | 1 < z.re}] 1 ≤ 𝓝[≠] (1 : ℂ) :=
    nhdsWithin_mono _ (fun z hz => show z ≠ 1 from fun e => by
      change 1 < z.re at hz
      simp [e] at hz)
  have paired := harmonic_twisted_residue E η ξ s L H α₀ x tw ρ η₁ (fun _ => Q)
    (fun _ => mixedRealUnitsMeasure) μ Z mz pole zeta pol f A (fun _ _ => 0) (by
      filter_upwards [rows] with k hk
      intro i hi
      obtain ⟨exc,hf,ray,⟨mr,pr⟩,tensor⟩ := hk i hi
      obtain ⟨hol,nz,eq⟩ := harmonic_quotient_regular (R k i) Z mr pr mz pole
      refine ⟨unit k i,exc,hf,ray,hol,nz,?_⟩
      filter_upwards [tensor,zeta,eq.filter_mono sub,self_mem_nhdsWithin] with z hz ez he hz'
      apply mul_right_cancel₀ he.1
      refine he.2.trans (Eq.trans ?_ (mul_comm _ _))
      rw [hz,ez]
      exact harmonic_tensor_factor E (n₀ k) (α₀ k i) (unit k i) (pol k i) exc
        (f k i) hf ray z hz')
  filter_upwards [paired,tensorRows] with k hp htens
  intro i hi
  obtain ⟨⟨mb,models,pb,factors⟩,_,res,_⟩ := hp i hi
  obtain ⟨⟨mr,pr⟩,_⟩ := htens i hi
  obtain ⟨_,_,eq⟩ := harmonic_quotient_regular (R k i) Z mr pr mz pole
  have same : ∀ᶠ z in 𝓝[≠] (1:ℂ), B k i z = R k i z := by
    filter_upwards [eq] with z he
    simp only [B,A,zero_mul,Complex.exp_zero,one_mul]
    exact (mul_comm _ _).trans he.2
  refine ⟨⟨mr,models,pr,?_⟩,?_⟩
  · filter_upwards [same.filter_mono sub,factors] with z hs₁ hf
    exact hs₁.symm.trans hf
  obtain ⟨b,_,hb⟩ := adjoint_simple_residue mb pb
  have hrank : Tendsto (fun z => (z-1)*R k i z) (𝓝[≠] (1:ℂ)) (𝓝 b) := by
    refine hb.congr' ?_
    filter_upwards [same] with z hz
    exact congrArg (fun u => (z-1)*u) hz
  refine Eq.trans ?_ res
  exact congrArg (fun x : ℂ => x / Complex.exp 0)
    (hrank.limUnder_eq.trans hb.limUnder_eq.symm)

end QuadraticTwists.Hilbert.Hecke
