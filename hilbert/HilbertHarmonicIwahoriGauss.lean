import HilbertHarmonicGaussNew
import HilbertHarmonicIwahoriGerm
import HilbertHarmonicFullDilation

/-! §22, lines 5100–5107. Evaluate the Gauss sum on the image of
the original newvector under the given determinant intertwiner. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 400000
variable {p : ℕ} [Fact p.Prime] {D : ℤ}
local notation "w" => harmonicRatPlace p
local notation "K" => ℚ_[p]
local notation "O" => ℤ_[p]
local notation "E" => Classical.choose (harmonic_completion (p:=p))
local notation "q" => rationalModulus D p
local notation "r" => rationalReduction D p
local notation "N" => harmonicShear D p

section
variable (L : TracePlace (harmonicRatPlace p) (mixedTraceChar (harmonicRatPlace p))
    (localExponent (differentIdeal ℤ (𝓞 ℚ)) (harmonicRatPlace p)))
    (J : MixedFamily (harmonicRatPlace p) L) (a σ : L.D.Ω)
    (hD : rationalFundamental D) (hp : p ∈ D.natAbs.primeFactors)
local notation "R" => harmonicRamifiedAction L σ hD hp
local notation "T" => harmonicOriginalMatrix L a
local notation "S" => harmonicSmoothDomain L.D a
local notation "A" => Matrix (Fin 2) (Fin 2) K

/-- The algebraic extension evaluates the entire unipotent orbit of the
newvector by the normalized additive character. -/
theorem harmonic_original_shear_value (irr : ∀ i, harmonicHilbertIrred L.D i) :
    ∃ f : L.D.X a →ₗ[ℂ] ℂ, ∀ t : K,
      f (T !![1,t;0,1] (oldVector (J.family.table a).table 0)) =
        L.ψ ((harmonicRamifiedEquiv p).symm t) := by
  have dil (i) (v : harmonicSmoothDomain L.D i) (u : (fieldAt w)ˣ) :=
    harmonic_full_dilation w L i irr u v
  obtain ⟨Λ,hΛ⟩ := harmonic_canonical_linear w L dil a
  obtain ⟨f,hf⟩ := Λ.exists_extend
  have extΛ (v : S) : f v = ttCanonical w L (L.P.W a v) 1 :=
    (DFunLike.congr_fun hf v).trans (hΛ v)
  let v : S := ⟨oldVector (J.family.table a).table 0,harmonic_original_smooth L J a⟩
  refine ⟨f,fun t => ?_⟩
  let x := (harmonicRamifiedEquiv p).symm t
  rw [harmonic_original_unipotent]
  refine (extΛ (harmonicSmoothTranslate L.D a (L.P.N x) v)).trans ?_
  obtain ⟨hn,B,ho,hu,he⟩ := harmonic_smooth_germ w L dil a v
  have hv : ttCanonical w L (L.P.W a v) 1 = 1 := harmonic_old_germ L J a
  rw [hv] at he
  have hl := (tt_character_lc w L).comp_continuous
    (show Continuous (fun y : fieldAt w => x*y) from continuous_const.mul continuous_id)
  refine tt_germ_value w L _ _ _ ⟨hn,B ∩ {y | L.ψ (x*y) = L.ψ x},
    ho.inter (hl.isOpen_fiber _),⟨hu,by simp⟩,?_⟩
  filter_upwards [he,L.P.action a x v] with y hy hd
  intro h
  rw [mul_comm y x,hy h.1,mul_one] at hd
  exact hd.trans h.2

theorem harmonic_gauss_actual [NeZero (rationalModulus D p)]
    (U : L.D.X a ≃ₗᵢ[ℂ] L.D.X σ)
    (inter : ∀ m : InvertibleAt w, ∀ y,
      L.D.ρ σ (L.H.e (projAt w m)) (U y) =
      harmonicPadicChar hD hp ((E).mapMatrix m.val).det •
        U (L.D.ρ a (L.H.e (projAt w m)) y))
    (irr : ∀ i, harmonicHilbertIrred L.D i) (ha : (J.label a).1 ≤ 1) :
    let z := U (oldVector (J.family.table a).table 0)
    harmonicIwahoriFixed (p:=p) R z ∧
      ∃ ℓ : L.D.X σ →ₗ[ℂ] ℂ, ∀ x : O, ℓ (R (N x) z) = ZMod.stdAddChar (r x) := by
  let v := oldVector (J.family.table a).table 0
  have hf := harmonic_original_iwahori L J a ha
  have tr := harmonic_original_intertwine L a σ hD hp U inter
  constructor
  · intro i j k l h hk
    have hdet : (!![(i:K),(j:K);(k:K),(l:K)] : A).det ≠ 0 := by
      rw [det_fin_two]
      change (i:K)*l - (j:K)*k ≠ 0
      exact PadicInt.coe_ne_zero.mpr h.ne_zero
    rw [tr _ hdet,hf _ _ _ _ h hk]
  obtain ⟨ψ,kernel,heq⟩ := harmonic_rational_kernel (p:=p) L.ψ
    (place_normalized_character w L (mixed_trace_exact w))
  have ker (t : O) : ψ (t:K) = 1 := (kernel _).mpr t.property
  have prim := harmonic_primitive_of_kernel (D:=D) ψ kernel
  obtain ⟨u,hu⟩ := harmonic_shear_unit (D:=D) ψ prim
  let B : A := !![(u.val:K),0;0,1]
  have fix : T B v = v := by
    simpa [B] using hf u.val 0 0 1 (by simp) (dvd_zero _)
  have conj (x : O) : B * N x = N (u.val*x) * B := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [B,harmonicShear,Matrix.mul_apply,Fin.sum_univ_two,mul_div_assoc]
  obtain ⟨f,hf⟩ := harmonic_original_shear_value L J a irr
  refine ⟨(f.comp (T B)).comp U.symm.toLinearEquiv.toLinearMap,fun x => ?_⟩
  change f (T B (U.symm (R (N x) (U v)))) = _
  rw [tr (N x) (by simp [harmonicShear,det_fin_two]),U.symm_apply_apply,
    ← Module.End.mul_apply,← map_mul,conj,map_mul,Module.End.mul_apply,fix]
  have ev (t : K) : f (T !![1,t;0,1] v) = ψ t := by
    rw [hf,← heq]
    exact congrArg ψ ((harmonicRamifiedEquiv p).apply_symm_apply t)
  unfold harmonicShear
  rw [ev,harmonic_shear_phase ψ ker _ hu]
end

variable (M : ∀ v : FinitePlace ℚ, TracePlace v (mixedTraceChar v)
    (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (J : ∀ v, MixedFamily v (M v)) (a σ : ∀ v, (M v).D.Ω)
    (hD : rationalFundamental D) (hp : p ∈ D.natAbs.primeFactors)
local notation "χ" => Classical.choose (rational_restriction_primitive hD hp)
local notation "η" => harmonicPadicChar hD hp
local notation "T" => harmonicRamifiedAction (M w) (σ w) hD hp
local notation "u" => harmonicAxisNew M J a w
local notation "z" => harmonicAxisNew M J σ w

theorem harmonic_gauss_actual_scalar [NeZero (rationalModulus D p)]
    (U : (M w).D.X (a w) ≃ₗᵢ[ℂ] (M w).D.X (σ w))
    (tw : ∀ m : InvertibleAt w, ∀ v, (M w).D.ρ (σ w) ((M w).H.e (projAt w m)) (U v) =
      η ((E).mapMatrix m.val).det • U ((M w).D.ρ (a w) ((M w).H.e (projAt w m)) v))
    (irr : ∀ i, harmonicHilbertIrred (M w).D i) (ha : ((J w).label (a w)).1 ≤ 1) :
    ((J w).label (σ w)).1 = 2 * rationalExponent D p ∧
    harmonicAxisW M J σ w = η (-1) • z ∧
    ∃ b : ℂ, χ (-1) * b ≠ 0 ∧ harmonicGaussVector T (U u) hD hp = b • z ∧
      U (∑ y : ZMod q, χ y • (M w).D.ρ (a w) (originalEquiv w (M w)
        (harmonicGaussShear (D:=D) ⟨p,hp⟩ y)) u) = (χ (-1) * b) • z := by
  obtain ⟨hf,ℓ,hℓ⟩ := harmonic_gauss_actual (M w) (J w) (a w) (σ w) hD hp U tw irr ha
  obtain ⟨hc,hs⟩ := harmonic_ramified_sign_of_model M J σ hD hp (irr _) (U u) hf ℓ hℓ
  exact ⟨hc,hs,harmonic_gauss_shear_new hD hp M J σ (a w) U tw u (irr _) hf ℓ hℓ⟩

end QuadraticTwists.Hilbert.Hecke
