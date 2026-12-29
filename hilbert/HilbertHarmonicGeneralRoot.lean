import HilbertHarmonicClassLift
import HilbertHarmonicTotallyRealClasses

/-! §29, lines 6897–6919. Twisting the original row over a totally
real field incurs no exceptional indices in the Satake comparison. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Filter Topology Asymptotics
open scoped Classical InnerProductSpace
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 300000
variable {F : Type} [Field F] [NumberField F]
section
variable (w : FinitePlace F) {τ : fieldAt w → ℂ} {d : ℕ}
  (L : TracePlace w τ d) (A : MixedFamily w L)
theorem harmonic_general_signed (hc : BallConductor w τ d)
    (i j : L.D.Ω) (ψ : fieldAt w →*₀ ℂ) (sq : ∀ x ≠ 0, ψ x ^ 2 = 1)
    (unit : ∀ x, ‖x‖ = 1 → ψ x = 1) (U : L.D.X i ≃ₗᵢ[ℂ] L.D.X j)
    (tw : ∀ m z, L.D.ρ j (L.H.e (projAt w m)) (U z) = ψ m.val.det • U (L.D.ρ i (L.H.e (projAt w m)) z))
    (hi : (A.label i).1 = 0) :
    let a := harmonicClassAlpha w L A i
    let b := harmonicClassAlpha w L A j
    (b:ℂ)+(b:ℂ)⁻¹ = ψ A.family.a * ((a:ℂ)+(a:ℂ)⁻¹) ∧
    ‖(a:ℂ)‖ = 1 ∧ (b = a ∨ b = -a ∨ b = a⁻¹ ∨ b = -a⁻¹) := by
  intro a b
  obtain ⟨hj,_,c,_,_,hu⟩ := harmonic_unramified_translates w L A i j ψ unit U tw
  rw [hi] at hj
  have hv : U (oldVector (A.family.table i).table 0) = c • oldVector (A.family.table j).table 0 := by simpa using hu 0
  obtain ⟨hn,_,hg⟩ := harmonic_gram_entry w L A hc i hi
  have hk := (harmonic_gram_entry w L A hc j hj).2.2
  let g := frickeRep w A.family.a A.family.ne 1
  have det : g.val.det = A.family.a := by simp [g,frickeRep,Matrix.det_fin_two]
  have coeff : (A.x j:ℂ) = ψ A.family.a * (A.x i:ℂ) := by
    apply mul_right_cancel₀ (inner_self_ne_zero (𝕜:=ℂ) |>.mpr hn)
    calc
      _ = ⟪U (oldVector (A.family.table i).table 0),L.D.ρ j (L.H.e (projAt w g)) (U (oldVector (A.family.table i).table 0))⟫_ℂ := by
        rw [← U.inner_map_map (oldVector (A.family.table i).table 0) (oldVector (A.family.table i).table 0),hv,map_smul,inner_smul_left,inner_smul_right,
          inner_smul_left,inner_smul_right,hk]
        ring
      _ = _ := by rw [tw,det,inner_smul_right,U.inner_map_map,hg,mul_assoc]
  have ha := harmonic_class_coordinate w L A i (harmonic_class_roots w L A i) hi
  have hb := harmonic_class_coordinate w L A j (harmonic_class_roots w L A j) hj
  have eq : (b:ℂ)+(b:ℂ)⁻¹ = ψ A.family.a * ((a:ℂ)+(a:ℂ)⁻¹) := by
    refine hb.2.2.2.trans (Eq.trans ?_ (congrArg (ψ A.family.a * ·) ha.2.2.2.symm))
    simp only [harmonicEigen,Complex.ofReal_mul,coeff]
    ring
  refine ⟨eq,ha.1,?_⟩
  rcases sq_eq_one_iff.mp (sq _ A.family.ne) with h|h
  · rw [h,one_mul] at eq
    rcases harmonic_reciprocal_trace a b eq.symm with h|h
    · exact Or.inl h
    exact Or.inr (Or.inr (Or.inl h))
  have neg : ((-a:ℂˣ):ℂ)+((-a:ℂˣ):ℂ)⁻¹ = (b:ℂ)+(b:ℂ)⁻¹ := by
    rw [eq,h]
    simp [neg_add,add_comm]
  rcases harmonic_reciprocal_trace (-a) b neg with h|h
  · exact Or.inr (Or.inl h)
  exact Or.inr (Or.inr (Or.inr (by simpa using h)))
end

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable trace_product_right
  trace_product_haar adelicMeas adelicBorel localMeas localBorel localProper hHaar mixedUnitBorel
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000
variable [IsTotallyReal F] [Countable F]
  (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "P" => FinitePlace F
local notation "Y" => AdeleRing (𝓞 F) F
local notation "μ" => finitePGLHaar F

theorem harmonic_totally_real_signed {ι : Type}
    (Q : ι → Submodule ℂ H) (ξ : Measure Y) (C : Set Y)
    (spec : HarmonicSpectrum (traceRight μ ν) (harmonicCuspSpace μ ν ξ C) Q)
    (χ : mellinClass F →* ℂˣ) (hs : ∀ u, χ u ^ 2 = 1)
    (E : Finset P) (n : P → ℕ) (hn : ∀ v ∉ E, n v = 0)
    (fc : ∀ y : Yˣ, adjointRayIdele n y → χ (y : mellinClass F) = 1)
    {τ : ∀ v : P, fieldAt v → ℂ} {d : P → ℕ}
    (M : ∀ v, TracePlace v (τ v) (d v))
    (hc : ∀ v, BallConductor v (τ v) (d v))
    (A : ∀ v, MixedFamily v (M v)) (t : ∀ v, (M v).D.Ω → (M v).D.Ω)
    (irr : ∀ v i, harmonicHilbertIrred (M v).D i)
    (V : ∀ v i, (M v).D.X i ≃ₗᵢ[ℂ] (M v).D.X (t v i))
    (inter : ∀ v a (m : InvertibleAt v) (y : Yˣ),
      (∀ j, 0 < (mellinRealUnit j y).val) → (mellinFiniteUnit v y).val = m.val.det →
      (∀ j : P, j ≠ v → mellinFiniteUnit j y = 1) →
      ∀ z, (M v).D.ρ (t v a) ((M v).H.e (projAt v m)) (V v a z) =
        (χ (y : mellinClass F)).val • V v a ((M v).D.ρ a ((M v).H.e (projAt v m)) z))
    (x : ∀ v, ι → (M v).D.Ω) (k : ℕ → InfinitePlace F → ℕ)
    (slices : ∀ v i n, harmonicArchAdmission ν (Q i) (k n) →
      harmonicHasSlice v (M v) μ ν (Q i) (x v i))
    (sep : ∀ v i b, ∀ T : (M v).D.X i ≃ₗᵢ[ℂ] (M v).D.X b,
      (∀ g z, (M v).D.ρ b g (T z) = T ((M v).D.ρ i g z)) → i = b) :
    let adm := fun n i => harmonicArchAdmission ν (Q i) (k n)
    let L := fun v i => (A v).label (x v i)
    let T := fun v i => (A v).label (t v (x v i))
    ∃ (tw : ι → ι) (f : TraceQuotient F → ℂ) (U : H ≃ₗᵢ[ℂ] H)
      (ψ : ∀ v : P, fieldAt v →*₀ ℂ),
      Continuous f ∧ Function.Involutive tw ∧ Function.Involutive U ∧
      (∀ i z, U z ∈ Q (tw i) ↔ z ∈ Q i) ∧
      (∀ z, ∀ᵐ y ∂traceVolume μ ν, U z y = f y * z y) ∧
      (∀ y : Yˣ, f (leftProjection (diagonalPGL F).range (mellinRepresentative y)) =
        (χ (y : mellinClass F)).val) ∧
      (∀ r i, adm r i → ∀ v, x v (tw i) = t v (x v i)) ∧
      (∀ n i, adm n i ↔ adm n (tw i)) ∧
      (∀ n i, adm n i → ∀ v, L v (tw i) = T v i) ∧
      (∀ r i, adm r i → ∀ v ∉ E, (L v (tw i)).1 = (L v i).1 ∧
        (labelSign (L v (tw i)).2 : ℂ) = ψ v (A v).family.a ^ (L v i).1 *
          (labelSign (L v i).2 : ℂ))
      ∧ ∀ (l : P → ℕ) (γ : P → Bool) (e : P → Option Bool) (δ : P → Option ℕ),
        (∀ v ∉ E, l v = 0) → ∀ r i, harmonicOriginal E l γ e δ adm L T r i →
        ∀ w ∉ E, let a := harmonicClassAlpha w (M w) (A w) (x w i)
        let b := harmonicClassAlpha w (M w) (A w) (x w (tw i))
        ‖(a:ℂ)‖ = 1 ∧ (b = a ∨ b = -a ∨ b = a⁻¹ ∨ b = -a⁻¹) := by
  intro adm L T
  obtain ⟨tw,f,U,ψ,hf,inv,iu,mem,mul,tor,_,unit,_,act,classes,arch,labels,prof⟩ :=
    harmonic_totally_real_classes ν Q ξ C spec χ hs E n hn fc M A t irr V inter x k slices sep
  refine ⟨tw,f,U,ψ,hf,inv,iu,mem,mul,tor,classes,arch,labels,prof,?_⟩
  intro l γ e δ hl r i hi w hw
  rw [classes r i hi.1 w]
  exact (harmonic_general_signed w (M w) (A w) (hc w) _ _ (ψ w) (act w).1
    (unit w hw) (V w (x w i)) ((act w).2 _) ((hi.2.1 w).trans (hl w hw))).2

omit [IsTotallyReal F] [Countable F] in
/-- Once the signed comparison holds on the original row, only the
dihedral set needs excluding. The second exceptional set is empty. -/
theorem harmonic_signed_image {ι Λ Χ : Type}
    (E : Finset (FinitePlace F)) (G : ℝ) (m : ℕ) (HD HX : ℝ)
    (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ)
    (K : ℝ) (Ω : Finset ι) (t : ι → ι) (inv : Function.Involutive t)
    (a : ι → FinitePlace F → ℂˣ)
    (signed : ∀ i ∈ Ω, ∀ w ∉ E, ‖(a i w:ℂ)‖ = 1 ∧
      (a (t i) w = a i w ∨ a (t i) w = -a i w ∨
        a (t i) w = (a i w)⁻¹ ∨ a (t i) w = -(a i w)⁻¹))
    (D : Finset ι) (X : Finset Χ) (lift : ι → Λ) (tw : Χ → ι → ι)
    (hd : (D.card:ℝ) ≤ HD * K^(1/16:ℝ)) (hx : (X.card:ℝ) ≤ HX)
    (member : ∀ i ∈ Ω \ D, lift i ∈ family (K^(2+1:ℝ)))
    (fiber : ∀ i ∈ Ω \ D, ∀ j ∈ Ω \ D, lift i = lift j → ∃ χ ∈ X, tw χ i = j)
    (analytic : ∀ i ∈ Ω \ D, ∃ R : FinitePlace F → ℂ → ℂ, let f := full (lift i)
      adjointDetModels E (fun w s => R w (adjointPrimePower w s)) ∧
      adjointDetRay E (a i) R f ∧
      (∃ c < Real.pi/3, ∃ B₁, f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓
        𝓟 (Complex.re ⁻¹' Set.Ioo (-1) 2)] fun z => Real.exp (B₁ * Real.exp (c * |z.im|))) ∧
      (∀ z : ℂ, z.re = 2 → ‖f z‖ ≤ K^G) ∧
      (∀ z : ℂ, z.re = -1 → ‖f z‖ ≤ K^G * (2+|z.im|)^m)) :
    adjointImageLift (Χ:=Χ) E G m HD HX 0 family full K Ω t a := by
  choose! R hr using analytic
  exact ⟨D,∅,X,lift,tw,a,R,hd,hx,by simp,inv,member,fiber,
    fun i hi _ => signed i (mem_sdiff.mp hi).1,hr⟩

end QuadraticTwists.Hilbert.Hecke
