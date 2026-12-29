import HilbertTestPacket
import HilbertMatrixTrace
import HilbertUpperUnfold

/-! WW with ambient continuous kernel, operator eigenrelations,
one-variable upper test integrals and open-cell matrix support. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset Oscillation
open scoped ComplexConjugate Classical nonZeroDivisors ENNReal
variable {ι F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "G" => (F × F)
local notation "V" => InfinitePlace F
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
attribute [local instance] adelicMeas adelicBorel fieldMeas planeAction localMeas localBorel
  localProper hHaar pairSigma pairInv

attribute [local instance] addA addAA rationalInv rationalConst rationalMeas axisAction axisConst axisMeas axisInv

set_option maxHeartbeats 5000000 in
theorem unfolded_matrix_ww (hf : FourierOne) (hj : BesselBounds) (v : V)
    (n : V → ℕ) (hn : ∀ j, 3 ≤ n j)
    {K ε D B : ℝ} (weight : ∏ j, ((n j:ℝ)+1) = K)
    (hk : 0 < K) (he : 0 < ε) (hu : ε < 1)
    {S : Set (Ideal (𝓞 F))} (r : Places S K → ℕ)
    (hm1 : 1 ≤ (Ideal.absNorm (idealIndex r):ℝ))
    (μ : Measure U) [SFinite μ] [μ.IsAddLeftInvariant]
    (s : Set U) (hdom : IsAddFundamentalDomain G (s ×ˢ s) (μ.prod μ))
    (axis : IsAddFundamentalDomain F s μ) [IsFiniteMeasure (μ.restrict s)]
    (vol : (μ.restrict s).real Set.univ = 1)
    (l : Finset ι) (A lam : ι → ℝ) (ρ : ι → ℂ) {β X : Type} [Fintype β] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (vec : ι → X) (op : X →ₗ[ℂ] X) (basis : OrthonormalBasis β ℂ X)
    {Y : Type} [TopologicalSpace Y] [MeasurableSpace (Y × Y)]
    (ω : Measure (Y × Y)) [ω.IsOpenPosMeasure]
    (point : U → Y) (phase : U → ℂ) (evalAt : Y → X →ₗ[ℂ] ℂ)
    (kernel : Y × Y → ℂ) (cont : Continuous kernel)
    (evalCont : ∀ v, Continuous (fun y => evalAt y v))
    (expansion : ∀ᵐ z ∂ω, kernel z = ∑ j, evalAt z.1 (op (basis j)) * conj (evalAt z.2 (basis j)))
    (Q : Places S K → Type)
    [∀ q, AddGroup (Q q)] [∀ q, MeasurableSpace (Q q)] [∀ q, MeasurableAdd (Q q)]
    (η : ∀ q, Measure (Q q)) [∀ q, (η q).IsAddLeftInvariant]
    (χ : ∀ q, Q q → ℂ) (c : Places S K → ℂ)
    (hχ : ∀ q x y, χ q (x+y) = χ q x * χ q y)
    (h0 : ∀ q, r q = 0 → c q = 1 ∧ (η q).real Set.univ = 1 ∧ ∀ x, χ q x = 1)
    (hcond : ∀ q a, 0 < a → r q = 2*a → ∃ x, χ q x ≠ 1)
    (u : Fˣ → U × U → ℂ)
    (bad : Finset (FinitePlace F)) (t : LocalTests F)
    (scale : FinitePlace F → ℝ≥0∞) (hu' : ∀ w ∉ bad, scale w = 1)
    (hc : ∀ w, scale w ≤ 1) (hp : ∀ w, scale w ≠ 0)
    (hm : μ (stdBox F) = ∏ w ∈ bad, scale w)
    (pres : ∀ x, ¬ (u x =ᵐ[μ.prod μ] fun _ => 0) →
      (∀ j, 0 < coords x j) ∧ testPacket μ n r bad t x (u x))
    (ψ : U → ℂ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hpψ : ∀ b : F, ψ (algebraMap F U b) = 1) (hnψ : ∃ y, ψ y ≠ 1)
    (H : Ideal (𝓞 F)) (hH : 0 < (Ideal.absNorm H:ℝ)) {Cu : ℝ} (hCu : 0 ≤ Cu)
    (unitψ : ∀ z, ‖ψ z‖ = 1) (f : Fˣ → U → ℂ) :
    let ev := fun x => phase x • evalAt (point x)
    let k := fun z : U × U => phase z.1 * conj (phase z.2) * kernel (point z.1,point z.2)
    let a := fun i => upperSeries ψ (f i) i
    let W := fun i x => ev x (vec i)
    let L := coverIdeal bad t.fixed
    let d := fun w => coverCost w (t.fixed w).indices (t.fixed w).B
    let C := ∏ w ∈ bad, max 1 (d w)
    let localTerm := fun q => c q * (if Even (r q) then ∫ x, χ q x ∂η q else 0)
    let m := (Ideal.absNorm (idealIndex r):ℝ)
    let Z := D * ∏ j, projMass (n j)
    let E := Real.exp (-2*Real.pi*Fintype.card V)
    let ν := μ.restrict s
    let M := fun x => ∫ z, ‖u x z‖ ∂μ.prod μ
    Z ≠ 0 →
    (∀ i ∈ l, (∫ x, W i x ∂ν) = ρ i * E) →
    (∀ i ∈ l, Integrable (W i) ν) →
    (∀ i ∈ l, ∀ j ∈ l, inner (𝕜 := ℂ) (vec i) (vec j) = if i = j then 1 else 0) →
    (∀ y, op y ∈ Submodule.span ℂ (vec '' (l : Set ι))) →
    (∀ i ∈ l, ∀ y, inner (𝕜 := ℂ) (vec i) (op y) =
      (↑(A i * lam i):ℂ) * inner (𝕜 := ℂ) (vec i) y) →
    (∀ i, Integrable (fun x => ψ (-x) * f i x) μ) →
    (∀ i, AEStronglyMeasurable (a i) (ν.prod ν)) →
    (∀ i, (∫ z, ‖f i z‖ ∂μ) ≠ 0 →
      (∀ j, 0 < coords i j) ∧ (i:F)⁻¹ ∈ (1:J)/(H:J) ∧
      ∃ g : V → ℝ → ℂ, (∀ j, AEStronglyMeasurable (g j) volume) ∧
        (∀ j (x : ℝ), ‖g j x‖ ≤ ((coords i j)⁻¹)^(((n j:ℝ)+1)/2) /
          ‖((1+(coords i j)⁻¹:ℝ):ℂ) + x*Complex.I‖^(n j+1)) ∧
        (∫ z, ‖f i z‖ ∂μ) ≤ Cu * massIntegral volume
          (fun y : V → ℝ => ∏ j, g j (y j))) →
    (∫ z, ψ (-z) * f 1 z ∂μ) =
      (↑(D*B):ℂ) * (∏ j, realUpper (n j)) * (∏ q, localTerm q) / (↑(Z*E*E):ℂ) →
    (∀ h : U, ∃ τ : U → U, MeasurePreserving τ ν ν ∧
      ∀ᵐ x ∂ν, ∃ b : F, τ x = x + h + algebraMap F U b) →
    (∀ᵐ z ∂ν.prod ν, k z / (↑(Z*E*E):ℂ) =
      (∑' i, a i z) + ∑' p : Fˣ × G, u p.1 (p.2 +ᵥ z)) →
    Summable M ∧
    |(∑ i ∈ l, mass Z (ρ i) * A i * lam i) - B * (if idealIndex r = ⊤ then 1 else 0)| ≤
      wwCost (Fintype.card V) (C*divisorCost F (ε/2)) (Ideal.absNorm L) (ε/2) * K^(-3+ε) * m^(3/2:ℝ) := by
  intro ev k a W L d C localTerm m Z E ν M hz hw hi orth ran eig hfi hmeas hbound hone rep split
  have un (i) := upper_unfold axis vol ψ (f i) ha hpψ unitψ (hfi i) i (hmeas i)
  refine matrix_ww_trace hf hj v n hn weight hk he hu r hm1 μ s hdom l A lam ρ vec op basis
    ev k Q η χ c hχ h0 hcond u bad t.fixed scale hu' hc hp hm
    (fun x hx => ⟨(pres x hx).1,test_packet (pres x hx).2⟩) ψ ha hpψ hnψ H hH hCu f
    hz hw hi ?_ orth ran eig (fun i => (un i).1) ?_ ((un 1).2.2 rfl |>.trans hone) rep split
  · have ec : Continuous (fun z : Y × Y =>
        ∑ j, evalAt z.1 (op (basis j)) * conj (evalAt z.2 (basis j))) :=
      continuous_finset_sum _ fun j _ => ((evalCont _).comp continuous_fst).mul
        (Complex.continuous_conj.comp ((evalCont _).comp continuous_snd))
    have eq := Measure.eq_of_ae_eq expansion cont ec
    apply Filter.Eventually.of_forall
    intro z
    unfold k ev
    rw [eq]
    dsimp only
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [LinearMap.smul_apply,smul_eq_mul,map_mul]
    ring
  intro i h
  have hb := (un i).2.1
  have hnz : (∫ z, ‖f i z‖ ∂μ) ≠ 0 := fun e =>
    h (le_antisymm (hb.trans_eq e) (integral_nonneg fun _ => norm_nonneg _))
  obtain ⟨ht,hh,g,hg,hg',hcost⟩ := hbound i hnz
  exact ⟨ht,hh,g,hg,hg',hb.trans hcost⟩

end QuadraticTwists.Hilbert.Hecke
