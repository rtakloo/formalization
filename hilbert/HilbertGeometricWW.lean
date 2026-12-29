import HilbertPacketPullback

/-! §25. WW from a single scalar-invariant test after fixed conjugation.
The geometric input is the ordinary kernel on the tested pair and its
summability. The Bruhat split is proved, including the reflection in the
open term. The local test presentation is for the unreflected variables.
The spectral expansion is needed only a.e. on the ambient space. -/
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

set_option maxHeartbeats 7000000 in
theorem geometric_ww (hf : FourierOne) (hj : BesselBounds) (v : V)
    (n : V → ℕ) (hn : ∀ j, 3 ≤ n j)
    {K ε D B : ℝ} (weight : ∏ j, ((n j:ℝ)+1) = K)
    (hk : 0 < K) (he : 0 < ε) (hu : ε < 1)
    {S : Set (Ideal (𝓞 F))} (r : Places S K → ℕ)
    (hm1 : 1 ≤ (Ideal.absNorm (idealIndex r):ℝ))
    (μ : Measure U) [SFinite μ] [μ.IsAddHaarMeasure] [μ.Regular]
    (s : Set U) (hdom : IsAddFundamentalDomain G (s ×ˢ s) (μ.prod μ))
    (axis : IsAddFundamentalDomain F s μ) [IsFiniteMeasure (μ.restrict s)]
    (vol : (μ.restrict s).real Set.univ = 1)
    (l : Finset ι) (A lam : ι → ℝ) (ρ : ι → ℂ) {β X : Type} [Fintype β] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (vec : ι → X) (op : X →ₗ[ℂ] X) (basis : OrthonormalBasis β ℂ X)
    {Y : Type} [TopologicalSpace Y] [MeasurableSpace (Y × Y)]
    (ω : Measure (Y × Y)) [ω.IsOpenPosMeasure]
    (point : U → Y) (evalAt : Y → X →ₗ[ℂ] ℂ)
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
    (test : Matrix (Fin 2) (Fin 2) U → ℂ) (scalar : scalarFixed test)
    (bad : Finset (FinitePlace F)) (t : LocalTests F)
    (scale : FinitePlace F → ℝ≥0∞) (hu' : ∀ w ∉ bad, scale w = 1)
    (hc : ∀ w, scale w ≤ 1) (hp : ∀ w, scale w ≠ 0)
    (hm : μ (stdBox F) = ∏ w ∈ bad, scale w)
    (ψ : U → ℂ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hpψ : ∀ b : F, ψ (algebraMap F U b) = 1) (hnψ : ∃ y, ψ y ≠ 1)
    (H : Ideal (𝓞 F)) (hH : 0 < (Ideal.absNorm H:ℝ)) {Cu : ℝ} (hCu : 0 ≤ Cu)
    (unitψ : ∀ z, ‖ψ z‖ = 1) :
    let Z := D * ∏ j, projMass (n j)
    let E := Real.exp (-2*Real.pi*Fintype.card V)
    let f := upperOrbital test (↑(Z*E*E):ℂ)
    let u := openOrbital ψ test (↑(Z*E*E):ℂ)
    let phase := fun x => conj (ψ x)
    let ev := fun x => phase x • evalAt (point x)
    let a := fun i => upperSeries ψ (f i) i
    let W := fun i x => ev x (vec i)
    let L := coverIdeal bad t.fixed
    let d := fun w => coverCost w (t.fixed w).indices (t.fixed w).B
    let C := ∏ w ∈ bad, max 1 (d w)
    let localTerm := fun q => c q * (if Even (r q) then ∫ x, χ q x ∂η q else 0)
    let m := (Ideal.absNorm (idealIndex r):ℝ)
    let ν := μ.restrict s
    let M := fun x => ∫ z, ‖u x (reflectPlane z)‖ ∂μ.prod μ
    (∀ x, ¬ (u x =ᵐ[μ.prod μ] fun _ => 0) →
      (∀ j, 0 < coords x j) ∧ testPacket μ n r bad t x (u x)) →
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
    (∀ᵐ z ∂ν.prod ν, Summable (geometricTerm test scalar z) ∧
      kernel (point z.1,point z.2) = ∑' g, geometricTerm test scalar z g) →
    Summable M ∧
    |(∑ i ∈ l, mass Z (ρ i) * A i * lam i) - B * (if idealIndex r = ⊤ then 1 else 0)| ≤
      wwCost (Fintype.card V) (C*divisorCost F (ε/2)) (Ideal.absNorm L) (ε/2) * K^(-3+ε) * m^(3/2:ℝ) := by
  intro Z E f u phase ev a W L d C localTerm m ν M pres hz hw hi orth ran eig hfi hmeas hbound hone rep split
  have un (i) := upper_unfold axis vol ψ (f i) ha hpψ unitψ (hfi i) i (hmeas i)
  letI : ∀ w : FinitePlace F, MeasureSpace (pairAt w) := planeSpace scale
  letI : ∀ w : FinitePlace F, SigmaFinite (volume : Measure (pairAt w)) :=
    fun w => scaled_sigma scale (fun j => ((hc j).trans_lt ENNReal.one_lt_top).ne) w
  have hR := plane_reflect μ
  have packet (x : Fˣ) (hx : ¬ ((u x ∘ reflectPlane) =ᵐ[μ.prod μ] fun _ => 0)) :
      (∀ j, 0 < coords x j) ∧ detSupport L r x ∧
      localPacket pairAt (μ.prod μ) n r bad d x (u x ∘ reflectPlane) := by
    have hnz : ¬ (u x =ᵐ[μ.prod μ] fun _ => 0) :=
      fun h => hx (hR.quasiMeasurePreserving.ae h)
    obtain ⟨pos,pr⟩ := pres x hnz
    obtain ⟨det,loc⟩ := adelic_packet hu' hc hp hm hnz (matrix_packet scale hnz (test_packet pr))
    exact ⟨pos,det,packet_pullback pairAt loc hR⟩
  let k := fun z : U × U => phase z.1 * conj (phase z.2) * kernel (point z.1,point z.2)
  have hsplit : ∀ᵐ z ∂ν.prod ν, k z / (↑(Z*E*E):ℂ) =
      (∑' i, a i z) + ∑' p : Fˣ × G, u p.1 (reflectPlane (p.2 +ᵥ z)) := by
    filter_upwards [split] with z hz'
    unfold k
    rw [hz'.2]
    exact twisted_geometric_split ψ ha hpψ unitψ test scalar _ z hz'.1
  refine local_ww_trace («G» := G) hf hj v n hn L weight hk (cover_positive bad t.fixed) he hu
    r hm1 μ s hdom l A lam ρ W k Q η χ c hχ h0 hcond (fun x => u x ∘ reflectPlane)
    pairAt bad d packet univ (fun j x => ev x (basis j)) (fun j x => ev x (op (basis j)))
    (fun i j => basis.repr (vec i) j) H hH hCu a hz hw hi ?_
    (fun j _ => basis_action l vec op A lam orth ran eig basis ev j)
    (fun i _ => basis_line (vec i) basis ev) (fun i => (un i).1) ?_
    ((un 1).2.2 rfl |>.trans hone)
    (fun i h => upper_character ψ (f i) ha hpψ hnψ rep i h) hsplit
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
