import HilbertWWDivision
import HilbertPacketPullback

/-! §§24–25. WW for every integral ideal in the stated range.
The inputs specify the raw local product, before the division, without
positivity, cylinder, or normalized presentation hypotheses. The
diagonal prefactor is √D Z_S and the character on the first coefficient
is conjugated. The conclusion retains the stronger m^(3/2) bound. -/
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

set_option maxHeartbeats 9000000 in
theorem raw_product_ww (hf : FourierOne) (hj : BesselBounds) (v : V)
    (n : V → ℕ) (hn : ∀ j, 3 ≤ n j)
    {K ε B : ℝ} (weight : ∏ j, ((n j:ℝ)+1) = K)
    (he : 0 < ε) (hu : ε < 1)
    {S : Set (Ideal (𝓞 F))} (bad : Finset (FinitePlace F))
    (bad_eq : ∀ w : FinitePlace F, w ∈ bad ↔ w.maximalIdeal.asIdeal ∈ S)
    (I : Ideal (𝓞 F)) (hl : 1 ≤ (Ideal.absNorm I:ℝ)) (hiK : (Ideal.absNorm I:ℝ) ≤ K)
    (coprime : ∀ w : FinitePlace F, w ∈ bad → ¬ w.maximalIdeal.asIdeal ∣ I)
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
    (h0 : ∀ q, heckeExponents I q = 0 → c q = 1 ∧ (η q).real Set.univ = 1 ∧ ∀ x, χ q x = 1)
    (hcond : ∀ q : Places S K, ∀ a, 0 < a → heckeExponents I q = 2*a → ∃ x, χ q x ≠ 1)
    (test : Matrix (Fin 2) (Fin 2) U → ℂ) (scalar : scalarFixed test)
    (t : LocalTests F) (τ : ∀ w : FinitePlace F, pairAt w → ℂ)
    (hτ : ∀ w, Continuous (τ w) ∧ ∀ z, ‖τ w z‖ = 1)
    (hτ0 : ∀ w ∉ bad, ∀ z, integralPair w z → τ w z = 1)
    (hbad : ∀ w ∉ bad, localExponent (differentIdeal ℤ (𝓞 F)) w = 0)
    (hm : μ (stdBox F) = ∏ w ∈ bad, differentScale (localExponent (differentIdeal ℤ (𝓞 F))) w)
    (ψ : U → ℂ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hpψ : ∀ b : F, ψ (algebraMap F U b) = 1) (hnψ : ∃ y, ψ y ≠ 1)
    (H : Ideal (𝓞 F)) (hH : 0 < (Ideal.absNorm H:ℝ)) {Cu : ℝ} (hCu : 0 ≤ Cu)
    (unitψ : ∀ z, ‖ψ z‖ = 1) :
    let r := heckeExponents (S:=S) (K:=K) I
    let D := Real.sqrt (absDiscWW F) * zetaWW bad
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
    let m := (Ideal.absNorm I:ℝ)
    let ν := μ.restrict s
    let M := fun x => ∫ z, ‖u x (reflectPlane z)‖ ∂μ.prod μ
    (∀ x : Fˣ, ∀ᵐ z ∂μ.prod μ, ψ (z.1+z.2) *
      test (openMatrix z.1 z.2 (algebraMap F U (x:F))) = rawOpen n r bad t τ x z) →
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
    |(∑ i ∈ l, mass Z (ρ i) * A i * lam i) - B * (if I = ⊤ then 1 else 0)| ≤
      wwCost (Fintype.card V) (C*divisorCost F (ε/2)) (Ideal.absNorm L) (ε/2) * K^(-3+ε) * m^(3/2:ℝ) := by
  intro r D Z E f u phase ev a W L d C localTerm m ν M raw hw hi orth ran eig hfi hmeas hbound hone rep split
  let scale := differentScale (localExponent (differentIdeal ℤ (𝓞 F)))
  have hu' (w) (hw : w ∉ bad) : scale w = 1 := by simp [scale,differentScale,hbad w hw]
  have hc (w) : scale w ≤ 1 := (different_range _ w).2
  have hp (w) : scale w ≠ 0 := (different_range _ w).1
  have hk := (zero_lt_one.trans_le hl).trans_le hiK
  have index : idealIndex r = I := full_index hl hiK (fun w h => coprime w ((bad_eq w).mpr h))
  have hm1 : 1 ≤ (Ideal.absNorm (idealIndex r):ℝ) := by rw [index]; exact hl
  have hz : Z ≠ 0 := (ww_den_pos bad n hn).ne'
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
    obtain ⟨pos,pr⟩ := raw_to_matrix μ n hn r bad t (fun w => (bad_eq w).mp)
      τ hτ hτ0 ψ test (disc_bound F) (zeta_bound bad) x (raw x) hnz
    obtain ⟨det,loc⟩ := adelic_packet hu' hc hp hm hnz (matrix_packet scale hnz pr)
    exact ⟨pos,det,packet_pullback pairAt loc hR⟩
  let k := fun z : U × U => phase z.1 * conj (phase z.2) * kernel (point z.1,point z.2)
  have hsplit : ∀ᵐ z ∂ν.prod ν, k z / (↑(Z*E*E):ℂ) =
      (∑' i, a i z) + ∑' p : Fˣ × G, u p.1 (reflectPlane (p.2 +ᵥ z)) := by
    filter_upwards [split] with z hz'
    unfold k
    rw [hz'.2]
    exact twisted_geometric_split ψ ha hpψ unitψ test scalar _ z hz'.1
  unfold m
  rw [← index]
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
