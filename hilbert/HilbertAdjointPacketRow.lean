import HilbertAdjointPacketSieve
import HilbertAdjointAnalyticQuarter

/-! §29, 6810–6834 and 6897–6914. The analytic family can have its own labels,
injective only on Ω. The packet and its sieve constant precede every choice
of enlargement. Recover the real Euler values from the same unitary parameters. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset Oscillation Real QuadraticTwists.Moments
open scoped ComplexConjugate Classical nonZeroDivisors ENNReal

theorem adjoint_packet_extend {ι κ X : Type} (Ω : Finset ι) (j : ι → κ)
    (inj : Set.InjOn j Ω) (f : ι → X) (x : X) :
    ∃ g : κ → X, ∀ i ∈ Ω, g (j i) = f i := by
  refine ⟨fun y => if h : ∃ i ∈ Ω, j i = y then f h.choose else x, ?_⟩
  intro i hi
  have h : ∃ a ∈ Ω, j a = j i := ⟨i,hi,rfl⟩
  dsimp only
  rw [dif_pos h]
  exact congrArg f (inj h.choose_spec.1 hi h.choose_spec.2)

theorem adjoint_packet_real (z : ℂ) (hz : ‖z‖ = 1) (q : ℝ) :
    let t := (q:ℂ)⁻¹
    let A := ((1-z^2*t)*(1-t)*(1-(z⁻¹)^2*t))⁻¹
    (A.re:ℂ) = A := by
  have hc : conj z = z⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
    simp
  dsimp only
  apply Complex.conj_eq_iff_re.mp
  simp only [map_inv₀,map_mul,map_sub,map_one,map_pow,hc,inv_inv,Complex.conj_ofReal]
  congr 1
  ring

variable {κ ι F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "V" => InfinitePlace F
attribute [local instance] adelicMeas adelicBorel fieldMeas planeAction localMeas localBorel
  axisIntMeas axisIntBorel localProper hHaar pairSigma pairInv

attribute [local instance] addA addAA rationalInv rationalConst rationalMeas axisAction axisConst axisMeas axisInv
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right
set_option synthInstance.maxHeartbeats 200000

set_option maxHeartbeats 9000000 in
theorem adjoint_packet_row (v : V)
    (n : V → ℕ) (hn : ∀ j, 3 ≤ n j)
    (even : ∀ j, Even (n j + 1))
    {K : ℝ} (weight : ∏ j, ((n j:ℝ)+1) = K)
    (bad : Finset (FinitePlace F))
    (J₀ : ℝ) (count : ∀ Y : ℝ, 1 ≤ Y → ((awayIdeals (F:=F) ∅ Y).card:ℝ) ≤ J₀ * Y)
    (l : Finset κ)
    (data : ∀ w ∈ bad, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (component : ∀ w (hw : w ∈ bad), κ → (data w hw).D.Ω)
    {sat : κ → Places (mixedPrimeSet bad) K → ℝ}
    {η : InfinitePlace F → Measure RealPGL} [∀ j, (η j).IsHaarMeasure]
    (kl : ∀ j, Integrable (realTestPGL (n j) (even j)) (η j))
    {levels : TraceLevels bad mixedTraceChar data component l}
    (hMass : ∀ w : bad, (data w.val w.property).D.μ ((levels.family w).levels 0) = 1)
    {P : PacketModel bad mixedTraceChar data component l (fun _ => 0) sat η n
      (Lp ℂ 2 (traceVolume (finitePGLHaar F) η))}
    (powers : P.AllPowers)
    (hb : ∀ i : l, ∀ j, ‖klGoodAction (P.good i j) 1‖ ≤ 2)
    (regular : P.ρ = traceRight (finitePGLHaar F) η)
    (support : levels.wwLevel.FullSupport)
    {cusp : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η))}
    (law : KLOperatorLaw η cusp n even)
    (low : ∀ i u, P.fixedVector levels i u ∈ cusp)
    (exhaust : KLFixed η cusp (wwLevelIdeal bad levels.R) ≤ P.fixedSpan levels)
    (dim : FiniteDimensional ℂ ↥(KLFixed η cusp (wwLevelIdeal bad levels.R)))
    (reps : ContinuousReps (KLFixed η cusp (wwLevelIdeal bad levels.R)))
    (hbad : ∀ w ∉ bad, localExponent (differentIdeal ℤ (𝓞 F)) w = 0)
    (cond : ∀ w (hw : w ∈ bad), (data w hw).D.Ω → ℕ)
    (bound : FinitePlace F → ℕ)
    (cut : ∀ w (hw : w ∈ bad) σ, (data w hw).B.A σ =
      if cond w hw σ ≤ bound w then 1 else 0) :
    ∃ (μ : Measure U) (s : Set U),
    μ.IsAddHaarMeasure ∧ μ.Regular ∧ IsAddFundamentalDomain F s μ ∧ μ s = 1 ∧
    let ψ : U → ℂ := mixedDomainChar mixedTraceChar
    let vec := P.shellIn levels regular (fun w => (mixed_prime_mem bad w).mpr) low
    let point := traceAxis bad mixedTraceChar data
    let evalAt := evaluation (KLFixed η cusp (wwLevelIdeal bad levels.R)) reps
    let t := traceTests bad mixedTraceChar data
    let E := Real.exp (-2*Real.pi*Fintype.card V)
    let phase := fun x => conj (ψ x)
    let ev := fun x => phase x • evalAt (point x)
    let W := fun i x => ev x (vec i)
    let L := coverIdeal bad t.fixed
    let d := fun w => coverCost w (t.fixed w).indices (t.fixed w).B
    let C := ∏ w ∈ bad, max 1 (d w)
    let ν := μ.restrict s
    let ρ := fun i => (∫ x, W i x ∂ν) / (E : ℂ)


    let Z := Real.sqrt (absDiscWW F) * ∏ j, projMass (n j)
    let B := ∏ w ∈ bad, familyIntegral bad mixedTraceChar data w
    let cost := wwCost (Fintype.card V) (C * divisorCost F (1/8)) (Ideal.absNorm L) (1/8)

    ∀ (Ω : Finset ι) (j : ι → κ), Set.InjOn j Ω → (∀ i ∈ Ω, j i ∈ l) →
    (∀ i ∈ Ω, ∀ w (hw : w ∈ bad), cond w hw (component w hw (j i)) ≤ bound w) →
    ∀ (b : ι → Finset (FinitePlace F) → ℝ), (∀ i ∈ Ω, b i bad = ‖ρ (j i)‖^2) →
    ∀ α : ι → FinitePlace F → ℂˣ, (∀ i ∈ Ω, ∀ w ∉ bad, ‖(α i w : ℂ)‖ = 1) →
    (∀ i ∈ Ω, ∀ q, sat (j i) q = 2 * (α i (goodPlace q) : ℂ).re) →
    ∀ (c H J A₀ M B₀ G R : ℝ) (d₀ : ℕ) (W₀ : ι → ℝ),
    (∀ i ∈ Ω, adjointMass (b i) Z bad * W₀ i = c / (∏ v, (n v:ℝ))) →
    (∃ (Λ Χ : Type) (D : Finset ι) (uSet : Finset Λ) (X : Finset Χ)
        (lift : ι → Λ) (tw : Χ → ι → ι) (N : Λ → ℝ → ℝ → ℕ) (L : ι → ℂ → ℂ),
      let η := adjointEta A₀ M d₀
      let T := 2 * log K ^ 2
      let σ := 1 - 2 * η
      let S := {z : ℂ | 1-η ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ T}
      (D.card:ℝ) ≤ H ∧ (X.card:ℝ) ≤ J ∧
      (∀ i ∈ Ω \ D, lift i ∈ uSet) ∧
      (∀ i ∈ Ω \ D, ∀ j ∈ Ω \ D, lift i = lift j → ∃ χ ∈ X, tw χ i = j) ∧
      (∀ i ∈ Ω \ D, ∀ z ∈ S, L i z = 0 →
        ∀ u t : ℝ, u < z.re → |z.im| ≤ t → 0 < N (lift i) u t) ∧
      (∑ u ∈ uSet, (N u σ T:ℝ)) ≤ B₀ * (K^(A₀+1) * T^d₀)^(M * (1-σ)) ∧
      (∀ i ∈ Ω \ D, (∀ s : ℂ, 1 < s.re →
        HasProd (fun w : {w : (FinitePlace F) // w ∉ bad} => adjointEulerFactor w.val (α i w.val) s) (L i s)) ∧
        DifferentiableOn ℂ (L i) S ∧ (∀ z ∈ S, ‖L i z‖ ≤ K^G) ∧
        (W₀ i:ℂ) * adjointZetaDen bad 0 = L i 1)) →
    (∃ (g : ∀ i ∈ Ω, ∀ w ∈ adjointCutoff bad R \ bad, AdjointGoodData w),
    (∀ i hi w hw, α i w = (g i hi w hw).α) ∧
    (∀ i (hi : i ∈ Ω), ∀ T, bad ⊆ T → T ⊆ adjointCutoff bad R →
      ∀ w (h : w ∈ adjointCutoff bad R \ bad), w ∉ T →
      ∃ (scale : ℝ) (τ : fieldAt w → ℂ) (n : ℕ) (L : TracePlace w τ n) (σ : L.D.Ω),
      (1 = scale * b i T * (∫ y, ‖adjointNewvector w (g i hi w h).T (g i hi w h).u y‖^2
        ∂(g i hi w h).ν)) ∧
      (1 = scale * b i (insert w T) * (∫ y, ‖whittakerAt w L σ (L.h σ) y‖^2 ∂L.P.ν)))) →

    adjointAnalyticRow bad c |B + cost * J₀^2| H J A₀ M B₀ G R K d₀
      (fun v => n v + 1) Ω b Z := by
  obtain ⟨μ,s,hμ,hr,hdom,hvol,Hsie⟩ := adjoint_packet_sieve (P:=P) (levels:=levels)
    v n hn even weight bad J₀ count l data component kl hMass powers hb regular support
    law low exhaust dim reps hbad cond bound cut
  refine ⟨μ,s,hμ,hr,hdom,hvol,?_⟩
  intro ψ vec point evalAt t E phase ev W L d C ν ρ Z B cost Ω j inj sub cover b hcoeff α ha hα
    c H J A₀ M B₀ G R d₀ W₀ hw analytic loc
  obtain ⟨b',hb'⟩ := adjoint_packet_extend Ω j inj b 0
  obtain ⟨α',ha'⟩ := adjoint_packet_extend Ω j inj α 1
  have sub' : Ω.image j ⊆ l := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact sub i hi
  have hs := Hsie (Ω.image j) sub' (by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact cover i hi) b' (by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    rw [hb' i hi]
    exact hcoeff i hi) α' (by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    rw [ha' i hi]
    exact ha i hi) (by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    rw [ha' i hi]
    exact hα i hi)
  obtain ⟨hd,_,sieve⟩ := hs
  have hZ : Z ≠ 0 := by
    intro he
    apply (spectralDen_pos bad n hn).ne'
    rw [spectralDen,mul_right_comm]
    exact mul_eq_zero_of_left he _
  refine ⟨fun v => Nat.succ_le_succ (hn v), by simpa only [Nat.cast_add,Nat.cast_one] using weight,
    hZ, α,W₀,ha,?_,?_,?_,analytic,?_⟩
  · intro i hi
    have h := hd (j i) (mem_image_of_mem j hi)
    dsimp only at h
    rw [hb' i hi] at h
    exact h
  · simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] using hw
  · intro T ht x
    have h := sieve T ht x
    rw [sum_image inj] at h
    refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
    refine sum_congr rfl fun i hi => ?_
    dsimp only
    rw [hb' i hi,ha' i hi]
  · obtain ⟨g,hg,hlocal⟩ := loc
    let A := fun i w =>
      let t := (↑(adjointQ w) : ℂ)⁻¹
      let z := (α i w:ℂ)
      (((1-z^2*t)*(1-t)*(1-(z⁻¹)^2*t))⁻¹).re
    refine ⟨g,A,hg,?_,hlocal⟩
    intro i hi w hw'
    exact adjoint_packet_real _ (ha i hi w (mem_sdiff.mp hw').2) _

end QuadraticTwists.Hilbert.Hecke
