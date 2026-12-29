import HilbertAdjointSignedMass
import HilbertAdjointWeightedTransfer

/-! §29, 6791–6799 and 6978–6986. Endpoint weights need only be
available for large indices at each sufficiently large fixed cutoff.
The event in the count comparison stays independent of the cutoff. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter Finset Asymptotics QuadraticTwists.Moments
open scoped Classical Topology
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

/-- Clamp only the unused initial cutoffs to a threshold for the event lemma. -/
theorem adjoint_event_fixed_cutoffs {ι : Type} (s : ℕ → Finset ι) (r : ℕ → ℝ)
    (d : ℝ → ℕ → ι → ℝ) (cost : ℝ → ℕ → ℝ) (tail : ℝ → ℝ)
    (limit : Tendsto tail atTop (𝓝 0))
    (fixed : ∀ R, Tendsto (cost R) atTop (𝓝 (tail R)))
    (bound : ∀ᶠ R in atTop, ∀ᶠ j in atTop,
      ∑ i ∈ s j, |r j - d R j i| ≤ cost R j) :
    Tendsto (fun R => limsup (fun j => adjointEventError (s j) (r j) (d R j)) atTop)
      atTop (𝓝 0) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ᶠ j in atTop,
      ∀ u : ι → ℂ, (∀ i ∈ s j, ‖u i‖ ≤ 1) →
        ‖(r j:ℂ) * ∑ i ∈ s j, u i - ∑ i ∈ s j, u i * (d R j i:ℂ)‖ < ε) ∧
    ∀ (T : ℕ → Finset ι), (∀ j, T j ⊆ s j) → ∀ b : ℝ, 0 < b →
      (∀ᶠ R in atTop, Tendsto (fun j => ∑ i ∈ s j, d R j i) atTop (𝓝 b)) →
      (∀ᶠ R in atTop, Lower (fun j => ∑ i ∈ T j, d R j i) (b/4)) →
      Tendsto (fun j => r j * (s j).card) atTop (𝓝 b) ∧
      Lower (fun j => r j * (T j).card) (b/4) ∧
      1/4 ≤ liminf (fun j => ((T j).card : ℝ) / (s j).card) atTop := by
  have small (ε : ℝ) (hε : 0 < ε) : ∀ᶠ R in atTop, ∀ᶠ j in atTop,
      adjointEventError (s j) (r j) (d R j) < ε ∧
      ∀ u : ι → ℂ, (∀ i ∈ s j, ‖u i‖ ≤ 1) →
        ‖(r j:ℂ) * ∑ i ∈ s j, u i - ∑ i ∈ s j, u i * (d R j i:ℂ)‖ < ε := by
    filter_upwards [bound,limit.eventually_lt_const hε] with R hR h
    filter_upwards [hR,(fixed R).eventually_lt_const h] with j hj lt
    obtain ⟨ev,tests⟩ := adjoint_weighted_test (s j) (r j) (d R j) _ hj
    exact ⟨ev.trans_lt lt,fun u hu => (tests u hu).trans_lt lt⟩
  refine ⟨?_,fun ε h => (small ε h).mono fun _ hR => hR.mono fun _ hj => hj.2,
    fun T sub b hb => adjoint_event_quarter s T sub d r hb
      (fun ε h => (small ε h).mono fun _ hR => hR.mono fun _ hj => hj.1)⟩
  obtain ⟨R₀,h₀⟩ := eventually_atTop.1 bound
  have lim : Tendsto (fun R => limsup (cost (max R₀ R)) atTop) atTop (𝓝 0) := by
    refine limit.congr' ?_
    filter_upwards [eventually_ge_atTop R₀] with R h
    rw [max_eq_right h,(fixed R).limsup_eq]
  have iter := adjoint_event_iterated s r (fun R => d (max R₀ R))
    (fun R => cost (max R₀ R)) (fun R _ => (h₀ _ (le_max_left R₀ R)).mono
      fun j hj => (adjoint_weighted_test (s j) (r j) (d (max R₀ R) j) _ hj).1)
    (fun R _ => (fixed _).isBoundedUnder_le) lim
  refine iter.congr' ?_
  filter_upwards [eventually_ge_atTop R₀] with R h
  rw [max_eq_right h]

def adjointSignedEndpointRow {ι Λ Χ : Type} (E : Finset P) (C : ℝ) (M : ℕ)
    (B L c HD HX HU : ℝ) (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ)
    (K : ℝ) (k : V → ℕ) (s : Finset ι) (m : ι → Finset P → ℝ) (cut : ℝ) : Prop :=
    ∃ (Ω D U : Finset ι) (X : Finset Χ)
      (lift : ι → Λ) (tw : Χ → ι → ι) (t : ι → ι) (a b : ι → P → ℂˣ)
      (R : ι → P → ℂ → ℂ) (p : Finset ι) (v : ι → ℝ),
      let d := fun i => m i E
      s = Ω.image t ∧
      (D.card:ℝ) ≤ HD * K^(1/16:ℝ) ∧ (X.card:ℝ) ≤ HX ∧
      ((Ω.filter (fun i => t i ∈ U)).card:ℝ) ≤ HU * K^(1/16:ℝ) ∧
      Function.Involutive t ∧
      (∀ i ∈ Ω \ D, lift i ∈ family (K^(2+1:ℝ))) ∧
      (∀ i ∈ Ω \ D, ∀ j ∈ Ω \ D, lift i = lift j → ∃ χ ∈ X, tw χ i = j) ∧
      (∀ i ∈ Ω \ D, t i ∉ U → ∀ w ∉ E, ‖(a i w:ℂ)‖ = 1 ∧
        (b (t i) w = a i w ∨ b (t i) w = -a i w ∨
          b (t i) w = (a i w)⁻¹ ∨ b (t i) w = -(a i w)⁻¹)) ∧
      (∀ i ∈ Ω \ D, let f := full (lift i)
        adjointDetModels E (fun w s => R i w (adjointPrimePower w s)) ∧
        adjointDetRay E (a i) (R i) f ∧
        (∃ c < Real.pi/3, ∃ B₁, f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓
          𝓟 (Complex.re ⁻¹' Set.Ioo (-1) 2)] fun z => Real.exp (B₁ * Real.exp (c * |z.im|))) ∧
        (∀ z : ℂ, z.re = 2 → ‖f z‖ ≤ K^C) ∧
        (∀ z : ℂ, z.re = -1 → ‖f z‖ ≤ K^C * (2+|z.im|)^M)) ∧
      Ω.image t ⊆ p ∧ (∀ i ∈ Ω.image t, 0 < d i) ∧
      (∀ i ∈ p, (if i ∈ Ω.image t then d i else 0) ≤ v i) ∧
      (∀ i ∈ p, ∀ w ∉ E, ‖(b i w:ℂ)‖ = 1) ∧
      WW (mixedPrimeSet E) K B L p v (fun i => harmonicTraceCoeff E (b i)) ∧
      (∀ u, 4 ≤ k u) ∧ (∏ u, (k u:ℝ)) = K ∧
      ∀ i ∈ Ω.image t, ∃ w : ℝ,
        d i * w = c / (∏ u, ((k u:ℝ)-1)) ∧
        (i ∉ U → adjointRayValue E (fun u => adjointTraceSq (b i u))
          ((w:ℂ) * adjointZetaDen E 0)) ∧
        m i (adjointCutoff E cut) = d i *
          adjointCorrection E cut (fun u => 2 * (b i u:ℂ).re)

theorem adjoint_signed_endpoints [IsTotallyReal F] {ι Λ Χ : Type}
    (E : Finset P) (C : ℝ) (M : ℕ) (hc : 0 ≤ C)
    (B L c HD HX HU : ℝ) (hc₀ : 0 ≤ c)
    (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ) (A : ℝ) (ha : 0 ≤ A)
    (analytic : ∀ Q u, u ∈ family Q → Differentiable ℂ (full u) ∧
      ∃ a : ℕ → ℂ, a 1 = 1 ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (full u s))
    (tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        A * (Q*T^(Module.finrank ℚ F))^(adjointTZPower * (1-σ)))
    (K : ℕ → ℝ) (hK : Tendsto K atTop atTop)
    (k : ℕ → V → ℕ) (s : ℕ → Finset ι) (m : ℕ → ι → Finset P → ℝ)
    (rows : ∀ᶠ cut in atTop, ∀ᶠ j in atTop, adjointSignedEndpointRow (Χ:=Χ) E C M B L c HD HX HU
      family full (K j) (k j) (s j) (m j) cut) :
    let r := fun j => c / (∏ u, ((k j u:ℝ)-1))
    let d := fun R j i => m j i (adjointCutoff E R)
    Tendsto (fun R => limsup (fun j => adjointEventError (s j) (r j) (d R j)) atTop)
      atTop (𝓝 0) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ᶠ j in atTop,
      ∀ u : ι → ℂ, (∀ i ∈ s j, ‖u i‖ ≤ 1) →
        ‖(r j:ℂ) * ∑ i ∈ s j, u i - ∑ i ∈ s j, u i * (d R j i:ℂ)‖ < ε) ∧
    ∀ (T : ℕ → Finset ι), (∀ j, T j ⊆ s j) → ∀ b : ℝ, 0 < b →
      (∀ᶠ R in atTop, Tendsto (fun j => ∑ i ∈ s j, d R j i) atTop (𝓝 b)) →
      (∀ᶠ R in atTop, Lower (fun j => ∑ i ∈ T j, d R j i) (b/4)) →
      Tendsto (fun j => r j * (s j).card) atTop (𝓝 b) ∧
      Lower (fun j => r j * (T j).card) (b/4) ∧
      1/4 ≤ liminf (fun j => ((T j).card : ℝ) / (s j).card) atTop := by
  intro r d
  obtain ⟨G,N,e,_,_,_,hf,short⟩ :=
    adjoint_signed_mass (ι:=ι) (Χ:=Χ) E C M hc B L c HD HX HU hc₀ family full A ha analytic tz
  obtain ⟨J,Q,_,_,sieve⟩ := adjoint_common_ww E B L
  let f := fun z => adjointShortCost F (HD+A*HX+HU) G N c z (e z)
  let cost := fun R j => adjointTransferCost E J R (K j) (f (K j))
  obtain ⟨limit,fixed⟩ := adjoint_transfer_limits E J hK (f:=f) hf
  refine adjoint_event_fixed_cutoffs s r d cost _ limit fixed ?_
  filter_upwards [rows] with R hR
  filter_upwards [hR,hK.eventually short,hK.eventually (eventually_ge_atTop (2:ℝ))]
    with j row hs hj
  obtain ⟨Ω,D,U,X,lift,tw,t,a,b,T,p,v,eqS,cD,cX,cU,ht,hu,fib,signed,models,
    sub,pos,dom,unit,ww,hk,weight,ends⟩ := row
  choose! W law rays cutoff using ends
  have sv := sieve (K j) hj p (Ω.image t) sub v (fun i => m j i E)
    (fun i hi => (pos i hi).le) dom b unit ww
  obtain ⟨_,_,_,_,_,_,_,err,_⟩ := hs Ω D U X lift tw t a b T p v (fun i => m j i E)
    W (k j) (fun i w => 2 * (b i w:ℂ).re) cD cX cU ht hu fib signed models sub
    (fun i hi => (pos i hi).le) dom unit ww hk weight law (fun _ _ _ _ => rfl)
    (fun i hi => rays i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2)
  rw [eqS]
  refine le_trans ?_ (adjoint_weighted_sharp E (by linarith : 0 ≤ K j) sv
    (fun i hi => unit i (sub hi)) R (f (K j)) err)
  refine sum_le_sum fun i hi => ?_
  have norm : m j i E * W i = r j := law i hi
  change |r j - m j i (adjointCutoff E R)| ≤ _
  rw [← norm,cutoff i hi,← mul_sub,abs_mul,abs_of_pos (pos i hi)]

end QuadraticTwists.Hilbert.Hecke
