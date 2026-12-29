import HilbertAdjointConductorCap
import HilbertHarmonicCompletedEdges

/-! §29, lines 6879–6889. The same Weil–Deligne parameters control
both the completed equation and membership in the density family. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter Topology Finset Asymptotics
open scoped Classical
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "Δ" => ((Int.natAbs (NumberField.discr F):ℝ)^3)

theorem harmonic_wd_positive (T : Finset P) (A B : P → ℝ)
    (wd : ∀ w ∈ T, adjointWDRealization (A w) (B w)) :
    1 ≤ Δ * adjointFiniteCost T A := by
  have nd : (1:ℝ) ≤ (NumberField.discr F).natAbs := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero F))
  refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ nd) ?_
  unfold adjointFiniteCost
  refine le_trans (show (1:ℝ) ≤ ∏ _w ∈ T, (1:ℝ) by simp) ?_
  refine prod_le_prod (fun _ _ => zero_le_one) ?_
  intro w hw
  obtain ⟨G,gr,fg,ρ,τ,σ,N,M,L,f,J,r,_,_,_,_,_,eq⟩ := wd w hw
  have cod (n : Module.End ℂ (adjointSpace 3)) (H : Subgroup G) :
      0 ≤ adjointFixedCodim σ n H :=
    sub_nonneg.mpr (Nat.cast_le.mpr (adjointFixedKernel σ n H).finrank_le)
  have hp : 1 ≤ (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) := by
    exact_mod_cast (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le
  rw [eq]
  exact Real.one_le_rpow hp (add_nonneg (cod L _) (sum_nonneg fun i _ =>
    mul_nonneg (by positivity) (cod 0 _)))

theorem harmonic_lift_edges {ι Λ : Type} (E : Finset P) (level : P → ℝ)
    (family : ℝ → Finset Λ) (cusp : Λ → Prop) (central : Λ → ℝ → ℂ)
    (cond : Λ → ℝ) (full : Λ → ℂ → ℂ)
    (criterion : ∀ Q u, u ∈ family Q ↔ cusp u ∧
      (∀ t : ℝ, 0 < t → central u t = 1) ∧ cond u ≤ Q)
    (entire : ∀ Q u, u ∈ family Q → Differentiable ℂ (full u)) :
    ∀ᶠ K : ℝ in atTop, ∀ k : V → ℕ, (∀ v, 3 ≤ k v) → (∏ v, (k v:ℝ)) = K →
    ∀ (Ω D : Finset ι) (lift : ι → Λ) (a : ι → P → ℂˣ) (R : ι → P → ℂ → ℂ),
    (∀ i ∈ Ω \ D, ∀ w ∉ E, ‖(a i w:ℂ)‖ = 1) →
    (∀ i ∈ Ω \ D, let u := lift i
      cusp u ∧ (∀ y : ℝ, 0 < y → central u y = 1) ∧
      adjointDetModels E (fun v z => R i v (adjointPrimePower v z)) ∧
      adjointDetRay E (a i) (R i) (full u) ∧
      ∃ (T : Finset P) (A : P → ℝ) (param : V → Fin 3 → ℝ) (ε : ℂ) (H b : ℝ),
      let N := Δ * adjointFiniteCost T A
      E ⊆ T ∧ (∀ w ∈ T, adjointWDRealization (A w) (if w ∈ E then level w else 0)) ∧
      (∀ v, param v = ![1,(k v:ℝ)-1,(k v:ℝ)]) ∧
      cond u = N * (∏ v, ∏ j, (3 + |param v j|)) ∧ ‖ε‖ = 1 ∧ 0 ≤ b ∧
      (∀ z : ℂ, -1 < z.re → z.re < 2 → ‖full u z‖ ≤ H * Real.exp (b * ‖z‖^2)) ∧
      ∀ z : ℂ, z.re = -1 → z ≠ -1 →
        (N:ℂ)^(z/2) * adjointGammaFactor k z * full u z =
          ε * ((N:ℂ)^((1-z)/2) * adjointGammaFactor k (1-z) * full u (1-z))) →
    (∀ i ∈ Ω \ D, lift i ∈ family (K^(2+1:ℝ))) ∧
    (∀ i ∈ Ω \ D, let f := full (lift i)
      adjointDetModels E (fun w s => R i w (adjointPrimePower w s)) ∧
      adjointDetRay E (a i) (R i) f ∧
      (∃ c < Real.pi/3, ∃ B, f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓
        𝓟 (Complex.re ⁻¹' Set.Ioo (-1) 2)] fun z => Real.exp (B * Real.exp (c * |z.im|))) ∧
      (∀ z : ℂ, z.re = 2 → ‖f z‖ ≤ K^(6:ℝ)) ∧
      (∀ z : ℂ, z.re = -1 → ‖f z‖ ≤ K^(6:ℝ) * (2+|z.im|)^(5 * Fintype.card V))) := by
  filter_upwards [adjoint_analytic_cutoff E level Δ 3 (by positivity) (by norm_num),
    eventually_ge_atTop (Δ * adjointFiniteCost E (fun w => 4 * level w)),
    eventually_ge_atTop (Real.exp (adjointLogCap E 2) * (4/3:ℝ)^(E.card*3))]
    with K cutoff fixed large
  intro k hk size Ω D lift a R unit data
  have mem (i) (hi : i ∈ Ω \ D) : lift i ∈ family (K^(2+1:ℝ)) := by
    obtain ⟨hc,cent,_,_,T,A,param,_,_,_,sub,wd,shifts,eq,_⟩ := data i hi
    refine (criterion _ _).mpr ⟨hc,cent,?_⟩
    rw [eq]
    have arch : (∏ v, ∏ j, (3 + |param v j|)) = ∏ v, adjointArchCost 3 (k v) := by
      apply prod_congr rfl
      intro v _
      simp [shifts, Fin.prod_univ_succ, adjointArchCost, mul_assoc]
    rw [arch]
    exact cutoff T sub A wd k (fun v => le_trans (by decide) (hk v)) size
  refine ⟨mem,?_⟩
  intro i hi
  obtain ⟨_,_,model,ray,T,A,_,ε,H,b,sub,wd,_,_,root,hb,order,fe⟩ := data i hi
  have cap := (mul_le_mul_of_nonneg_left (adjoint_finite_cap E T sub A level wd)
    (show 0 ≤ Δ by positivity)).trans fixed
  exact ⟨model,ray,harmonic_completed_edges E (a i) (unit i hi) (R i) model k hk _
    (entire _ _ (mem i hi)) ray ε root _ K size
    (harmonic_wd_positive T A (fun w => if w ∈ E then level w else 0) wd)
    cap large fe H b hb order⟩

end QuadraticTwists.Hilbert.Hecke
