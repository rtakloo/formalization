import HilbertHarmonicDualPattern
import HilbertHarmonicSmoothIrreducible

/-! §30, lines 7036–7039. Propagate tensor properties from the single
original new tuple by local irreducibility, using admissibility only
for a target submodule that need not be closed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Finset
open scoped Classical
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 250000
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar finitePGLHaar_isHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
local notation "P" => FinitePlace ℚ
variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) ν)
local notation "R" => traceRight (finitePGLHaar ℚ) ν

theorem harmonic_smooth_slot (D : TestDual) (σ : D.Ω)
    (v : D.X σ) (hv : v ∈ harmonicSmoothDomain D σ) :
    ∃ K : Subgroup D.G, IsOpen (K : Set D.G) ∧ v ∈ invariantSpace D K σ := by
  have one : D.ρ σ 1 v = v := by
    apply (D.ρ σ 1).injective
    rw [← D.rep,mul_one]
  let K : Subgroup D.G := {
    carrier := {g | D.ρ σ g v = v}
    one_mem' := one
    mul_mem' := by
      intro a b ha hb
      change D.ρ σ (a*b) v = v
      rw [D.rep,show D.ρ σ b v = v from hb]
      exact ha
    inv_mem' := by
      intro a ha
      have h := congrArg (D.ρ σ a⁻¹) (show D.ρ σ a v = v from ha)
      rw [← D.rep,inv_mul_cancel,one] at h
      exact h.symm }
  have lc : IsLocallyConstant (fun g => D.ρ σ g v) := hv
  exact ⟨K,lc.isOpen_fiber v,fun _ h => h⟩

section
variable (E : Finset P) {τ : ∀ v : P, fieldAt v → ℂ} {d : P → ℕ}
    (M : ∀ v, TracePlace v (τ v) (d v)) (J : ∀ v, MixedFamily v (M v))
    (σ₀ : ∀ v, (M v).D.Ω)
local notation "u₁" => (fun v : E => harmonicAxisNew M J σ₀ v)

theorem harmonic_tensor_propagate
    (ir : ∀ i : E, harmonicHilbertIrred (M i).D (σ₀ i))
    (B : MultilinearMap ℂ (fun i : E => (M i).D.X (σ₀ i)) H)
    (norm : ∀ x, ‖B x‖ = ∏ i, ‖x i‖)
    (act : ∀ (w : E) (m : InvertibleAt w.val) x, R (harmonicInsert w.val m) (B x) =
      B (Function.update x w ((M w).D.ρ (σ₀ w) ((M w).H.e (projAt w.val m)) (x w))))
    (Q : Submodule ℂ H) (init : B u₁ ∈ Q)
    (stable : ∀ (i : E) (m : InvertibleAt i.val) z, z ∈ Q → R (harmonicInsert i.val m) z ∈ Q)
    (x : ∀ i : E, (M i).D.X (σ₀ i))
    (mode : IsClosed (Q : Set H) ∨
      ∀ i : E, harmonicAdmissible (M i).D (σ₀ i) ∧
        x i ∈ harmonicSmoothDomain (M i).D (σ₀ i)) : B x ∈ Q := by
  let y := fun s : Finset E => fun i : E => if i ∈ s then x i else u₁ i
  suffices h : ∀ s : Finset E, B (y s) ∈ Q by simpa [y] using h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa [y] using init
  | @insert i s hi ih =>
    let L := B.toLinearMap (y s) i
    let W := Q.comap L
    have st (g : (M i).D.G) (v) (hv : v ∈ W) : (M i).D.ρ (σ₀ i) g v ∈ W := by
      obtain ⟨a,rfl⟩ := (M i).H.e.surjective g
      obtain ⟨m,rfl⟩ := Quotient.exists_rep a
      have h := stable i m (B (Function.update (y s) i v)) hv
      rw [act,Function.update_self,Function.update_idem] at h
      exact h
    have hw : u₁ i ∈ W := by
      change B (Function.update (y s) i (u₁ i)) ∈ Q
      have eq : y s i = u₁ i := if_neg hi
      rw [← eq,Function.update_eq_self]
      exact ih
    have hn := harmonic_axis_new_nonzero M J σ₀ i
    have eq : y (insert i s) = Function.update (y s) i (x i) := by
      funext j
      by_cases h : j = i
      · subst j; simp [y]
      rw [Function.update_of_ne h]
      simp [y,h]
    rw [eq]
    change x i ∈ W
    rcases mode with cl | sm
    · let c := ∏ j ∈ univ.erase i, ‖y s j‖
      have cont : Continuous L := by
        refine (L.mkContinuous c (fun v => ?_)).continuous
        change ‖B (Function.update (y s) i v)‖ ≤ _
        rw [norm,← mul_prod_erase _ _ (mem_univ i),Function.update_self,mul_comm]
        apply le_of_eq
        congr 1
        exact prod_congr rfl (fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1])
      have ne : W ≠ ⊥ := by
        intro h
        rw [h,Submodule.mem_bot] at hw
        exact hn hw
      rw [ir i W ne (cl.preimage cont) st]
      exact Submodule.mem_top
    obtain ⟨K,ho,hK⟩ := harmonic_smooth_slot _ _ _ (sm i).2
    let F := (J i).family
    exact harmonic_smooth_irreducible _ _ (ir i) (sm i).1
      _ (F.compact 0) (F.opn 0) (F.positive 0) _ (F.opn ((J i).label (σ₀ i)).1)
      W st ⟨_,(harmonic_new_line i.val (M i) (J i) (σ₀ i) _ rfl).2.1,hn,hw⟩ K ho hK

end

variable (Nlev : ℕ) (D : ℤ) (hN : Squarefree Nlev) (hD : rationalFundamental D)
local notation "S" => patternPrimes Nlev D
local notation "B₀" => D.natAbs.primeFactors
local notation "W" => harmonicRatPlace

variable (η : ℕ → ℤˣ)

local notation "E" => harmonicRatSupport Nlev D
variable (M : ∀ v : P, TracePlace v (mixedTraceChar v)
    (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (J : ∀ v, MixedFamily v (M v)) (σ₀ : ∀ v, (M v).D.Ω)
local notation "u₁" => (fun v : E => harmonicAxisNew M J σ₀ v)

include hN hD in
theorem harmonic_admissible_pattern
    (j : InfinitePlace ℚ)
    (exh : ∀ w, harmonicExhaustiveTemperedDual w (M w))
    (fell : ∀ w, harmonicFell (M w).D (σ₀ w))
    (ir : ∀ w i, harmonicHilbertIrred (M w).D i)
    (ind : ∀ w, harmonicUnitaryInductionCriterion w (M w))
    (principal : ∀ (w : P) (β : ℂˣ),
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ) →
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ)⁻¹ →
      ∀ Y : Submodule ℂ (LocalPGL (fieldAt w) → ℂ), Y ≠ ⊥ →
      (∀ f ∈ Y, harmonicSmoothInduced w β f) →
      (∀ g : LocalPGL (fieldAt w), ∀ f ∈ Y, (fun x => f (x*g)) ∈ Y) →
      ∀ f, harmonicSmoothInduced w β f → f ∈ Y)
    (cond : ∀ v, ((J v).label (σ₀ v)).1 = Nlev.factorization (harmonicRatNorm v))
    (sign : ∀ p : ℕ, p.Prime → p ∣ Nlev →
      (labelSign ((J (W p)).label (σ₀ (W p))).2 : ℂ) = ((η p:ℤ):ℂ))
    (n : ℕ)
    (T : Submodule ℂ H) (red : harmonicReducing ν T)
    (irr : ∀ Y, Y ≤ T → Y ≠ ⊥ → harmonicReducing ν Y → Y = T)
    (B : MultilinearMap ℂ (fun i : E => (M i).D.X (σ₀ i)) H)
    (image : B u₁ ∈ T)
    (norm : ∀ x, ‖B x‖ = ∏ i, ‖x i‖)
    (adm : ∀ i : E, harmonicAdmissible (M i).D (σ₀ i))
    (sm : B u₁ ∈ harmonicFiniteSmooth ν (fun _ => 2*n+1))
    (tail : ∀ y ∈ omittedUnits E, R (y,1) (B u₁) = B u₁)
    (act : ∀ (w : E) (m : InvertibleAt w.val) x, R (harmonicInsert w.val m) (B x) =
      B (Function.update x w ((M w).D.ρ (σ₀ w) ((M w).H.e (projAt w.val m)) (x w))))
    (l : ℕ → ℂ)
    (base : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev →
      harmonicDegreeOne (W p) ν (B u₁) = ((Real.sqrt p:ℂ)*l p) • B u₁)
    (bound : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev → ¬ p ∣ D.natAbs → ‖l p‖ ≤ 2)
    (ε : ℤˣ) (he : (ε:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p))
    (neg : patternRoot ε n * (∏ p : S, η p.val) = -1) :
    ∃ z : harmonicFiniteSmooth ν (fun _ => 2*n+1), z.val = B u₁ ∧ z ≠ 0 ∧
    let a := harmonicAxisPositive (harmonicUpperAxis n (harmonicRealization ν (fun _ => 2*n+1) z))
    let term := fun (s : ℂ) (i : ℕ) =>
      (rationalKronecker D (i+1):ℂ) * (a (i+1) / a 1) / (↑((i:ℝ)+1):ℂ)^s
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ s : ℂ, (n:ℝ)+3 < s.re →
        Summable (fun i => ‖term s i‖) ∧ HasSum (term s) (L s)) ∧
      L (n+1:ℕ) = 0 ∧
      ∀ L' : ℂ → ℂ, Differentiable ℂ L' → ∀ B : ℝ,
        (∀ x : ℝ, B < x → HasSum (term x) (L' x)) → L' = L := by
  have prop := harmonic_tensor_propagate ν E M J σ₀ (fun i => ir i _) B norm act
  refine harmonic_dual_pattern ν Nlev D hN hD η M J σ₀ j exh fell ir ind principal cond sign
    n T red irr B ?_ norm ?_ ?_ act l base bound ε he neg
  · exact fun x => prop T image (fun _ _ => red.2 _) x (.inl red.1)
  · intro x hx
    refine prop _ sm ?_ x (.inr fun i => ⟨adm i,hx i⟩)
    intro i m z hz
    exact harmonic_finite_translate ν (fun _ => 2*n+1) (harmonicInsert i.val m).1 ⟨z,hz⟩
  intro y hy x
  let Q : Submodule ℂ H := {
    carrier := {v | R (y,1) v = v}
    zero_mem' := map_zero _
    add_mem' := fun {a b} ha hb => (map_add _ a b).trans (congrArg₂ (· + ·) ha hb)
    smul_mem' := fun c v hv => (map_smul _ c v).trans (congrArg (c • ·) hv) }
  have cl : IsClosed (Q : Set H) := isClosed_eq (R (y,1)).continuous continuous_id
  refine prop Q (tail y hy) ?_ x (.inl cl)
  intro i m z hz
  have eq : y i = 1 := congrFun (show finiteProjection E y = 1 from hy.2) i
  change R (y,1) (R (harmonicInsert i.val m) z) = _
  rw [← traceRight_mul,harmonic_external_commute i.val (y,1) eq,traceRight_mul,
    show R (y,1) z = z from hz]

end QuadraticTwists.Hilbert.Hecke
