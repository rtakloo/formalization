import HilbertAdjointConductorCap
import HilbertAdjointLiftFiber

/-! Manuscript v1.tex §29, lines 6897–6914. J. Thorner and A. Zaman,
An unconditional GL_n large sieve, Adv. Math. 378 (2021), 107529,
arXiv:1906.07717, pp. 1–3 and 5, (1.4), Theorem 1.2 and (2.2).
Use the universal unitary cuspidal GL₃ family normalized on the
diagonal positive reals. Its density estimate is an external input.
The multiset records zeros with multiplicity. The proof only uses
membership and counts. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter Real
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "Xχ" => (mellinClass F →* ℂˣ)
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

def adjointTZPower : ℝ := 10^7 * 3^4

def adjointTZHeight (K : ℝ) := 2 * log K ^ 2

theorem adjoint_density_image {Λ : Type} (d : ℕ)
    (family : ℝ → Finset Λ) (zeros : Λ → ℝ → ℝ → Multiset ℂ) (B : ℝ)
    (tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((zeros u σ T).card:ℝ)) ≤
        B * (Q*T^d)^(adjointTZPower * (1-σ)))
    (K : ℝ) (hk : 3 ≤ K) (s : Finset Λ) (sub : s ⊆ family (K^(2+1:ℝ))) :
    let σ := 1-2*adjointEta 2 adjointTZPower d
    let T := adjointTZHeight K
    (∑ u ∈ s, ((zeros u σ T).card:ℝ)) ≤
      B * (K^(2+1:ℝ)*T^d)^(adjointTZPower * (1-σ)) := by
  intro σ T
  obtain ⟨hl,hu⟩ := adjoint_eta_bound 2 adjointTZPower d (by norm_num)
    (by unfold adjointTZPower; positivity)
  have ht : 1 ≤ T := by
    have h : 1 ≤ log K := (le_log_iff_exp_le (by linarith)).mpr (by linarith [exp_one_lt_d9])
    unfold T adjointTZHeight
    nlinarith
  refine (sum_le_sum_of_subset_of_nonneg sub (fun u _ _ => Nat.cast_nonneg _)).trans ?_
  exact tz _ _ _ (Real.one_le_rpow (by linarith) (by norm_num)) ht
    (by unfold σ; linarith) (by unfold σ; linarith)

variable [IsTotallyReal F]
theorem adjoint_density_family {Λ : Type} (E : Finset P)
    (level : P → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (family : ℝ → Finset Λ) (unitaryCuspidalGL3 : Λ → Prop)
    (central : Λ → ℝ → ℂ) (C : Λ → ℝ) (L : Λ → ℂ → ℂ)
    (zeros : Λ → ℝ → ℝ → Multiset ℂ)
    (univLaw : ∀ Q u, u ∈ family Q ↔ unitaryCuspidalGL3 u ∧
      (∀ t : ℝ, 0 < t → central u t = 1) ∧ C u ≤ Q)
    (zeroLaw : ∀ u, unitaryCuspidalGL3 u → ∀ σ T : ℝ, ∀ z : ℂ,
      z ∈ zeros u σ T ↔ L u z = 0 ∧ σ < z.re ∧ |z.im| ≤ T)
    (tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((zeros u σ T).card:ℝ)) ≤
        B * (Q*T^(Module.finrank ℚ F))^(adjointTZPower * (1-σ)))
    (cond : ∀ w : P, ((fieldAt w)ˣ →* ℂˣ) → ℕ)
    (hc0 : ∀ w ν, cond w ν = 0 ↔ ∀ u, adjointRayUnit w 0 u → ν u = 1)
    (hc : ∀ w ν, (∀ x, ν x ^ 2 = 1) → ∀ m, cond w ν ≤ m →
      ∀ u, adjointRayUnit w m u → ν u = 1)
    (sq : ∀ w ∈ E, ∃ (R : Type) (_ : CommGroup R) (_ : Fintype R)
      (quot : (fieldAt w)ˣ →* R), Function.Surjective quot ∧ ∀ x, quot x = 1 → ∃ y, x = y^2)
    (ray : ∀ m : P → ℕ, (∀ w ∉ E, m w = 0) →
      ∃ (R : Type) (_ : CommGroup R) (_ : Fintype R) (quot : mellinClass F →* R),
        Function.Surjective quot ∧ ∀ x, quot x = 1 → ∃ y : Uˣ,
          (y : mellinClass F) = x ∧ (∀ v, 0 < (mellinRealUnit v y).val) ∧
          ∀ w, adjointRayUnit w (m w) (mellinFiniteUnit w y)) :
    ∃ X : Finset Xχ, (1 : Xχ) ∈ X ∧
    ∀ᶠ K : ℝ in atTop, ∀ (k : V → ℕ), (∀ v, 1 ≤ k v) → (∏ v, (k v:ℝ)) = K →
    ∀ (ι : Type) (Ω D : Finset ι) (lift : ι → Λ)
      (ω : ι → Xχ) (twisted : Xχ → ι → ι → Prop)
      (agree : ι → ι → P → Prop),
    (∀ i ∈ Ω, ∀ j ∈ Ω, ω i = ω j) →
    (∀ i ∈ Ω \ D, ∀ j ∈ Ω \ D, lift i = lift j → ∀ᶠ w in cofinite, agree i j w) →
    (∀ i ∈ Ω \ D, ∀ j ∈ Ω \ D, (∀ᶠ w in cofinite, agree i j w) → ∃ χ, twisted χ i j) →
    (∀ χ i j k, twisted χ i j → twisted χ i k → j = k) →
    (∀ χ i j, i ∈ Ω → j ∈ Ω → twisted χ i j →
      (∀ x, ω j x = ω i x * χ x ^ 2) ∧
      ∃ ν : ∀ w : P, (fieldAt w)ˣ →* ℂˣ,
        (∀ y : Uˣ, (∀ v, 0 < (mellinRealUnit v y).val) →
          χ (y : mellinClass F) = ∏ᶠ w, ν w (mellinFiniteUnit w y)) ∧
        ∀ w ∉ E, ∃ μ₁ μ₂, cond w μ₁ = 0 ∧ cond w μ₂ = 0 ∧
          cond w (μ₁ * ν w) + cond w (μ₂ * ν w) = 0) →
    ∀ H : ℝ, (D.card:ℝ) ≤ H →
    (∀ i ∈ Ω \ D, unitaryCuspidalGL3 (lift i) ∧
      (∀ t : ℝ, 0 < t → central (lift i) t = 1) ∧
      ∃ (T : Finset P) (A : P → ℝ), E ⊆ T ∧
        (∀ w ∈ T, adjointWDRealization (A w) (if w ∈ E then level w else 0)) ∧
        C (lift i) = ((NumberField.discr F).natAbs:ℝ)^3 *
          adjointFiniteCost T A * ∏ v, adjointArchCost 3 (k v)) →
    let η := adjointEta 2 adjointTZPower (Module.finrank ℚ F)
    let bad := Ω.filter fun i => i ∈ D ∨
      ∃ z : ℂ, L (lift i) z = 0 ∧ 1-η ≤ z.re ∧ |z.im| ≤ adjointTZHeight K
    (bad.card:ℝ) ≤ (H + B * X.card) * K^(1/16:ℝ) := by
  obtain ⟨X,h1,hX⟩ := adjoint_lift_fiber E cond hc0 hc sq ray
  refine ⟨X,h1,?_⟩
  have hcut := adjoint_analytic_cutoff E level (((NumberField.discr F).natAbs:ℝ)^3) 3
    (by positivity) (by norm_num)
  filter_upwards [hcut,eventually_ge_atTop (3:ℝ)] with K hK hk
  intro k hmin hprod ι Ω D lift ω twisted agree same equal ram unique data H hD members
  obtain ⟨_,tw,fib,_⟩ := hX ι Λ Ω D lift ω twisted agree same equal ram unique data
  let s := (Ω \ D).image lift
  have sub : s ⊆ family (K^(2+1:ℝ)) := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨hc,hω,T,A,hT,hA,eq⟩ := members i hi
    exact (univLaw _ _).mpr ⟨hc,hω,eq.le.trans (hK T hT A hA k hmin hprod)⟩
  let N := fun u σ T => (zeros u σ T).card
  refine adjoint_exceptional K 2 adjointTZPower B H (Module.finrank ℚ F) (by linarith)
    (by norm_num) (by unfold adjointTZPower; positivity) hb Ω D hD s X lift tw
    (fun u z => L u z = 0) N (fun i hi => mem_image_of_mem lift hi) fib ?_
    (adjoint_density_image _ family zeros B tz K hk s sub)
  intro u hu σ T z hz hσ ht
  have hc := ((univLaw _ _).mp (sub hu)).1
  exact Multiset.card_pos_iff_exists_mem.mpr ⟨z,(zeroLaw u hc σ T z).mpr ⟨hz,hσ,ht⟩⟩

end QuadraticTwists.Hilbert.Hecke
