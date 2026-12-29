import HilbertWhittakerPacketLift
import HilbertWhittakerPacketSlice

/-! §24. Archimedean factorization for fixed finite blocks. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable trace_product_haar traceVolume_openPos
  adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
  localMeas localBorel localProper hHaar trace_product_right
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 5000000


variable {F : Type} [Field F] [NumberField F] [Countable F] [IsTotallyReal F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "Λ" => MonoidHom.range (diagonalPGL F)

variable (v : InfinitePlace F) (E : Finset (FinitePlace F))
    (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (hc : ∀ w, BallConductor (F:=F) w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (hbad : ∀ w ∉ E, localExponent (differentIdeal ℤ (𝓞 F)) w = 0)
    (ψ : AdeleRing (𝓞 F) F → ℂ)
    (hpψ : ∀ b : F, ψ (algebraMap F (AdeleRing (𝓞 F) F) b) = 1)
    (productψ : ∀ y, ψ y = (∏ᶠ w, τ w (y.2 w.maximalIdeal)) *
      ∏ j, charOne (archCoord j (y.1 j)))
    (μ : Measure (AdeleRing (𝓞 F) F)) [μ.IsAddHaarMeasure]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s μ)

variable [μ.Regular] (vol : (μ.restrict s).real Set.univ = 1)

variable (m : Measure (FinitePGL F)) (ν : InfinitePlace F → Measure RealPGL)
    [m.IsHaarMeasure] [∀ j, (ν j).IsHaarMeasure]

local notation "Ω" => traceVolume m ν
local notation "W" => whittakerLinear v E τ L hc hbad ψ hpψ productψ μ s axis vol Ω


variable {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : Set (Ideal (𝓞 F))} {K : ℝ}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {r : Places S K → ℕ} {x : ι → Places S K → ℝ} {n : InfinitePlace F → ℕ}
    (P : PacketModel E τ L component l r x ν n H)
    (i : l) (u : BadVectors E τ L component i.val)
    (b : ∀ j, (P.good i j).X) 

variable {Z : InfinitePlace F → Type}
    [∀ k, AddCommGroup (Z k)] [∀ k, Module ℂ (Z k)] [∀ k, TopologicalSpace (Z k)]
    [∀ k, IsTopologicalAddGroup (Z k)] [∀ k, ContinuousSMul ℂ (Z k)]
    [∀ k, FirstCountableTopology (Z k)] [∀ k, BaireSpace (Z k)]

include v hc hbad hpψ productψ axis vol in
theorem packetArch_product
    (A : H →ₗᵢ[ℂ] Lp ℂ 2 Ω)
    (hr : ∀ g y, A (P.ρ g y) = traceRight m ν g (A y))
    (j : ∀ k, Z k →ₗ[ℂ] (P.arch i k).X) (hj : ∀ k, Continuous (j k))
    (a : ∀ k, ℝ → Z k →ₗ[ℂ] Z k)
    (ha : ∀ k t y, j k (a k t y) = (P.arch i k).ρ (localClass (axisUnit t)) (j k y))
    (e : ∀ k, Z k) (ℓ : ∀ k, Z k →ₗ[ℂ] ℂ)
    (hn : ∀ k, ℓ k (e k) = 1)
    (hl : ∀ k, Continuous (ℓ k))
    (heq : ∀ k t y, ℓ k (a k t y) = charOne t * ℓ k y)
    (hu : ∀ k, Continuous (ℓ k) → (∀ t y, ℓ k (a k t y) = charOne t * ℓ k y) →
      ∀ (d : Z k →ₗ[ℂ] ℂ), Continuous d →
      (∀ t y, d (a k t y) = charOne t * d y) → ∃ r : ℂ, d = r • ℓ k)
    (f : (∀ k, Z k) → TraceGroup F → ℂ) (hf : ∀ z, Continuous (f z))
    (he : ∀ z, (fun g => A (P.pure i u b (fun k => j k (z k))) (leftProjection Λ g))
      =ᵐ[m.prod (Measure.pi ν)] f z)
    (z : ∀ k, Z k) :
    (∫ t in s, conj (ψ t) * f z (axisUnipotent t) ∂μ) =
      (∫ t in s, conj (ψ t) * f e (axisUnipotent t) ∂μ) * ∏ k, ℓ k (z k) := by
  let J := fun (y : ∀ k, Z k) => ∫ t in s, conj (ψ t) * f y (axisUnipotent t) ∂μ
  have step (k : InfinitePlace F) (y : ∀ k, Z k) :
      J y = J (Function.update y k (e k)) * ℓ k (y k) := by
    let c := fun w => j w (y w)
    have hupdate (d : Z k) :
        (fun w => j w (Function.update y k d w)) = Function.update c k (j k d) := by
      funext w
      by_cases hw : w = k
      · subst w
        simp
      simp only [Function.update_of_ne hw,c]
    have hrep (d : Z k) :
        (fun g => A (P.pure i u b (Function.update c k (j k d))) (leftProjection Λ g))
          =ᵐ[m.prod (Measure.pi ν)] f (Function.update y k d) := by
      rw [← hupdate]
      exact he _
    obtain ⟨T,hT,_,_,hw,_,hi⟩ := packetArch_lift v E τ L hc hbad ψ hpψ productψ μ s axis vol
      m ν P i u b c k (j k) A (hj k) (fun d => f (Function.update y k d)) (fun d => hf (Function.update y k d)) hrep
    have hact (t : ℝ) (d : Z k) : W (T (a k t d)) = charOne t * W (T d) := by
      rw [packetArch_intertwine E τ L m ν P i u b c k (j k) A hr (a k) (ha k) T hT,
        whittakerLinear_unipotent,realPlace_character ψ τ (by simpa using hpψ 0) productψ]
    obtain ⟨r,h⟩ := hu k (hl k) (heq k) ((W).comp T) hw hact
    have hval (d : Z k) : J (Function.update y k d) = r * ℓ k d :=
      (hi d).symm.trans (LinearMap.congr_fun h d)
    rw [hval (e k),hn,mul_one]
    simpa only [Function.update_eq_self] using hval (y k)
  have aux (S : Finset (InfinitePlace F)) (y : ∀ k, Z k) (hy : ∀ k ∉ S, y k = e k) :
      J y = J e * ∏ k ∈ S, ℓ k (y k) := by
    induction S using Finset.induction_on generalizing y with
    | empty =>
      rw [show y = e from funext fun k => hy k (by simp),Finset.prod_empty,mul_one]
    | @insert k S hk ih =>
      let w := Function.update y k (e k)
      have hw (r : InfinitePlace F) (hr : r ∉ S) : w r = e r := by
        by_cases h : r = k
        · subst r
          exact Function.update_self _ _ _
        rw [show w r = y r from Function.update_of_ne h _ _]
        exact hy r (by simp [hr,h])
      have hprod : (∏ r ∈ S, ℓ r (w r)) = ∏ r ∈ S, ℓ r (y r) := by
        apply Finset.prod_congr rfl
        intro r h
        have hn' : r ≠ k := fun h' => hk (h' ▸ h)
        rw [show w r = y r from Function.update_of_ne hn' _ _]
      rw [step k y,ih w hw,hprod,Finset.prod_insert hk,mul_assoc,mul_comm _ (ℓ k (y k))]
  exact aux Finset.univ z (by simp)

end QuadraticTwists.Hilbert.Hecke
