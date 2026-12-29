import HilbertHarmonicProductDisk
import HilbertHarmonicCoefficientInsertion
import HilbertHarmonicConstantNAK
import HilbertTTRealCalibration
import HilbertRealPairing

/-! §24, 5474–5487. Two disks in coefficient coordinates. The positive
component acts on the constant monomial by the binomial expansion of
the automorphy factor. Reflection exchanges the components. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset
open scoped ContDiff
attribute [local instance] localMeas localBorel localProper hHaar
  projMeas projBorel localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
set_option maxHeartbeats 270000
set_option synthInstance.maxHeartbeats 40000
attribute [local instance] trace_product_haar trace_product_right
local notation "X" => ℓ²(Bool × ℕ, ℂ)

def harmonicMonomials : HilbertBasis (Bool × ℕ) ℂ X :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
local notation "B" => harmonicMonomials
local notation "v₀" => harmonicMonomials (false,0)

def harmonicDiskConstant (n : ℕ) (g : RealMatˣ) : ℂ :=
  ((Real.sqrt g.val.det : ℂ) * (2*Complex.I) / realDen g.val)^(n+1)

structure HarmonicMonomialAction (n : ℕ) (ρ : RealPGL → X ≃ₗᵢ[ℂ] X) : Prop where
  rep : ∀ g h u, ρ (g*h) u = ρ g (ρ h u)
  cont : ∀ u, Continuous (fun g => ρ g u)
  diagonal : ∀ θ u b q, (ρ (realClass (klRotation θ)) u) (b,q) =
    Complex.exp (θ * ttDiskRate n b q) * u (b,q)
  flip : ∀ u b q, (ρ (realClass realFlip) u) (b,q) = u (!b,q)
  expansion : ∀ g : RealMatˣ, 0 < g.val.det → ∀ (b : Bool) (q : ℕ),
    (Real.sqrt ((n+q).choose n : ℝ) : ℂ) * (ρ (realClass g) v₀) (b,q) =
    if b then 0 else conj (harmonicDiskConstant n g *
      ((↑((n+q).choose n) : ℂ) * (realDen (realFlip*g).val / realDen g.val)^q))

theorem harmonic_monomial_coord (u : X) (i : Bool × ℕ) :
    ⟪B i,u⟫_ℂ = u i := (harmonicMonomials.repr_apply_apply u i).symm

variable {n : ℕ} {ρ : RealPGL → X ≃ₗᵢ[ℂ] X}

theorem harmonic_monomial_rotation (a : HarmonicMonomialAction n ρ)
    (b : Bool) (q : ℕ) (θ : ℝ) :
    ttDiskOrbit ρ (B (b,q)) θ = Complex.exp (θ * ttDiskRate n b q) • B (b,q) := by
  apply lp.ext
  funext i
  obtain ⟨c,r⟩ := i
  unfold ttDiskOrbit
  rw [a.diagonal,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  have coord : (B (b,q) : X) (c,r) = (lp.single 2 (b,q) (1:ℂ) : X) (c,r) :=
    congrArg (fun u : X => u (c,r)) (harmonicMonomials.repr_self (b,q))
  rw [coord,lp.single_apply,Pi.single_apply]
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rfl
  simp

theorem harmonic_monomial_positive (a : HarmonicMonomialAction n ρ)
    (g : RealMatˣ) (hg : 0 < g.val.det) (b : Bool) (q : ℕ) :
    ⟪ρ (realClass g) v₀,B (b,q)⟫_ℂ =
      if b then 0 else harmonicDiskConstant n g *
        (ttDiskFactor n q * (realDen (realFlip*g).val / realDen g.val)^q) := by
  have hp : 0 < ((n+q).choose n : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right n q)
  have hn : (Real.sqrt ((n+q).choose n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  have sq : (Real.sqrt ((n+q).choose n : ℝ) : ℂ)^2 = ((n+q).choose n : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hp.le,Complex.ofReal_natCast]
  have h := congrArg (starRingEnd ℂ) (a.expansion g hg b q)
  rw [← inner_conj_symm,harmonic_monomial_coord]
  apply mul_left_cancel₀ hn
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true,map_mul,map_zero,
    Complex.conj_ofReal,starRingEnd_self_apply] at h ⊢
  · rw [h,← sq,ttDiskFactor]
    ring
  exact h.trans (mul_zero _).symm

theorem harmonic_monomial_input (a : HarmonicMonomialAction n ρ)
    (hn : 3 ≤ n) (ev : Even (n+1)) : LowestInput degreeHaar n ρ v₀ := by
  refine degree_lowest_input ?_ ?_ hn ev a.rep a.cont (harmonicMonomials.orthonormal.1 _)
  · intro g hg
    unfold lowestCoeff
    rw [← inner_conj_symm,harmonic_monomial_positive a g hg false 0]
    simp only [Bool.false_eq_true,if_false,ttDiskFactor,Nat.add_zero,Nat.choose_self,
      Nat.cast_one,Real.sqrt_one,Complex.ofReal_one,pow_zero,mul_one,harmonicDiskConstant,
      div_pow]
    rw [mul_pow,sqrt_det_weight ev hg]
    simp only [map_div₀,map_mul,map_pow,mul_neg,neg_mul,
      Complex.conj_ofReal,Complex.conj_I,map_ofNat]
  intro g hg
  have pos : 0 < (realFlip * g).val.det := by rw [flip_det]; exact neg_pos.mpr hg
  have e := harmonic_monomial_positive a _ pos true 0
  rw [← inner_conj_symm,harmonic_monomial_coord] at e
  have h : (ρ (realClass (realFlip*g)) v₀) (true,0) = 0 := by
    simpa using e
  rw [map_mul,a.rep,a.flip] at h
  rw [lowestCoeff,harmonic_monomial_coord]
  exact h

def harmonicMonomialVector (a : HarmonicMonomialAction n ρ) (hn : 3 ≤ n)
    (ev : Even (n+1)) : RealVector degreeHaar n where
  «X» := ℓ²(Bool × ℕ, ℂ)
  ρ := ρ
  v := v₀
  data := harmonic_monomial_input a hn ev

theorem harmonic_monomial_disk (a : HarmonicMonomialAction n ρ) (hn : 3 ≤ n)
    (ev : Even (n+1)) (μ : Measure RealPGL) :
    (harmonicDiskModel μ n ↔ μ = degreeHaar) ∧
    (∀ g, realTestPGL n ev g = (realDegree n : ℂ) * conj (lowestCoeff ρ v₀ g)) ∧
    (∫ g, realTestPGL n ev g * lowestCoeff ρ v₀ g ∂degreeHaar) = 1 := by
  have h := harmonic_monomial_input a hn ev
  refine ⟨⟨?_,?_⟩,lowest_projector h,(lowest_integral h).2⟩
  · rintro ⟨D,_,_⟩
    exact degree_lowest_unique D.data
  rintro rfl
  exact ⟨harmonicMonomialVector a hn ev,B,harmonic_monomial_rotation a⟩

theorem harmonic_monomial_pair (a : HarmonicMonomialAction n ρ)
    (b : Bool) (g : RealMatˣ) (hg : 0 < g.val.det) (c : Bool) (q : ℕ) :
    ⟪ρ (realClass (if b then realFlip*g else g)) v₀,B (c,q)⟫_ℂ =
      if b = c then ⟪ρ (realClass g) v₀,v₀⟫_ℂ *
        (ttDiskFactor n q * (realDen (realFlip*g).val / realDen g.val)^q) else 0 := by
  have h : ⟪ρ (realClass g) v₀,v₀⟫_ℂ = harmonicDiskConstant n g := by
    simpa [ttDiskFactor] using harmonic_monomial_positive a g hg false 0
  rw [h]
  cases b
  · cases c <;> simp [harmonic_monomial_positive a g hg]
  have flip : ⟪ρ (realClass (realFlip*g)) v₀,B (c,q)⟫_ℂ =
      ⟪ρ (realClass g) v₀,B (!c,q)⟫_ℂ := by
    rw [← inner_conj_symm,← inner_conj_symm _ (B (!c,q)),
      harmonic_monomial_coord,harmonic_monomial_coord,map_mul,a.rep,a.flip]
  cases c <;> simp only [if_true,flip,harmonic_monomial_positive a g hg] <;> simp

def harmonicMonomialFactor (μ : Measure RealPGL) (hμ : μ = degreeHaar)
    (a : HarmonicMonomialAction n ρ) (hn : 3 ≤ n)
    (ev : Even (n+1)) : RealVector μ n where
  «X» := ℓ²(Bool × ℕ, ℂ)
  ρ := ρ
  v := v₀
  data := hμ.symm ▸ harmonic_monomial_input a hn ev

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
variable (E : Finset (FinitePlace F))
    (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    {ι : Type}
local notation "m" => finitePGLHaar F
local notation "Ω" => traceVolume m η
local notation "H₀" => Lp ℂ 2 Ω
variable (Y : ∀ w : FinitePlace F, HarmonicKirillovData w)
    (x : ∀ w, ι → (harmonicKirillovPlace w (Y w)).D.Ω) (H : ℕ → InfinitePlace F → ℕ)
    (D₀ : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y w)))
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
local notation "M₀" => (fun w => harmonicKirillovPlace w (Y w))
local notation "n₀" => (fun k j => 2*H k j-1)
set_option quotPrecheck false
local notation "X₀" => (fun i w => (M₀ w).D.X (x w i))
local notation "u₀" => (fun i w => harmonicGoodUnit w (Y w) (D₀ w) (x w i))

set_option maxHeartbeats 300000 in
theorem harmonic_monomial_product (k : ℕ) (i : ι) (hh : ∀ j, 2 ≤ H k j)
    (hη : ∀ j, η j = degreeHaar)
    (A : V → RealPGL → X ≃ₗᵢ[ℂ] X)
    (act : ∀ j, HarmonicMonomialAction (n₀ k j) (A j)) :
    let arch := fun j => harmonicMonomialFactor (η j) (hη j) (act j) (by have := hh j; dsimp; omega)
      (by have := hh j; exact ⟨H k j,by dsimp; omega⟩)
    let K := ∏ j, 2 * (H k j:ℝ)
    let J := Places (mixedPrimeSet E) K
    (∀ j, harmonicDiskModel (η j) (n₀ k j)) ∧
    ∀ t : (∀ w : ↥E, X₀ i w.val) → (∀ j : J, X₀ i (goodPlace j)) →
      (∀ j, (arch j).X) → H₀,
    (∀ u b c, t u b c ∈ Q i) →
    harmonicSmallExtensions (F:=F) (ι:=ι) E η Y x D₀ K (n₀ k) i arch t →
    (∃ φ : TraceQuotient F → ℂ, Continuous φ ∧
      ⇑(t (fun w => (M₀ w.val).h (x w.val i)) (fun j => u₀ i (goodPlace j))
        (fun j => (arch j).v)) =ᵐ[Ω] φ ∧ ∃ b : ℝ, ∀ y, ‖φ y‖ ≤ b) →
    (∀ j : V,
        ∃ (Z : Type) (_ : AddCommGroup Z) (_ : Module ℂ Z) (_ : UniformSpace Z)
          (_ : IsUniformAddGroup Z) (_ : ContinuousSMul ℂ Z) (_ : BaireSpace Z)
          (_ : FirstCountableTopology Z) (σ : RealPGL →* Module.End ℂ Z) (e : Z) (T₀ : Z →ₗ[ℂ] X),
          Continuous T₀ ∧ T₀ e = v₀ ∧ (∀ g z, T₀ (σ g z) = (A j) g (T₀ z)) ∧
          (∀ z, ContDiff ℝ ∞ (fun θ => T₀ (σ (realClass (klRotation θ)) z))) ∧
          ∀ d f : Z →L[ℂ] ℂ,
            (∀ b : ℝ, ∀ z, d (σ (realClass (axisUnit b)) z) = charOne b * d z) →
            (∀ b : ℝ, ∀ z, f (σ (realClass (axisUnit b)) z) = charOne b * f z) →
            ∀ z w, d z * f w = d w * f z) →
    harmonicProductDisk (F:=F) (ι:=ι) E η Y x H D₀ Q k i := by
  intro arch K J
  constructor
  · exact fun j => ⟨arch j,B,harmonic_monomial_rotation (act j)⟩
  intro t mem small low smooth
  exact ⟨arch,t,mem,small,low,fun j =>
    ⟨B,harmonic_monomial_rotation (act j),harmonic_monomial_pair (act j),smooth j⟩⟩

end QuadraticTwists.Hilbert.Hecke
