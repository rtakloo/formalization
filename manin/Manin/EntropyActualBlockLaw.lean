import Manin.EntropyGlobalRecordCoherence
import Manin.EntropyPrimeWindowLaw

/-! The unrestricted §28 law conditional on local §20 contact data.
The group, Haar measure, open subgroup and contact set must be supplied
at each selected prime. No uniformity of the coset weights is assumed. -/

namespace Manin.Contact62
noncomputable section
open MeasureTheory Set Replay Replay.Canonical
open scoped Classical ENNReal

/-- The local product group at one prime, with a positive relatively compact
measurable contact type. Only openness of the subgroup is needed. -/
structure Contact where
  G : Type
  [grp : Group G]
  [top : TopologicalSpace G]
  [tgroup : IsTopologicalGroup G]
  [meas : MeasurableSpace G]
  [borel : BorelSpace G]
  K : OpenSubgroup G
  μ : Measure G
  [haar : Measure.IsHaarMeasure μ]
  C : Set G
  measurable : MeasurableSet C
  compact : IsCompact (closure C)
  pos : 0 < μ C

attribute [instance] Contact.grp Contact.top Contact.tgroup Contact.meas Contact.borel Contact.haar

namespace Contact
variable (a : Contact)

abbrev Q := a.G ⧸ a.K.toSubgroup

def proj : a.G → a.Q := QuotientGroup.mk

/-- The convention is gK, with no normality assumption on K. -/
theorem proj_eq (g h : a.G) : a.proj g = a.proj h ↔ g⁻¹ * h ∈ a.K :=
  QuotientGroup.eq

theorem continuous_proj : Continuous a.proj := QuotientGroup.continuous_mk

theorem measurable_preimage (s : Set a.Q) : MeasurableSet (a.proj ⁻¹' s) :=
  ((isOpen_discrete s).preimage a.continuous_proj).measurableSet

theorem finite_image : (a.proj '' a.C).Finite :=
  ((a.compact.image a.continuous_proj).finite (by infer_instance)).subset
    (image_mono subset_closure)

/-- Keep the whole image, including points of mass zero. -/
abbrev Coset := ↥(a.proj '' a.C)

instance : Fintype a.Coset := a.finite_image.fintype

def pushed : Measure a.Q := (ProbabilityTheory.cond a.μ a.C).map a.proj

theorem pushed_apply (s : Set a.Q) :
    a.pushed.real s = a.μ.real (a.C ∩ a.proj ⁻¹' s) / a.μ.real a.C := by
  have hm : Measurable a.proj := fun t _ => a.measurable_preimage t
  have hs : MeasurableSet s := a.measurable_preimage s
  rw [pushed, measureReal_def, Measure.map_apply hm hs,
    ProbabilityTheory.cond_apply a.measurable, ENNReal.toReal_mul, ENNReal.toReal_inv,
    div_eq_mul_inv, mul_comm]
  rfl

theorem pushed_outside (s : Set a.Q) (h : Disjoint s (a.proj '' a.C)) :
    a.pushed s = 0 := by
  have hm : Measurable a.proj := fun t _ => a.measurable_preimage t
  have hs : MeasurableSet s := a.measurable_preimage s
  have he : a.C ∩ a.proj ⁻¹' s = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp fun ⟨x, hx⟩ =>
      Set.disjoint_left.mp h hx.2 ⟨x, hx.1, rfl⟩
  rw [pushed, Measure.map_apply hm hs, ProbabilityTheory.cond_apply a.measurable,
    he, measure_empty, mul_zero]

def mass (c : a.Coset) : ℝ := a.pushed.real {c.val}

theorem mass_nonneg (c : a.Coset) : 0 ≤ a.mass c := measureReal_nonneg

theorem mass_one : ∑ c : a.Coset, a.mass c = 1 := by
  let f : a.Coset → Set a.G := fun c => a.C ∩ a.proj ⁻¹' {c.val}
  have hd : Pairwise (Function.onFun Disjoint f) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hx hy => hij (Subtype.ext ?_)
    exact (show a.proj x = i.val from hx.2).symm.trans hy.2
  have hu : (⋃ c : a.Coset, f c) = a.C := by
    ext x
    rw [mem_iUnion]
    exact ⟨fun ⟨_, h⟩ => h.1, fun hx => ⟨⟨a.proj x, x, hx, rfl⟩, hx, rfl⟩⟩
  have hm : ∀ i, MeasurableSet (f i) := fun _ => a.measurable.inter (a.measurable_preimage _)
  have ht : a.μ a.C ≠ ⊤ := measure_ne_top_of_subset subset_closure a.compact.measure_lt_top.ne
  have hf : ∀ i, a.μ (f i) ≠ ⊤ := fun _ => measure_ne_top_of_subset inter_subset_left ht
  simp only [mass, pushed_apply, ← Finset.sum_div]
  rw [← measureReal_iUnion_fintype hd hm hf, hu]
  exact div_self (ENNReal.toReal_pos a.pos.ne' ht).ne'

end Contact


variable {α : Type} [Fintype α] {P : ℕ → α → Type}
    (D : ∀ d a, P d a → Contact) (π : ∀ d, (∀ a, P d a) → ℝ) {T B : ℕ}

/-- The local choices depend on the selected primes. -/
abbrev Fib (d : ℕ) (p : ∀ a, P d a) := ∀ a, (D d a (p a)).Coset

abbrev Block (d : ℕ) := Σ p : (∀ a, P d a), Fib D d p

def weight (d : ℕ) (x : Block D d) : ℝ :=
  π d x.1 * ∏ a, (D d a (x.1 a)).mass (x.2 a)

/-- Forgetting the cosets recovers the prime law even over zero-mass tuples. -/
theorem prime_marginal (d : ℕ) (p : ∀ a, P d a) :
    (∑ c : Fib D d p, weight D π d ⟨p, c⟩) = π d p := by
  simp only [weight, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun a => (D d a (p a)).mass)]
  simp [Contact.mass_one]

variable [∀ d a, Fintype (P d a)]

theorem joint_laws (l : Laws π T) : Laws (weight D π) T := by
  refine ⟨l.positive, fun d x => mul_nonneg (l.nn d x.1)
    (Finset.prod_nonneg fun _ _ => Contact.mass_nonneg _ _), ?_⟩
  intro d
  rw [Fintype.sum_sigma]
  simp only [prime_marginal, l.one]

variable (ξ : ∀ d a, P d a → ℝ)

/-- §28 permits more general slot weights than the §19 reciprocal law. -/
def primes (d : ℕ) (p : ∀ a, P d a) : ℝ := ∏ a, ξ d a (p a)

omit [∀ d a, Fintype (P d a)] in
theorem slot_product (d : ℕ) (x : Block D d) :
    weight D (primes ξ) d x =
      ∏ a, ξ d a (x.1 a) * (D d a (x.1 a)).mass (x.2 a) := by
  rw [Finset.prod_mul_distrib]
  rfl

theorem slot_prime_laws (hT : 0 < T) (hn : ∀ d a p, 0 ≤ ξ d a p)
    (hu : ∀ d a, ∑ p, ξ d a p = 1) : Laws (primes ξ) T := by
  refine ⟨hT, fun d p => Finset.prod_nonneg (fun a _ => hn d a (p a)), ?_⟩
  intro d
  unfold primes
  rw [← Fintype.prod_sum (ξ d)]
  exact Finset.prod_eq_one fun a _ => hu d a

theorem slot_laws (hT : 0 < T) (hn : ∀ d a p, 0 ≤ ξ d a p)
    (hu : ∀ d a, ∑ p, ξ d a p = 1) : Laws (weight D (primes ξ)) T :=
  joint_laws D _ (slot_prime_laws ξ hT hn hu)

/-- Flatten the direct tree without identifying coincident values at different tags. -/
def rawEquiv (T B : ℕ) : Raw58 (Block D) T B ≃
    EntropyIndexedTail (Block D) T 0 B × (Fin B → Fin T) :=
  Equiv.prodCongr (entropyTailEquiv (Block D) T 0 B) (Equiv.refl _)

omit [∀ d a, Fintype (P d a)] in
/-- The direct tree carries one joint weight per occurrence and B uniform integers. -/
theorem raw_product (x : Raw58 (Block D) T B) :
    rawMass58 (weight D π) x =
      (∏ k : Fin (entropyLeaves T B).length,
        weight D π (entropyTarget 0 ((entropyLeaves T B).get k))
          ((rawEquiv D T B x).1 k)) * (1 / T : ℝ) ^ B := by
  rw [rawMass58, entropy_tail_product]
  rfl

theorem raw_nonneg (l : Laws π T) (x : Raw58 (Block D) T B) :
    0 ≤ rawMass58 (weight D π) x := by
  rw [raw_product]
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => (joint_laws D π l).nn _ _)
    (by positivity)

theorem common_nonneg (l : Laws π T) (x : Pool Unit (Block D) T 0 B) :
    0 ≤ poolMass (weight D π) primeStageSeed.e x :=
  pool_nn (l := joint_laws D π l) (a := primeStageSeed) x

theorem common_one (l : Laws π T) :
    (∑ x : Pool Unit (Block D) T 0 B, poolMass (weight D π) primeStageSeed.e x) = 1 :=
  pool_one (l := joint_laws D π l) (a := primeStageSeed)

/-- Project away only the extra stage-zero copies and integer of the common sample. -/
theorem raw_marginal (l : Laws π T) (g : Raw58 (Block D) T B → ℝ) :
    (∑ x : Pool Unit (Block D) T 0 B,
      poolMass (weight D π) primeStageSeed.e x * g (project58 x)) =
    ∑ y, rawMass58 (weight D π) y * g y :=
  marginal58 (joint_laws D π l) g

theorem raw_one (l : Laws π T) :
    (∑ x : Raw58 (Block D) T B, rawMass58 (weight D π) x) = 1 := by
  have h := raw_marginal D π l (B := B) (fun _ => 1)
  simp only [mul_one] at h
  exact h.symm.trans (common_one D π l)

/-- In the unrestricted model the individual slot windows may overlap. -/
theorem slot_raw_law (hT : 0 < T) (hn : ∀ d a p, 0 ≤ ξ d a p)
    (hu : ∀ d a, ∑ p, ξ d a p = 1) :
    (∀ x : Raw58 (Block D) T B, 0 ≤ rawMass58 (weight D (primes ξ)) x) ∧
    (∑ x : Raw58 (Block D) T B, rawMass58 (weight D (primes ξ)) x) = 1 :=
  ⟨raw_nonneg D _ (slot_prime_laws ξ hT hn hu), raw_one D _ (slot_prime_laws ξ hT hn hu)⟩

/- This specialization uses disjoint windows across the entire grid.
   The preceding unrestricted construction needs no such separation. -/
section Grid
open NumberField
variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {S : Finset ℕ} (w : UnitaryMarkWindows K S (Fin B × α)) (hB : 0 < B)
    (L : ∀ b a, ↥(w.window (b, a)) → Contact)

/-- Reuse the fixed grid at each occurrence of the same stage. -/
abbrev grid (d : ℕ) (a : α)
    (p : ↥((primeStageWindow w (primeStageOrdinal hB d)).window a)) : Contact :=
  L (primeStageOrdinal hB d) a p

abbrev gridWeight := weight (grid w hB L) (primeStageWeight w hB)

/-- The prime component of the joint law is exactly bootstrap's reciprocal law. -/
theorem grid_marginal (d : ℕ) (p : PrimeStageBlock w hB d) :
    (∑ c : Fib (grid w hB L) d p, gridWeight w hB L d ⟨p, c⟩) =
      primeStageWeight w hB d p :=
  prime_marginal (grid w hB L) (primeStageWeight w hB) d p

variable (hw : ∀ b : Fin B, ∀ a : α, (w.window (b, a)).Nonempty) (hT : 0 < T)

include hw hT in
theorem grid_laws : Laws (gridWeight w hB L) T :=
  joint_laws _ _ (prime_stage_laws w hB hw hT)

include hw hT in
theorem grid_raw_law :
    (∀ x : Raw58 (Block (grid w hB L)) T B, 0 ≤ rawMass58 (gridWeight w hB L) x) ∧
    (∑ x : Raw58 (Block (grid w hB L)) T B, rawMass58 (gridWeight w hB L) x) = 1 :=
  ⟨raw_nonneg _ _ (prime_stage_laws w hB hw hT), raw_one _ _ (prime_stage_laws w hB hw hT)⟩

end Grid
end
end Manin.Contact62

#print axioms Manin.Contact62.Contact.proj_eq
#print axioms Manin.Contact62.Contact.continuous_proj
#print axioms Manin.Contact62.Contact.measurable_preimage
#print axioms Manin.Contact62.Contact.finite_image
#print axioms Manin.Contact62.Contact.pushed_apply
#print axioms Manin.Contact62.Contact.pushed_outside
#print axioms Manin.Contact62.Contact.mass_nonneg
#print axioms Manin.Contact62.Contact.mass_one
#print axioms Manin.Contact62.prime_marginal
#print axioms Manin.Contact62.joint_laws
#print axioms Manin.Contact62.slot_product
#print axioms Manin.Contact62.slot_prime_laws
#print axioms Manin.Contact62.slot_laws
#print axioms Manin.Contact62.raw_product
#print axioms Manin.Contact62.raw_nonneg
#print axioms Manin.Contact62.common_nonneg
#print axioms Manin.Contact62.common_one
#print axioms Manin.Contact62.raw_marginal
#print axioms Manin.Contact62.raw_one
#print axioms Manin.Contact62.slot_raw_law
#print axioms Manin.Contact62.grid_marginal
#print axioms Manin.Contact62.grid_laws
#print axioms Manin.Contact62.grid_raw_law
