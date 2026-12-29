import HilbertHarmonicCanonicalFunctional
import HilbertLocalFamily
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
/-! §23, lines 5215–5235. Restrict the auxiliary table to its displayed
vectors and check compatibility from ordinary unit-shell values. -/
section Restrict
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {h : X} {c : ℕ} (T : NewvectorTable X h c)
local notation "P" => Submodule.span ℂ (insert T.v (Set.range T.W))

def harmonicTableSpan : NewvectorTable X h c where
  S := P
  embed := T.embed.comp (P).subtype
  embedding := T.embedding.comp Subtype.val_injective
  ι := T.ι
  kir := T.kir.comp (P).subtype
  inj := T.inj.comp Subtype.val_injective
  v := ⟨T.v,Submodule.subset_span (Set.mem_insert _ _)⟩
  hv := T.hv
  shell := T.shell
  W := fun j => ⟨T.W j,Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j,rfl⟩)⟩
  a := T.a
  values := T.values
  neg := T.neg
  zero := T.zero
  b := T.b
  q := T.q
  unram := T.unram
  special := T.special
  deep := T.deep

theorem harmonic_table_spans :
    let A := harmonicTableSpan T
    Submodule.span ℂ (insert A.v (Set.range A.W)) = ⊤ := by
  intro A
  let Q := Submodule.span ℂ (insert A.v (Set.range A.W))
  have le : P ≤ Q.map (P).subtype := by
    apply Submodule.span_le.mpr
    rintro x (rfl|⟨j,rfl⟩)
    · exact ⟨A.v,Submodule.subset_span (Set.mem_insert _ _),rfl⟩
    exact ⟨A.W j,Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j,rfl⟩),rfl⟩
  apply top_unique
  intro x _
  change x ∈ Q
  change ↥(P) at x
  obtain ⟨y,hy,e⟩ := le x.property
  exact (show y = x from Subtype.ext e) ▸ hy

end Restrict

variable {σ : L.D.Ω} {c : ℕ} (T : NewvectorTable (L.D.X σ) (L.h σ) c)

theorem harmonic_table_samples
    (units : ∀ j, ∀ᵐ y ∂L.P.ν, ‖y‖ = 1 →
      L.P.W σ (oldVector T j) y = if j = 0 then 1 else 0)
    (v : T.S) (hv : v ∈ Submodule.span ℂ (insert T.v (Set.range T.W))) (i : T.ι) :
    ∀ᵐ y ∂L.P.ν, ‖y‖ = 1 → L.P.W σ (T.embed v) y = T.kir v 0 i := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro x (rfl|⟨j,rfl⟩)
    · exact Eventually.of_forall fun y hy => by
        rw [T.hv,L.H.vector,T.shell]
        simp [unitIndicator,show y ∈ unitShell w from hy]
    filter_upwards [units j] with y hy hu
    rw [T.values]
    refine (hy hu).trans ?_
    by_cases h : j = 0
    · simp [h,T.zero]
    rw [if_neg h,T.neg _ (by omega)]
  · filter_upwards [kirillov_smul w L.D L.ψ L.P σ (L.h σ) 0] with y hy _
    simpa using hy
  · intro x z _ _ hx hz
    filter_upwards [hx,hz,harmonic_kirillov_add w L σ (T.embed x) (T.embed z)] with y a b e hu
    simp only [map_add,Pi.add_apply,e,a hu,b hu]
  intro a x _ hx
  filter_upwards [hx,kirillov_smul w L.D L.ψ L.P σ (T.embed x) a] with y hy e hu
  simp only [map_smul,Pi.smul_apply,e,hy hu,smul_eq_mul]

local notation "M" => ambientKirillov w L.D L.ψ L.P L.h L.H
local notation "R" => ambientRealization w L.D L.ψ L.P L.h L.H

def harmonicLevelSpan (B : LevelTable w M R σ c) : LevelTable w M R σ c where
  table := harmonicTableSpan B.table
  residue := B.residue
  translate := B.translate
  fixed := B.fixed


/-- Schmidt's unit normalization and negative-valuation support suffice
when the Kirillov translation rule is supplied on the newvector. -/
theorem harmonic_table_translate_units (B : LevelTable w M R σ c)
    {ε : ℂ} (J : FrickeData w M R B ε)
    (base : ∀ y, 1 ≤ ‖y‖ → L.P.W σ (oldVector B.table 0) y = if ‖y‖ = 1 then 1 else 0)
    (dil : ∀ j : ℕ, ∀ᵐ y ∂L.P.ν,
      L.P.W σ (L.D.ρ σ (torusAt w M R (J.a^j) (pow_ne_zero _ J.ne)) (oldVector B.table 0)) y =
        L.P.W σ (oldVector B.table 0) (J.a^j*y)) :
    ∀ j, ∀ᵐ y ∂L.P.ν, ‖y‖ = 1 →
      L.P.W σ (oldVector B.table j) y = if j = 0 then 1 else 0 := by
  intro j
  filter_upwards [dil j] with y hy hu
  have hq : 1 < ‖J.a‖ := by
    rw [J.norm]
    exact_mod_cast one_lt_absNorm w.maximalIdeal
  have hn : ‖J.a^j*y‖ = ‖J.a‖^j := by rw [norm_mul,norm_pow,hu,mul_one]
  rw [J.shifts j]
  refine hy.trans ?_
  rw [base _ (by rw [hn]; exact one_le_pow₀ hq.le),hn]
  by_cases hj : j = 0
  · simp [hj]
  rw [if_neg hj,if_neg (one_lt_pow₀ hq hj).ne']

def harmonicFamilyOfUnits (label : L.D.Ω → LocalLabel) (x : L.D.Ω → ℝ)
    (B : ∀ a, LevelTable w M R a (label a).1)
    (units : ∀ a j, ∀ᵐ y ∂L.P.ν, ‖y‖ = 1 →
      L.P.W a (oldVector (B a).table j) y = if j = 0 then 1 else 0)
    (fr : ∀ a, FrickeData w M R (B a) (labelSign (label a).2:ℂ))
    (t : fieldAt w) (ht : t ≠ 0) (common : ∀ a, (fr a).a = t)
    (levels : ℕ → Subgroup L.D.G)
    (mem : ∀ r g, g ∈ levels r ↔ ∃ m, levelRep w r m ∧ realizedRep w M R m = g)
    (opn : ∀ r, IsOpen (levels r : Set L.D.G))
    (compact : ∀ r, IsCompact (levels r : Set L.D.G))
    (positive : ∀ r, 0 < L.D.μ.real (levels r))
    (finite : ∀ r a, FiniteDimensional ℂ (invariantSpace L.D (levels r) a))
    (dim : ∀ r a, Module.finrank ℂ (invariantSpace L.D (levels r) a) = r+1-(label a).1)
    (sat : ∀ a, (label a).1 = 0 →
      (B a).table.b = (1+((B a).table.q:ℂ)⁻¹) * (x a:ℂ))
    (sp : ∀ a, (label a).1 = 1 → (B a).table.b^2 = (((B a).table.q:ℂ)⁻¹)^2) :
    LocalFamily w L.D L.ψ L.P L.h L.H label x where
  table := fun a => harmonicLevelSpan w L (B a)
  span := fun a => harmonic_table_spans (B a).table
  compatible := by
    intro a A v
    obtain ⟨i⟩ := (B a).table.u
    change ↥(Submodule.span ℂ (insert (B a).table.v (Set.range (B a).table.W))) at v
    filter_upwards [harmonic_table_samples w L (B a).table (units a) v.val v.property i] with y hy hu
    exact ⟨i,hy hu⟩
  fricke := fun a => ⟨(fr a).a,(fr a).ne,(fr a).norm,(fr a).sign,(fr a).shifts,(fr a).eigen⟩
  a := t
  ne := ht
  common := common
  levels := levels
  member := mem
  opn := opn
  compact := compact
  positive := positive
  finite := finite
  dim := dim
  satake := sat
  special := sp

end QuadraticTwists.Hilbert.Hecke
