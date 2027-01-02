import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.AlgebraicGeometry.IdealSheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Embeddings
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The rational specialization in Lemma A.1

Theorem A is an explicit external input. The API for the source geometry
is parameterized where the source and this project use different libraries.
-/

namespace Manin.V0
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter NumberField
open scoped Classical

variable {X : Scheme.{0}} {k : Type} [Field k]

abbrev sp (R : Type) [CommRing R] := Spec (.of R)
abbrev spMap {R S : Type} [CommRing R] [CommRing S] (h : R →+* S) : sp S ⟶ sp R :=
  Spec.map (CommRingCat.ofHom h)
abbrev supp {R : Type} [CommRing R] [IsLocalRing R] (x : sp R ⟶ X) : X :=
  x.base (IsLocalRing.closedPoint R)
abbrev Pt (π : X ⟶ sp k) (F : Type) [Field F] [Algebra k F] :=
  {x : sp F ⟶ X // x ≫ π = spMap (algebraMap k F)}
abbrev AlgPt (π : X ⟶ sp k) := Pt π (AlgebraicClosure k)

variable {π : X ⟶ sp k}

def extend (x : Pt π k) (F : Type) [Field F] [Algebra k F] : Pt π F :=
  ⟨spMap (algebraMap k F) ≫ x.val, by
    rw [Category.assoc, x.property]
    change _ ≫ Spec.map (𝟙 _) = _
    simp⟩

theorem supp_extend (x : Pt π k) (F : Type) [Field F] [Algebra k F] :
    supp (extend x F).val = supp x.val :=
  congrArg (fun p => x.val.base p) (Subsingleton.elim
    ((spMap (algebraMap k F)).base (IsLocalRing.closedPoint F)) (IsLocalRing.closedPoint k))

structure Descent (x : AlgPt π) where
  F : IntermediateField k (AlgebraicClosure k)
  num : NumberField F
  finite : Module.Finite k F
  desc : Pt π F
  extends_eq : spMap F.val.toRingHom ≫ desc.val = x.val
  minimal (E : IntermediateField k (AlgebraicClosure k)) (y : Pt π E) :
    spMap E.val.toRingHom ≫ y.val = x.val → F ≤ E

attribute [local instance] Descent.num

/-- Minimality fixes the subfield. Separatedness fixes the descent itself. -/
theorem unique_descent [AlgebraicGeometry.IsProper π] (x : AlgPt π) (P Q : Descent x) :
    P = Q := by
  have eq := le_antisymm (P.minimal Q.F Q.desc Q.extends_eq)
    (Q.minimal P.F P.desc P.extends_eq)
  rcases P with ⟨F, _, _, y, hy, _⟩
  rcases Q with ⟨E, _, _, z, hz, _⟩
  change F = E at eq
  subst E
  have e : y = z := by
    let f := spMap F.val.toRingHom
    haveI : IsDominant f :=
      ⟨Function.Surjective.denseRange (fun _ => ⟨IsLocalRing.closedPoint _, Subsingleton.elim _ _⟩)⟩
    exact Subtype.ext (ext_of_isDominant_of_isSeparated π
      (y.property.trans z.property.symm) f (hy.trans hz.symm))
  subst z
  rfl

variable [NumberField k]

def rational (x : Pt π k) : Descent (extend x (AlgebraicClosure k)) where
  F := ⊥
  num := NumberField.of_module_finite k _
  finite := inferInstance
  desc := extend x _
  extends_eq := by
    unfold extend
    dsimp only
    rw [← Category.assoc, spMap, spMap, ← Spec.map_comp]
    rfl
  minimal := fun _ _ _ => bot_le

theorem degree_one (x : Pt π k) : Module.finrank k (rational x).F = 1 :=
  IntermediateField.finrank_bot

def disc (F : Type) [Field F] [NumberField F] : ℝ :=
  Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F

theorem disc_rational (x : Pt π k) :
    (Module.finrank ℚ k : ℝ) * disc (rational x).F = Real.log |(NumberField.discr k : ℝ)| := by
  let e : (rational x).F ≃ₐ[ℚ] k :=
    { (IntermediateField.botEquiv k (AlgebraicClosure k)).toRingEquiv with
      commutes' := fun q => by simp }
  unfold disc
  rw [NumberField.discr_eq_discr_of_algEquiv _ e, e.toLinearEquiv.finrank_eq]
  exact mul_div_cancel₀ _ (by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := k)).ne')

/-! The actual unit ideal and empty product on a regular parameter system. -/
abbrev localRing (x : X) := (X.presheaf.stalk x : Type)

def idealAt (D : X.IdealSheafData) (x : X) : Ideal (localRing x) :=
  ⨆ (U : X.affineOpens) (hx : x ∈ U.1), (D.ideal U).map (X.presheaf.germ U x hx).hom

def Parameters {R : Type} [CommRing R] [IsLocalRing R] {ι : Type} (z : ι → R) : Prop :=
  Function.Injective z ∧ IsLocalRing.maximalIdeal R = Ideal.span (Set.range z) ∧
    ringKrullDim R = (Nat.card ι : WithBot ℕ∞)

def Crossing {R : Type} [CommRing R] [IsLocalRing R] (I : Ideal R) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (z : ι → R), Parameters z ∧
    ∃ (n : ℕ) (i : Fin n → ι), Function.Injective i ∧ I = Ideal.span {∏ j, z (i j)}

/-- The stalk of the extended ideal is expressed by ideal extension on local rings. -/
def NormalCrossings (D : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (Y : Scheme.{0}) (p : Y ⟶ X), IsEtale p ∧ ∃ y : Y, p.base y = x ∧
    Crossing ((idealAt D (p.base y)).map (p.stalkMap y).hom)

def RegularCharts (X : Scheme.{0}) : Prop :=
  ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
    ∃ (ι : Type) (_ : Finite ι) (z : ι → localRing x), Parameters z

theorem unit_crossings (h : RegularCharts X) : NormalCrossings (X := X) ⊤ := by
  intro x
  obtain ⟨U, hx, ι, hι, z, hz⟩ := h x
  have hu : idealAt ⊤ x = ⊤ := by
    apply top_unique
    refine le_iSup_of_le U (le_iSup_of_le hx ?_)
    change ⊤ ≤ Ideal.map _ ⊤
    rw [Ideal.map_top]
  refine ⟨X, 𝟙 X, inferInstance, x, rfl, ?_⟩
  change Crossing ((idealAt ⊤ x).map _)
  rw [hu, Ideal.map_top]
  refine ⟨ι, hι, z, hz, 0, Fin.elim0, Function.injective_of_subsingleton _, ?_⟩
  simp

theorem empty_support : ((⊤ : X.IdealSheafData).support : Set X) = ∅ := rfl

attribute [local instance] Types.instFunLike Types.instConcreteCategory
def IsLine (L : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ s : L.val.obj (.op U),
    ∀ (V : X.Opens) (i : V ⟶ U), Function.Bijective (fun a : Γ(X, V) => a • L.val.map i.op s)

open MonoidalCategory in
def tensor (L M : X.Modules) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).obj (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) L.val M.val)

def power (L : X.Modules) (n : ℕ) : X.Modules :=
  (fun M => tensor M L)^[n] (.unit X.ringCatSheaf)

def sections (π : X ⟶ sp k) (L : X.Modules) :=
  letI : Module k (L.val.obj (.op ⊤)) :=
    Module.compHom _ ((π.appTop).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)
  Module.finrank k (L.val.obj (.op ⊤))

def Big (π : X ⟶ sp k) (L : X.Modules) : Prop :=
  ∃ d : ℕ, topologicalKrullDim X = d ∧
    ∃ C : ℕ, ∃ᶠ n in atTop, n ^ d ≤ C * sections π (power L n)

/-! Truncated counting with the source's arbitrary excluded primes. -/
abbrev Primes (F : Type) [Field F] [NumberField F] :=
  IsDedekindDomain.HeightOneSpectrum (𝓞 F)
abbrev integers (S : Finset (Primes k)) := Set.integer (S : Set (Primes k)) k

structure CountingModel (π : X ⟶ sp k) where
  bad : Finset (Primes k)
  Y : Scheme.{0}
  model : Y ⟶ sp (integers bad)
  proper : AlgebraicGeometry.IsProper model
  j : X ⟶ Y
  fibre : IsPullback j π model (spMap (integers bad).val.toRingHom)

variable {F : Type} [Field F] [NumberField F] [Algebra k F]

abbrev dvr (w : Primes F) := (w.valuation F).valuationSubring
def Hit (M : CountingModel π) (D : Set X) (x : Pt π F) (w : Primes F) : Prop :=
  (∀ v ∈ M.bad, w.asIdeal.comap (algebraMap (𝓞 k) (𝓞 F)) ≠ v.asIdeal) ∧
  ∃ y : sp (dvr w) ⟶ M.Y, spMap (dvr w).subtype ≫ y = x.val ≫ M.j ∧
    supp y ∈ closure (M.j.base '' D)
def logNorm (w : Primes F) := Real.log w.asIdeal.absNorm
def count (M : CountingModel π) (D : Set X) (x : Pt π F) : ℝ :=
  (∑ᶠ w, if Hit M D x w then logNorm w else 0) / Module.finrank ℚ F

theorem count_unit (M : CountingModel π) (x : Pt π F) :
    count M (⊤ : X.IdealSheafData).support x = 0 := by
  have hn (w : Primes F) : ¬Hit M ∅ x w := by
    rintro ⟨_, y, _, hy⟩
    simp at hy
  simp [count, empty_support, hn]

/-! The two models in Weil are independent of the counting model. -/

open TopologicalSpace
variable {Y : Scheme.{0}}

def rings (j : X ⟶ Y) : Y.ringCatSheaf ⟶
    ((Opens.map j.base).sheafPushforwardContinuous RingCat.{0} _ _).obj X.ringCatSheaf :=
  ⟨whiskerRight j.c (forget₂ CommRingCat RingCat)⟩

local instance right (j : X ⟶ Y) : (SheafOfModules.pushforward.{0} (rings j)).IsRightAdjoint :=
  SheafOfModules.instIsRightAdjointPushforward _

structure Model (π : X ⟶ sp k) (L : X.Modules) where
  Y : Scheme.{0}
  base : Y ⟶ sp (𝓞 k)
  proper : AlgebraicGeometry.IsProper base
  j : X ⟶ Y
  fibre : IsPullback j π base (spMap (algebraMap (𝓞 k) k))
  ext : Y.Modules
  line : IsLine ext
  ident : (SheafOfModules.pullback.{0} (rings j)).obj ext ≅ L

abbrev Kv (w : Primes F) := w.adicCompletion F
abbrev valV (w : Primes F) : Valuation (Kv w) (WithZero (Multiplicative ℤ)) := Valued.v
abbrev Ov (w : Primes F) := (valV w).valuationSubring

variable {L : X.Modules}

def Extends (m : Model π L) (x : Pt π F) (w : Primes F) (y : sp (Ov w) ⟶ m.Y) : Prop :=
  spMap (Ov w).subtype ≫ y = spMap (algebraMap F (Kv w)) ≫ x.val ≫ m.j

/-- A frame trivializes on all smaller opens. -/
def Frame (L : X.Modules) (U : X.Opens) (s : L.val.obj (.op U)) : Prop :=
  ∀ (V : X.Opens) (i : V ⟶ U), Function.Bijective (fun a : Γ(X, V) => a • L.val.map i.op s)

/-- Choose an actual representative of a basis at each stalk. -/
structure Bases (L : X.Modules) where
  U : X → X.Opens
  mem : ∀ x, x ∈ U x
  s : ∀ x, L.val.obj (.op (U x))
  frame : ∀ x, Frame L (U x) (s x)

def value {E : Type} [CommRing E] [IsLocalRing E] (b : Bases L)
    {U : X.Opens} (s : L.val.obj (.op U)) (x : sp E ⟶ X) (hx : supp x ∈ U) : E :=
  let W := U ⊓ b.U (supp x)
  let a : Γ(X, W) := Equiv.ofBijective _ (b.frame (supp x) W (homOfLE inf_le_right))
    |>.symm (L.val.map (homOfLE (show W ≤ U from inf_le_left)).op s)
  Scheme.stalkClosedPointTo x (X.presheaf.germ W (supp x) ⟨hx, b.mem _⟩ a)

structure Metric (π : X ⟶ sp k) (b : Bases L) where
  scale : (sp ℂ ⟶ X) → ℝ
  pos : ∀ x, 0 < scale x
  conj : ∀ x, scale (spMap (starRingEnd ℂ) ≫ x) = scale x
  cont (U : X.Opens) (s : L.val.obj (.op U)) (_ : Frame L U s)
      (R : Type) [CommRing R] (i : sp R ⟶ X) [IsOpenImmersion i] (hi : ∀ y, i.base y ∈ U)
      (σ : sp ℂ ⟶ sp k) :
    letI : TopologicalSpace (R →+* ℂ) := .induced (fun p => (p : R → ℂ)) inferInstance
    ContinuousOn (fun p : R →+* ℂ =>
      let x := spMap p ≫ i
      scale x * ‖value b s x (hi _)‖) {p | (spMap p ≫ i) ≫ π = σ}

def restrictSection (m : Model π L) {U : m.Y.Opens} (s : m.ext.val.obj (.op U)) :
    L.val.obj (.op (m.j ⁻¹ᵁ U)) :=
  ((SheafOfModules.pullbackPushforwardAdjunction (rings m.j)).homEquiv _ _
    m.ident.hom).val.app (.op U) s

/-- The source's IsOrder for the vector of coordinate one. -/
def IsOrder (m : Model π L) (b : Bases L) (x : Pt π F) (w : Primes F) (n : ℤ) : Prop :=
  ∀ y, Extends m x w y → ∀ (U : m.Y.Opens) (_ : supp y ∈ U)
    (s : m.ext.val.obj (.op U)) (_ : Frame m.ext U s),
    ∃ hx, valV w (algebraMap F (Kv w) (1 / value b (restrictSection m s) x.val hx)) =
      (↑(Multiplicative.ofAdd (-n)) : WithZero (Multiplicative ℤ))

def ord (m : Model π L) (b : Bases L) (x : Pt π F) (w : Primes F) : ℤ :=
  Classical.epsilon (IsOrder m b x w)

structure Metrization (π : X ⟶ sp k) (L : X.Modules) where
  m : Model π L
  b : Bases L
  H : Metric π b

/-- Relative height on a descended point for the chosen model. The
archimedean scale already measures the vector with coordinate 1. -/
def relative (B : Metrization π L) (x : Pt π F) : ℝ :=
  (∑ᶠ w, logNorm w * ord B.m B.b x w) -
  ∑ w : InfinitePlace F, w.mult * Real.log (B.H.scale (spMap w.embedding ≫ x.val))

def formula (B : Metrization π L) (x : Pt π F) : ℝ :=
  ((∑ᶠ w, logNorm w * ord B.m B.b x w) -
    ∑ w : InfinitePlace F, w.mult *
      Real.log (B.H.scale (spMap w.embedding ≫ x.val) * ‖w.embedding (1 : F)‖)) /
  Module.finrank ℚ F

def Weil (L : X.Modules) (h : AlgPt π → ℝ) : Prop :=
  ∃ (B : Metrization π L) (C : ℝ), ∀ x : AlgPt π, ∀ P : Descent x,
    |h x - formula B P.desc| ≤ C

/-- The unused branch makes this a total function without requiring
a field-existence result. Every descent, including every rational point,
is covered by the first branch. -/
def absolute (B : Metrization π L) (x : AlgPt π) : ℝ :=
  if h : Nonempty (Descent x) then formula B (Classical.choice h).desc else 0

omit [NumberField k] in
theorem absolute_eq [AlgebraicGeometry.IsProper π] (B : Metrization π L)
    (x : AlgPt π) (P : Descent x) : absolute B x = formula B P.desc := by
  unfold absolute
  rw [dif_pos (show Nonempty (Descent x) from ⟨P⟩)]
  exact congrArg (fun Q : Descent x => formula B Q.desc) (unique_descent x _ P)

omit [NumberField k] in
theorem weil_absolute [AlgebraicGeometry.IsProper π] (B : Metrization π L) :
    Weil L (absolute B) :=
  ⟨B, 0, fun x P => by rw [absolute_eq B x P, sub_self, abs_zero]⟩

/-- Use the canonical copy of k inside its algebraic closure. -/
def rationalHeight (B : Metrization π L) (x : Pt π k) : ℝ :=
  relative B (rational x).desc

theorem height_conversion [AlgebraicGeometry.IsProper π] (B : Metrization π L)
    (x : Pt π k) :
    (Module.finrank ℚ k : ℝ) * absolute B (extend x (AlgebraicClosure k)) =
      rationalHeight B x := by
  let e : (rational x).F ≃ₐ[ℚ] k :=
    { (IntermediateField.botEquiv k (AlgebraicClosure k)).toRingEquiv with
      commutes' := fun q => by simp }
  rw [absolute_eq B _ (rational x), formula, e.toLinearEquiv.finrank_eq]
  simp only [map_one, norm_one, mul_one]
  exact mul_div_cancel₀ _ (by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := k)).ne')

/-! The external statement, with the two geometric predicates whose
source implementations are outside this port exposed as parameters. -/

/-- Use the canonical determinant of differentials and line of a divisor
predicates from Statements.lean. No existence or uniqueness is built in. -/
structure Geometry where
  canonical : ∀ {k : Type} [Field k] {X : Scheme.{0}}, (X ⟶ sp k) → X.Modules → Prop
  lineOf : ∀ {X : Scheme.{0}}, X.IdealSheafData → X.Modules → Prop

def logLine (G : Geometry) (π : X ⟶ sp k) (D : X.IdealSheafData) : X.Modules :=
  letI : Nonempty X.Modules := ⟨.unit X.ringCatSheaf⟩
  Classical.epsilon (fun L => ∃ K B, G.canonical π K ∧ G.lineOf D B ∧ Nonempty (L ≅ tensor K B))

/-- External Theorem A, Main.lean 45–55 at d8a83e95. Only intended with
the two source predicates. This is the literature input to the deductions. -/
def TheoremA (G : Geometry) : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ sp K) [IsSmooth π] [AlgebraicGeometry.IsProper π] [IsIntegral X]
    (D : X.IdealSheafData) (_ : NormalCrossings D)
    (A : X.Modules) (_ : IsLine A) (_ : Big π A)
    (M : CountingModel π) (r : ℕ) (_ : 1 ≤ r) (ε : ℝ) (_ : 0 < ε),
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
      ∀ (h₁ h₂ : AlgPt π → ℝ), Weil (logLine G π D) (π := π) h₁ → Weil A (π := π) h₂ →
        ∃ C : ℝ, ∀ x : AlgPt π, ∀ P : Descent x,
          supp x.val ∉ Z → Module.finrank K P.F ≤ r →
          h₁ x ≤ disc P.F + count M D.support P.desc + ε * h₂ x + C

attribute [local instance] MvPolynomial.gradedAlgebra

def Projective (π : X ⟶ sp k) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (g : X ⟶ Proj (MvPolynomial.homogeneousSubmodule ι ℤ)),
    IsClosedImmersion (prod.lift π g)

/-- Geometric data supplied for a specified smooth projective example.
The model for counting stays fixed before the exceptional set is chosen. -/
structure Data (G : Geometry) (π : X ⟶ sp k) (A : X.Modules) where
  smooth : IsSmooth π
  proper : AlgebraicGeometry.IsProper π
  integral : IsIntegral X
  projective : Projective π
  regular : RegularCharts X
  line : IsLine A
  growth : ∃ d : ℕ, topologicalKrullDim X = d ∧
    ∃ C : ℕ, ∀ᶠ n in atTop, n ^ d ≤ C * sections π (power A n)
  model : CountingModel π
  K : X.Modules
  canonical : G.canonical π K
  logIso : logLine G π ⊤ ≅ K

variable {G : Geometry} {A : X.Modules}

/-- The model on the log line measures the canonical line by the
specified isomorphism. The same Z works for every pair of models. -/
theorem specialize (h : TheoremA G) (D : Data G π A) {ε : ℝ} (hε : 0 < ε) :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧
      ∀ (B : Metrization π (logLine G π ⊤)) (L : Metrization π A),
        ∃ C : ℝ, ∀ x : Pt π k, supp x.val ∉ Z →
          rationalHeight B x ≤ ε * rationalHeight L x + Real.log |(NumberField.discr k : ℝ)| + C := by
  letI := D.smooth
  letI := D.proper
  letI := D.integral
  obtain ⟨d, hd, c, hc⟩ := D.growth
  have hb : Big π A := ⟨d, hd, c, hc.frequently⟩
  obtain ⟨Z, hZ, hp, _, hz⟩ := h X π ⊤ (unit_crossings D.regular) A D.line hb D.model 1 le_rfl ε hε
  refine ⟨Z, hZ, hp, fun B L => ?_⟩
  obtain ⟨C, hC⟩ := hz _ _ (weil_absolute B) (weil_absolute L)
  refine ⟨(Module.finrank ℚ k : ℝ) * C, fun x hx => ?_⟩
  have H := hC _ (rational x) (by rwa [supp_extend]) (degree_one x).le
  rw [count_unit, add_zero] at H
  have H' := mul_le_mul_of_nonneg_left H (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k))
  rw [mul_add, mul_add, disc_rational, height_conversion, mul_left_comm _ ε, height_conversion] at H'
  rwa [add_comm (ε * _)]


/-- Give the integral model for the canonical line itself. Take the bases
and metric in the corresponding log-line coordinates. -/
structure CanonicalModel (D : Data G π A) where
  m : Model π D.K
  b : Bases (logLine G π ⊤)
  H : Metric π b

def transport (D : Data G π A) (B : CanonicalModel D) :
    Metrization π (logLine G π ⊤) where
  m := { B.m with ident := B.m.ident ≪≫ D.logIso.symm }
  b := B.b
  H := B.H

/-- The same exceptional locus works under any given uniform changes
of the two rational logarithmic heights. -/
theorem compare (h : TheoremA G) (D : Data G π A) {ε : ℝ} (hε : 0 < ε) :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧
      ∀ (B : CanonicalModel D) (L : Metrization π A) (f g : Pt π k → ℝ) (b c : ℝ),
      (∀ x, |f x - rationalHeight (transport D B) x| ≤ b) →
      (∀ x, |g x - rationalHeight L x| ≤ c) →
      ∃ C : ℝ, ∀ x : Pt π k, supp x.val ∉ Z →
        f x ≤ ε * g x + Real.log |(NumberField.discr k : ℝ)| + C := by
  obtain ⟨Z, hz, hp, he⟩ := specialize h D hε
  refine ⟨Z, hz, hp, fun B L f g b c hf hg => ?_⟩
  obtain ⟨C, hC⟩ := he (transport D B) L
  refine ⟨C + b + ε * c, fun x hx => ?_⟩
  linarith only [hC x hx, (abs_le.mp (hf x)).2,
    mul_le_mul_of_nonneg_left (abs_le.mp (hg x)).1 hε.le]

end
end Manin.V0
