import Manin.EntropyArithmeticReplayRule

namespace Manin.Replay.Canonical
noncomputable section
open scoped Classical
variable {Ω E S H C A M : Type} {W : ℕ → Type} {T i n B : ℕ}
    {w : ∀ d, W d → ℝ} {μ : Ω → ℝ}

structure Laws (w : ∀ d, W d → ℝ) (T : ℕ) [∀ d, Fintype (W d)] : Prop where
  positive : 0 < T
  nn : ∀ d x, 0 ≤ w d x
  one : ∀ d, ∑ x, w d x = 1

/-- The live transition cannot inspect the archive. The record builder
may read the lists and integer only after the current insertion. -/
structure Reader (W : ℕ → Type) (T : ℕ) (C S H A : Type) where
  act : S → H → Sigma W → S × H × A
  mark : C → S → H → Sigma W → C
  save : ∀ i n, C → S → H → (Fin T → EntropyNested W T i n) → Fin T → C

structure Node (w : ∀ d, W d → ℝ) (T : ℕ) (μ : Ω → ℝ) (C S H A : Type) where
  i : ℕ
  n : ℕ
  E : Type
  [fe : Fintype E]
  mass : E → ℝ
  pos : ∀ x, 0 ≤ mass x
  norm : ∑ x, mass x = 1
  coords : Ω ≃ Pool E W T i n
  cut : Cut w T μ mass coords
  data : E → (C × S) × H × A

attribute [local instance] Node.fe
variable [∀ d, Fintype (W d)] (l : Laws w T) (r : Reader W T C S H A)

def view (M : Type) (p : Node w T μ C S H A) : View w T μ A H S M where
  i := p.i
  n := p.n
  E := p.E
  C := C
  early := p.mass
  pos := p.pos
  norm := p.norm
  coords := p.coords
  cut := p.cut
  prev x := (p.data x).1
  base x := (p.data x).2.1
  obs x := (p.data x).2.2

structure Cursor (w : ∀ d, W d → ℝ) (T : ℕ) (μ : Ω → ℝ)
    (C S H : Type) (i n : ℕ) where
  E : Type
  [fe : Fintype E]
  mass : E → ℝ
  pos : ∀ x, 0 ≤ mass x
  norm : ∑ x, mass x = 1
  coords : Ω ≃ Pool E W T i n
  cut : Cut w T μ mass coords
  before : E → C × S × H

attribute [local instance] Cursor.fe

def visit (c : Cursor w T μ C S H i (n+1)) (l : Laws w T) (r : Reader W T C S H A) :
    Node w T μ C S H A where
  i := i+1
  n := n
  E := Past c.E W T i n × W (i+1)
  mass := nextWeight w c.mass
  pos := next_nonneg c.pos l.nn
  norm := next_probability l.positive c.norm l.one
  coords := c.coords.trans moveStage
  cut := c.cut.next
  data y :=
    let u := c.before y.1.1
    let old := if i = 0 then u.1 else r.save i (n+1) u.1 u.2.1 u.2.2 y.1.2.1 y.1.2.2
    let b : Sigma W := ⟨i+1,y.2⟩
    let z := r.act u.2.1 u.2.2 b
    ((r.mark old u.2.1 u.2.2 b,z.1),z.2)

def advance (c : Cursor w T μ C S H i (n+1)) (l : Laws w T) (r : Reader W T C S H A) :
    Cursor w T μ C S H (i+1) n where
  E := Past c.E W T i n × W (i+1)
  mass := nextWeight w c.mass
  pos := next_nonneg c.pos l.nn
  norm := next_probability l.positive c.norm l.one
  coords := c.coords.trans moveStage
  cut := c.cut.next
  before y :=
    let u := c.before y.1.1
    let old := if i = 0 then u.1 else r.save i (n+1) u.1 u.2.1 u.2.2 y.1.2.1 y.1.2.2
    let b : Sigma W := ⟨i+1,y.2⟩
    let z := r.act u.2.1 u.2.2 b
    (r.mark old u.2.1 u.2.2 b,z.1,z.2.1)


def seek (l : Laws w T) (r : Reader W T C S H A) :
    {i n : ℕ} → Cursor w T μ C S H i n → Fin n → Node w T μ C S H A
  | _, 0, _, b => Fin.elim0 b
  | _, _+1, c, b => Fin.cases (visit c l r) (fun j => seek l r (advance c l r) j) b

theorem indices (c : Cursor w T μ C S H i n) (b : Fin n) :
    (seek l r c b).i = i + b.val + 1 ∧ (seek l r c b).n = n - b.val - 1 := by
  induction n generalizing i with
  | zero => exact Fin.elim0 b
  | succ n ih =>
    cases b using Fin.cases with
    | zero => simp [seek, visit]
    | succ j =>
      simpa only [seek, Fin.cases_succ, Fin.val_succ, Nat.add_succ, Nat.succ_add,
        Nat.succ_sub_succ_eq_sub] using ih (advance c l r) j

def direct (r : Reader W T C S H A) :
    {i n : ℕ} → S → H → EntropyNested W T i n → Fin n → A
  | _, _, _, _, .done, b => Fin.elim0 b
  | i, _, s, h, .step v _ rest, b =>
    let z := r.act s h ⟨i+1,v⟩
    Fin.cases z.2.2 (fun j => direct r z.1 z.2.1 rest j) b

def observe (p : Node w T μ C S H A) (x : Ω) := (p.data (p.coords x).1).2.2

theorem observed (c : Cursor w T μ C S H i n) (b : Fin n) (x : Ω) :
    observe (seek l r c b) x =
      direct r (c.before (c.coords x).1).2.1 (c.before (c.coords x).1).2.2
        ((c.coords x).2.1 0) b := by
  induction n generalizing i with
  | zero => exact Fin.elim0 b
  | succ n ih =>
    cases b using Fin.cases with
    | zero =>
      rw [seek, Fin.cases_zero]
      generalize hz : (c.coords x).2.1 0 = z
      cases z
      simp [observe, visit, moveStage, splitStage, archive, hz, direct]
    | succ j =>
      rw [seek, Fin.cases_succ, ih]
      generalize hz : (c.coords x).2.1 0 = z
      cases z
      simp [advance, moveStage, splitStage, archive, hz, direct]

variable [Fintype E]
structure Seed (E : Type) [Fintype E] (C S H : Type) where
  e : E → ℝ
  pos : ∀ x, 0 ≤ e x
  norm : ∑ x, e x = 1
  init : E → C × S × H

variable (a : Seed E C S H)

def start (a : Seed E C S H) :
    Cursor w T (poolMass (i := 0) (n := B) (T := T) w a.e) C S H 0 B where
  E := E
  mass := a.e
  pos := a.pos
  norm := a.norm
  coords := Equiv.refl _
  cut := Cut.start _
  before := a.init

def family (M : Type) (l : Laws w T) (r : Reader W T C S H A) (a : Seed E C S H)
    (b : Fin B) : View w T (poolMass (i := 0) (n := B) (T := T) w a.e) A H S M :=
  view M (seek l r (start a) b)

theorem family_indices (b : Fin B) :
    (family M l r a b).i = b.val + 1 ∧ (family M l r a b).n = B - b.val - 1 := by
  simpa only [Nat.zero_add] using indices l r (start a) b

theorem family_obs (b : Fin B) (x : Pool E W T 0 B) :
    (family M l r a b).obs ((family M l r a b).coords x).1 =
      direct r (a.init x.1).2.1 (a.init x.1).2.2 (x.2.1 0) b :=
  observed l r (start a) b x


theorem ordinal (b : Fin B) :
    (family M l r a b).i - 1 = b.val ∧
    (family M l r a b).i + (family M l r a b).n = B := by
  obtain ⟨h,k⟩ := family_indices (M := M) l r a b
  omega

theorem obstruction (b : Fin B) (h : i + n = B) :
    ¬ (i = b.val ∧ n = B - b.val - 1) := by omega

theorem family_weight (b : Fin B) (x : Pool E W T 0 B) :
    let v := family M l r a b
    poolMass w a.e x = gainSampleMass v.early (entropySlotMass T v.i v.n w)
      (named v.coords x) :=
  (family M l r a b).cut.weight x

theorem family_law [Group H] (g : Rule W H S M) (b : Fin B) :
    (stage g (family M l r a b) l.nn l.one).law (poolMass w a.e) :=
  stage_law g _ _ _

include l in
theorem pool_nn (x : Pool E W T 0 B) : 0 ≤ poolMass w a.e x := by
  rw [show poolMass w a.e x = _ from entropy_law_product a.e w (1/T : ℝ) x]
  exact entropy_sample_nonneg a.e w a.pos l.nn _

include l in
theorem pool_one :
    (∑ x : Pool E W T 0 B, poolMass w a.e x) = 1 := by
  refine Eq.trans (Fintype.sum_equiv (entropyLawEquiv E W T 0 B) _ _
    (fun x => entropy_law_product a.e w (1/T : ℝ) x)) ?_
  exact entropy_sample_normalized a.e w l.positive a.norm (fun _ => l.one _)

#print axioms indices
#print axioms observed
#print axioms family_indices
#print axioms family_obs
#print axioms ordinal
#print axioms obstruction
#print axioms family_weight
#print axioms family_law
#print axioms pool_nn
#print axioms pool_one
end
end Manin.Replay.Canonical
