import Manin.EntropyActualAveragedGain
import Manin.EntropyActualReplayApplication

namespace Manin.Replay

/-- Expose the first direct block and integer. Position zero keeps the direct
continuation and the remaining positions hold the tagged copies. -/
noncomputable def splitStage (E : Type) (W : ℕ → Type) (T i n : ℕ) :
    (E × EntropyNested W T i (n+1) × (Fin (n+1) → Fin T)) ≃
      EntropyLawSpace (E × W (i+1)) (EntropyNested W T (i+1) n) T n where
  toFun
    | (a, .step v c r, u) => ((a, v), Fin.cons r c, u 0, Fin.tail u)
  invFun y := (y.1.1, .step y.1.2 (Fin.tail y.2.1) (y.2.1 0), Fin.cons y.2.2.1 y.2.2.2)
  left_inv := by
    rintro ⟨a, x, u⟩
    cases x
    simp
  right_inv := by
    rintro ⟨⟨a, v⟩, f, j, g⟩
    simp

theorem splitStage_mass {E : Type} {W : ℕ → Type} {T i n : ℕ} (e : E → ℝ)
    (w : ∀ d, W d → ℝ) (x : E × EntropyNested W T i (n+1) × (Fin (n+1) → Fin T)) :
    e x.1 * entropyTreeMass w x.2.1 * (1 / T : ℝ) ^ (n+1) =
      entropyLawMass (fun y => e y.1 * w (i+1) y.2) (entropyTreeMass w)
        (1/T : ℝ) (splitStage E W T i n x) := by
  rcases x with ⟨a, x, u⟩
  cases x with
  | step v c r =>
    have hp (l : List (Fin T)) :
        (l.flatMap fun j => entropyNestedFactors w (c j)).prod =
        (l.map fun j => entropyTreeMass w (c j)).prod := by
      induction l with
      | nil => rfl
      | cons j l ih =>
        rw [List.flatMap_cons, List.prod_append, ih, List.map_cons, List.prod_cons]
        rfl
    have ht : entropyTreeMass w (.step v c r) =
        w (i+1) v * ((∏ j, entropyTreeMass w (c j)) * entropyTreeMass w r) := by
      change (entropyNestedFactors w (.step v c r)).prod = _
      rw [entropyNestedFactors, List.prod_cons, List.prod_append, hp, Fin.prod_univ_def]
      rfl
    simp only [entropyLawMass, splitStage, Equiv.coe_fn_mk, ht, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ]
    ring

noncomputable section
open scoped Classical
variable {W : ℕ → Type} {T i n : ℕ} {E Ω : Type}

abbrev Pool (E : Type) (W : ℕ → Type) (T i n : ℕ) :=
  EntropyLawSpace E (EntropyNested W T i n) T n

abbrev Past (E : Type) (W : ℕ → Type) (T i n : ℕ) :=
  E × (Fin T → EntropyNested W T i (n+1)) × Fin T

def archive : Pool E W T i (n+1) ≃
    Past E W T i n × EntropyNested W T i (n+1) × (Fin (n+1) → Fin T) where
  toFun z := ((z.1, fun j => z.2.1 j.succ, z.2.2.1), z.2.1 0, z.2.2.2)
  invFun y := (y.1.1, Fin.cons y.2.1 y.1.2.1, y.1.2.2, y.2.2)
  left_inv z := by
    have h : Fin.cons (α := fun _ => EntropyNested W T i (n+1)) (z.2.1 0)
        (fun j : Fin T => z.2.1 j.succ) = z.2.1 := by
      funext j
      cases j using Fin.cases <;> simp
    simp only [h]
  right_inv y := by simp

def moveStage : Pool E W T i (n+1) ≃ Pool (Past E W T i n × W (i+1)) W T (i+1) n :=
  archive.trans (splitStage _ W T i n)

def archived (w : ∀ d, W d → ℝ) (e : E → ℝ) (y : Past E W T i n) :=
  e y.1 * (∏ j, entropyTreeMass w (y.2.1 j)) * (1 / T : ℝ)

def nextWeight (w : ∀ d, W d → ℝ) (e : E → ℝ) (y : Past E W T i n × W (i+1)) :=
  archived w e y.1 * w (i+1) y.2

def poolMass (w : ∀ d, W d → ℝ) (e : E → ℝ) (x : Pool E W T i n) :=
  entropyLawMass e (entropyTreeMass w) (1 / T : ℝ) x

theorem move_mass (w : ∀ d, W d → ℝ) (e : E → ℝ) (x : Pool E W T i (n+1)) :
    poolMass w e x = poolMass w (nextWeight w e) (moveStage x) := by
  refine Eq.trans ?_ (splitStage_mass (archived w e) w (archive x))
  simp only [poolMass, entropyLawMass, Fin.prod_univ_succ, archived, archive,
    Equiv.coe_fn_mk, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ]
  ring

/-- Only the identity and successive direct-tail splits generate a view. -/
inductive Cut (w : ∀ d, W d → ℝ) (T : ℕ) :
    {Ω E : Type} → {i n : ℕ} → (Ω → ℝ) → (E → ℝ) → (Ω ≃ Pool E W T i n) → Prop
  | start {E : Type} {i n : ℕ} (e : E → ℝ) :
      Cut w T (poolMass w e) e (Equiv.refl (Pool E W T i n))
  | next {Ω E : Type} {i n : ℕ} {μ : Ω → ℝ} {e : E → ℝ} {f : Ω ≃ Pool E W T i (n+1)} :
      Cut w T μ e f → Cut w T μ (nextWeight w e) (f.trans moveStage)

variable {w : ∀ d, W d → ℝ} {μ : Ω → ℝ} {e : E → ℝ} {f : Ω ≃ Pool E W T i n}

theorem Cut.mass (c : Cut w T μ e f) (x : Ω) : μ x = poolMass w e (f x) := by
  induction c with
  | start => rfl
  | next _ ih => exact (ih x).trans (move_mass _ _ _)

def named (f : Ω ≃ Pool E W T i n) :=
  (f.trans (entropyLawEquiv E W T i n)).trans (entropySampleBridge E W T i n)

theorem Cut.weight (c : Cut w T μ e f) (x : Ω) :
    μ x = gainSampleMass e (entropySlotMass T i n w) (named f x) :=
  (c.mass x).trans ((entropy_law_product e w _ (f x)).trans (entropy_sample_mass e w _))

variable [Fintype Ω] [Fintype E] [∀ d, Fintype (W d)]

theorem Cut.push (c : Cut w T μ e f)
    (g : GainSample E (EntropySlot W T i n) T n → ℝ) :
    (∑ x, μ x * g (named f x)) = ∑ s, gainSampleMass e (entropySlotMass T i n w) s * g s :=
  Fintype.sum_equiv (named f) _ _ (fun x => congrArg (· * g (named f x)) (c.weight x))

variable {H S M C A : Type} [Group H] [Fintype A] [DecidableEq A]

structure View (w : ∀ d, W d → ℝ) (T : ℕ) (μ : Ω → ℝ) (A H S M : Type) where
  i : ℕ
  n : ℕ
  E : Type
  C : Type
  [fe : Fintype E]
  early : E → ℝ
  pos : ∀ x, 0 ≤ early x
  norm : ∑ x, early x = 1
  coords : Ω ≃ Pool E W T i n
  cut : Cut w T μ early coords
  prev : E → C × S
  base : E → H
  obs : E → A

attribute [local instance] View.fe

variable (r : Rule W H S M) (v : View w T μ A H S M)
    (hw : ∀ d x, 0 ≤ w d x) (hw1 : ∀ d, ∑ x, w d x = 1)

def stage (r : Rule W H S M) (v : View w T μ A H S M) (hw : ∀ d x, 0 ≤ w d x) (hw1 : ∀ d, ∑ x, w d x = 1) :
    GainStage Ω A T := by
  have h := finite_images (T := T) (i := v.i) (n := v.n) r v.prev v.base
  exact {
    d := (entropyLeaves T v.n).length
    n := v.n
    E := v.E
    B := EntropySlot W T v.i v.n
    I := PrefixImage r v.prev v.base T v.i v.n
    J := LaterImage r v.prev v.base T v.i v.n
    fi := @Fintype.ofFinite _ h.1
    fj := @Fintype.ofFinite _ h.2
    early := v.early
    block := entropySlotMass T v.i v.n w
    prefixMap := P r v.prev v.base
    extra := D r v.prev v.base
    observe := v.obs
    read := named v.coords
    early_nonneg := v.pos
    early_one := v.norm
    block_nonneg := fun _ _ => hw _ _
    block_one := fun _ => hw1 _ }

include hw hw1 in
omit [Fintype A] [DecidableEq A] in
theorem stage_law : (stage r v hw hw1).law μ := v.cut.push

include hw hw1 in
omit [Fintype Ω] [Fintype A] [DecidableEq A] in
theorem stage_replay :
    GainReplay (stage r v hw hw1).early (stage r v hw hw1).block
      (stage r v hw hw1).prefixMap (stage r v hw hw1).extra :=
  fun a s t _ _ h => finite_replay r v.prev v.base a s t h

variable {K : Type} [Fintype K]

include hw hw1 in
theorem replay_union (hT : 0 < T) (hμ : ∀ x, 0 ≤ μ x)
    (views : K → View w T μ A H S M)
    {L Q : ℝ} (hcard : Real.log (2 * (Fintype.card A : ℝ)) ≤ L * Real.log (2 * Q))
    {t : ℝ} (ht : 0 < t) :
    (∑ x, if ∃ k, (stage r (views k) hw hw1).bad t x then μ x else 0) ≤
      (Fintype.card K : ℝ) * 192 * L * Real.log (2 * Q) / (T * t * min t 1) :=
  entropy_gain_union hT μ hμ (fun k => stage r (views k) hw hw1)
    (fun k => stage_law r (views k) hw hw1)
    (fun k => stage_replay r (views k) hw hw1) hcard ht


theorem next_probability (hT : 0 < T) (he : ∑ x, e x = 1)
    (hw1 : ∀ d, ∑ x, w d x = 1) :
    (∑ y : Past E W T i n × W (i+1), nextWeight w e y) = 1 := by
  have ht : (∑ z : EntropyNested W T i (n+1), entropyTreeMass w z) = 1 := by
    have h := entropy_tail_sum (T := T) (i := i) (n := n+1) w (fun _ => 1)
    simp only [mul_one] at h
    rw [h, ← Fintype.prod_sum]
    exact Finset.prod_eq_one fun _ _ => hw1 _
  have hc : (∑ z : Fin T → EntropyNested W T i (n+1),
      ∏ j, entropyTreeMass w (z j)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin T) (z : EntropyNested W T i (n+1)) => entropyTreeMass w z)]
    simp [ht]
  simp only [nextWeight, Fintype.sum_prod_type, ← Finset.mul_sum, hw1, mul_one]
  have hu : (∑ _ : Fin T, (1 / T : ℝ)) = 1 := by simp [hT.ne']
  simp only [archived, ← Finset.mul_sum, hu, mul_one, hc, he]

omit [Fintype E] [∀ d, Fintype (W d)] in
theorem next_nonneg (he : ∀ x, 0 ≤ e x) (hw : ∀ d x, 0 ≤ w d x)
    (y : Past E W T i n × W (i+1)) : 0 ≤ nextWeight w e y := by
  have ht (z : EntropyNested W T i (n+1)) : 0 ≤ entropyTreeMass w z := by
    rw [entropy_tail_product]
    exact Finset.prod_nonneg fun _ _ => hw _ _
  exact mul_nonneg (mul_nonneg (mul_nonneg (he _) (Finset.prod_nonneg fun _ _ => ht _))
    (by positivity)) (hw _ _)

#print axioms splitStage_mass
#print axioms move_mass
#print axioms Cut.push
#print axioms stage_law
#print axioms stage_replay
#print axioms replay_union
#print axioms next_probability
#print axioms next_nonneg
end
end Manin.Replay
