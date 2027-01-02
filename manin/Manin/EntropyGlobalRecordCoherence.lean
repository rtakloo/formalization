import Manin.EntropyActualRecordComparison

namespace Manin.Replay.Canonical
noncomputable section
open Finset
variable {W : ℕ → Type} {T B : ℕ} {w : ∀ d, W d → ℝ}

/-- One direct tree and its chronological integers. Copied trees inside the
direct tree are retained with all their original tags. -/
abbrev Raw58 (W : ℕ → Type) (T B : ℕ) := EntropyNested W T 0 B × (Fin B → Fin T)

def project58 (x : Pool Unit W T 0 B) : Raw58 W T B := (x.2.1 0,x.2.2.2)

def rawMass58 (w : ∀ d, W d → ℝ) (x : Raw58 W T B) :=
  entropyTreeMass w x.1 * (1 / T : ℝ)^B

def split58 : Pool Unit W T 0 B ≃ Raw58 W T B × (Fin T → EntropyNested W T 0 B) × Fin T where
  toFun x := (project58 x, fun j => x.2.1 j.succ, x.2.2.1)
  invFun y := ((), Fin.cons y.1.1 y.2.1, y.2.2, y.1.2)
  left_inv x := by
    have h : Fin.cons (α := fun _ => EntropyNested W T 0 B) (x.2.1 0)
        (fun j : Fin T => x.2.1 j.succ) = x.2.1 := by
      funext j
      cases j using Fin.cases <;> simp
    simp only [project58, h]
  right_inv y := by simp [project58]

variable [∀ d, Fintype (W d)] (l : Laws w T)

include l in
/-- Sum out exactly the dummy stage-zero integer and its T copied trees. -/
theorem marginal58 (g : Raw58 W T B → ℝ) :
    (∑ x : Pool Unit W T 0 B, poolMass w (fun _ : Unit => (1:ℝ)) x * g (project58 x)) =
    ∑ y, rawMass58 w y * g y := by
  have ht : (∑ z : EntropyNested W T 0 B, entropyTreeMass w z) = 1 := by
    have h := entropy_tail_sum (T := T) (i := 0) (n := B) w (fun _ => 1)
    simp only [mul_one] at h
    rw [h, ← Fintype.prod_sum]
    exact Finset.prod_eq_one fun _ _ => l.one _
  have hc : (∑ z : Fin T → EntropyNested W T 0 B,
      ∏ j, entropyTreeMass w (z j)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin T) (z : EntropyNested W T 0 B) => entropyTreeMass w z)]
    simp [ht]
  have hu : (∑ _ : Fin T, (1 / T : ℝ)) = 1 := by simp [l.positive.ne']
  trans ∑ y : Raw58 W T B × (Fin T → EntropyNested W T 0 B) × Fin T,
    rawMass58 w y.1 * g y.1 * ((∏ j, entropyTreeMass w (y.2.1 j)) * (1 / T : ℝ))
  · apply Fintype.sum_equiv split58
    intro x
    simp only [split58, Equiv.coe_fn_mk, rawMass58, project58, poolMass,
      entropyLawMass, Fin.prod_univ_succ, prod_const, card_univ, Fintype.card_fin]
    ring
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, hu, mul_one, hc]

variable {I J A : Type} [DecidableEq I] [DecidableEq J] [DecidableEq A]
    (F : Pool Unit W T 0 B → I) (G : Raw58 W T B → J)
    (X : Pool Unit W T 0 B → A) (Y : Raw58 W T B → A)
    (hf : ∀ x y, F x = F y ↔ G (project58 x) = G (project58 y))
    (hx : ∀ x, X x = Y (project58 x))

include l hf hx in
theorem sums58 (x : Pool Unit W T 0 B) :
    (∑ z ∈ univ.filter (fun z => F z = F x),
      if X z = X x then poolMass w (fun _ : Unit => (1:ℝ)) z else 0) =
      (∑ y ∈ univ.filter (fun y => G y = G (project58 x)),
        if Y y = Y (project58 x) then rawMass58 w y else 0) ∧
    (∑ z ∈ univ.filter (fun z => F z = F x), poolMass w (fun _ : Unit => (1:ℝ)) z) =
      ∑ y ∈ univ.filter (fun y => G y = G (project58 x)), rawMass58 w y := by
  constructor
  · simpa only [sum_filter, hf, hx, mul_ite, mul_one, mul_zero] using
      marginal58 l (fun y => if G y = G (project58 x) then
        (if Y y = Y (project58 x) then 1 else 0) else 0)
  · simpa only [sum_filter, hf, mul_ite, mul_one, mul_zero] using
      marginal58 l (fun y => if G y = G (project58 x) then 1 else 0)

include l hf hx in
theorem relative58 (x : Pool Unit W T 0 B) :
    entropyRelative (poolMass w (fun _ : Unit => (1:ℝ))) F X (F x) (X x) =
    entropyRelative (rawMass58 w) G Y (G (project58 x)) (Y (project58 x)) := by
  obtain ⟨hn, hd⟩ := sums58 l F G X Y hf hx x
  exact congrArg₂ (· / ·) hn hd

end
end Manin.Replay.Canonical
namespace Manin.Replay.Canonical
noncomputable section
open scoped Classical
variable {W : ℕ → Type} {H S C A Ω : Type} [Group H] {T i n B : ℕ}
  {w : ∀ d, W d → ℝ} {μ : Ω → ℝ} (g : Rule W H S (C × A))
  (ins : Step W S H C A)

def pages : {i n : ℕ} → Suffix g T i n → List (Page g T)
  | _, 0, _ => []
  | i, n+1, z => ⟨i+1,n,z.1⟩ :: pages z.2

theorem pages_length (z : Suffix g T i n) : (pages g z).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [pages, ih]

theorem pages_inj {z z' : Suffix g T i n} : pages g z = pages g z' ↔ z = z' := by
  induction n generalizing i with
  | zero => cases z; cases z'; simp
  | succ n ih =>
    rw [pages, pages, List.cons.injEq, ih]
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
    exact Prod.ext_iff.symm

def chron (z : EntropyNested W T i n) (s : S) (h : H) (u : Fin n → Fin T) :=
  let a := closeRecord g ins z s h u
  (pages g a.1, a.2)

def pending (c : Cursor w T μ (Log g T) S H i n) (x : Ω) :=
  let z := c.coords x
  let y := c.before z.1
  if i = 0 then y.1.1 else
    (⟨i,n,y.2.1,y.1.2,z.2.2.1,selected g y.2.2 (fun j => z.2.1 j.succ) z.2.2.1⟩ :
      Page g T) :: y.1.1

def remaining (c : Cursor w T μ (Log g T) S H i n) (x : Ω) :=
  let z := c.coords x
  let y := c.before z.1
  chron g ins (z.2.1 0) y.2.1 y.2.2 z.2.2.2

def front (p : Node w T μ (Log g T) S H A) (x : Ω) :=
  let z := p.coords x
  let y := p.data z.1
  (⟨p.i,p.n,y.1.2,y.1.1.2,z.2.2.1,selected g y.2.1 (fun j => z.2.1 j.succ) z.2.2.1⟩ :
    Page g T) :: y.1.1.1

def back (p : Node w T μ (Log g T) S H A) (x : Ω) :=
  let z := p.coords x
  let y := p.data z.1
  closeRecord g ins (z.2.1 0) y.1.2 y.2.1 z.2.2.2

theorem front_eq (p : Node w T μ (Log g T) S H A) (x y : Ω) :
    record g (view (C × A) p) x = record g (view (C × A) p) y ↔
      front g p x = front g p y := by
  simp only [record, view, front, List.cons.injEq, Sigma.mk.injEq, heq_eq_eq, true_and,
    Prod.mk.injEq, Prod.ext_iff]
  tauto

variable [∀ d, Fintype (W d)] (l : Laws w T)

theorem advance_eq (c : Cursor w T μ (Log g T) S H i (n+1)) (x : Ω) :
    let a := advance c l (reader g T ins)
    (pending g a x).reverse ++ (remaining g ins a x).1 =
      (pending g c x).reverse ++ (remaining g ins c x).1 ∧
    (remaining g ins a x).2 = (remaining g ins c x).2.drop 1 := by
  generalize hz : (c.coords x).2.1 0 = z
  cases z
  simp [pending, remaining, advance, reader, moveStage, archive, splitStage, hz, chron,
    closeRecord, pages, apply_ite Prod.fst]

theorem balance (c : Cursor w T μ (Log g T) S H i n) (x : Ω) (b : Fin n) :
    let p := seek l (reader g T ins) c b
    (front g p x).reverse ++ pages g (back g ins p x).1 =
      (pending g c x).reverse ++ (remaining g ins c x).1 ∧
    (back g ins p x).2 = (remaining g ins c x).2.drop (b.val+1) := by
  induction n generalizing i with
  | zero => exact Fin.elim0 b
  | succ n ih =>
    have h := advance_eq g ins l c x
    cases b using Fin.cases with
    | zero =>
      rw [seek, Fin.cases_zero]
      exact h
    | succ j =>
      rw [seek, Fin.cases_succ]
      obtain ⟨hp,ht⟩ := ih (advance c l (reader g T ins)) j
      refine ⟨hp.trans h.1, ?_⟩
      rw [ht, h.2, List.drop_drop, Fin.val_succ, Nat.add_comm 1]

variable (s : S)

def terminal (z : Raw58 W T B) := chron g ins z.1 s 1 z.2

def firstPages (b : Fin B) (z : Raw58 W T B) :=
  (terminal g ins s z).1.take (b.val+1)

def refined (b : Fin B) (z : Raw58 W T B) :=
  ((terminal g ins s z).1, (terminal g ins s z).2.drop (b.val+1))

def testAt (b : Fin B) (z : Raw58 W T B) :=
  direct (reader g T ins) s 1 z.1 b

omit [∀ d, Fintype (W d)] in
theorem chronological (z : EntropyNested W T i n) (s : S) (h : H)
    (u : Fin n → Fin T) (b : Fin n) :
    (chron g ins z s h u).2[b.val]? = some (direct (reader g T ins) s h z b) := by
  induction z generalizing s h with
  | done => exact Fin.elim0 b
  | step v c tail _ ih =>
    cases b using Fin.cases with
    | zero => simp [chron, closeRecord, direct, reader]
    | succ j =>
      simp only [chron, closeRecord, Fin.val_succ, List.getElem?_cons_succ,
        direct, Fin.cases_succ, reader]
      exact ih _ _ (Fin.tail u) j

def atCut (l : Laws w T) (b : Fin B) :=
  seek l (reader g T ins) (start (initial g T s)) b

theorem decompose (b : Fin B) (x : Pool Unit W T 0 B) :
    let p := atCut g ins s l b
    let z := terminal g ins s (project58 x)
    (front g p x).reverse ++ pages g (back g ins p x).1 = z.1 ∧
      (back g ins p x).2 = z.2.drop (b.val+1) := by
  exact balance g ins l (start (initial g T s)) x b

theorem split_at (b : Fin B) (x : Pool Unit W T 0 B) :
    let p := atCut g ins s l b
    (front g p x).reverse = firstPages g ins s b (project58 x) ∧
      pages g (back g ins p x).1 = (terminal g ins s (project58 x)).1.drop (b.val+1) := by
  let p := atCut g ins s l b
  have h := (decompose g ins l s b x).1
  have hn : p.n = B - b.val - 1 :=
    (family_indices (M := C × A) l (reader g T ins) (initial g T s) b).2
  have ht : (terminal g ins s (project58 x)).1.length = B := pages_length g _
  have hl : (front g p x).reverse.length = b.val+1 := by
    rw [← h, List.length_append, pages_length] at ht
    change (front g p x).reverse.length + p.n = B at ht
    omega
  dsimp only [firstPages]
  rw [← h, ← hl, List.take_left, List.drop_left]
  exact ⟨rfl,rfl⟩

theorem coarse_global (b : Fin B) (x y : Pool Unit W T 0 B) :
    record g (actual g l ins s b) x = record g (actual g l ins s b) y ↔
      firstPages g ins s b (project58 x) = firstPages g ins s b (project58 y) := by
  rw [← (split_at g ins l s b x).1, ← (split_at g ins l s b y).1, List.reverse_inj]
  exact front_eq g (atCut g ins s l b) x y

theorem fine_global (b : Fin B) (x y : Pool Unit W T 0 B) :
    plus g (actual g l ins s b) ins x = plus g (actual g l ins s b) ins y ↔
      refined g ins s b (project58 x) = refined g ins s b (project58 y) := by
  let p := atCut g ins s l b
  change ((record g (actual g l ins s b) x, (back g ins p x).1), (back g ins p x).2) =
      ((record g (actual g l ins s b) y, (back g ins p y).1), (back g ins p y).2) ↔ _
  simp only [refined, Prod.mk.injEq, coarse_global, ← pages_inj g, (split_at g ins l s b x).2,
    (split_at g ins l s b y).2, (decompose g ins l s b x).2, (decompose g ins l s b y).2, p]
  exact and_congr (by
    unfold firstPages
    constructor
    · rintro ⟨h,k⟩
      exact (List.take_append_drop (b.val+1) _).symm.trans
        ((congrArg₂ List.append h k).trans (List.take_append_drop _ _))
    · intro h
      rw [h]
      exact ⟨rfl,rfl⟩) Iff.rfl

omit [∀ d, Fintype (W d)] in
theorem test_count (x : EntropyNested W T i n) (s : S) (h : H) (u : Fin n → Fin T) :
    (chron g ins x s h u).2.length = n := by
  induction x generalizing s h with
  | done => rfl
  | step v c tail _ ih =>
    simp only [chron, closeRecord, List.length_cons]
    exact congrArg Nat.succ (ih _ _ _)

variable [DecidableEq A]

def parts {Z I : Type} [DecidableEq I] [Fintype Z] (m : Z → ℝ) (f : Z → I) (X : Z → A) (x : Z) :=
  ((∑ z ∈ Finset.univ.filter (fun z => f z = f x), if X z = X x then m z else 0),
   (∑ z ∈ Finset.univ.filter (fun z => f z = f x), m z))

theorem both_sums (b : Fin B) (x : Pool Unit W T 0 B) :
    let X := residue g ins s b
    let Y := testAt g ins s b
    let v := actual g l ins s b
    let m := poolMass (i := 0) (T := T) (n := B) w (initial g T s).e
    parts m (record g v) X x = parts (rawMass58 w) (firstPages g ins s b) Y (project58 x) ∧
    parts m (plus g v ins) X x = parts (rawMass58 w) (refined g ins s b) Y (project58 x) := by
  have h := sums58 l _ _ (residue g ins s b) (testAt g ins s b)
    (coarse_global g ins l s b) (fun _ => rfl) x
  have k := sums58 l _ _ (residue g ins s b) (testAt g ins s b)
    (fine_global g ins l s b) (fun _ => rfl) x
  exact ⟨Prod.ext h.1 h.2,Prod.ext k.1 k.2⟩

def globalEvent (w : ∀ d, W d → ℝ) (b : Fin B) (t : ℝ) (x : Raw58 W T B) :=
  let Y := testAt g ins s b
  let F := firstPages g ins s b
  let G := refined g ins s b
  Real.exp t * entropyRelative (rawMass58 w) F Y (F x) (Y x) <
    entropyRelative (rawMass58 w) G Y (G x) (Y x)

theorem global_event (b : Fin B) (t : ℝ) (x : Pool Unit W T 0 B) :
    event g l ins s b t x ↔ globalEvent g ins s w b t (project58 x) := by
  have h := relative58 l _ _ (residue g ins s b) (testAt g ins s b)
    (coarse_global g ins l s b) (fun _ => rfl) x
  have k := relative58 l _ _ (residue g ins s b) (testAt g ins s b)
    (fine_global g ins l s b) (fun _ => rfl) x
  unfold event globalEvent
  dsimp only [initial] at *
  rw [h,k]

variable [Fintype A]
theorem global_bound (hc : ∀ (b : Fin B) x, Applicable g (actual g l ins s b) ins x)
    {L Q : ℝ} (hcard : Real.log (2 * (Fintype.card A : ℝ)) ≤ L * Real.log (2 * Q))
    {t : ℝ} (ht : 0 < t) :
    (∑ x : Raw58 W T B, if ∃ b : Fin B, globalEvent g ins s w b t x then
        rawMass58 w x else 0) ≤
      (B : ℝ) * 192 * L * Real.log (2 * Q) / (T * t * min t 1) := by
  have h := marginal58 l (fun y : Raw58 W T B =>
    if ∃ b : Fin B, globalEvent g ins s w b t y then (1:ℝ) else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [← h]
  simpa only [global_event] using record_union g l ins s hc hcard ht

#print axioms marginal58
#print axioms sums58
#print axioms relative58
#print axioms pages_inj
#print axioms chronological
#print axioms balance
#print axioms split_at
#print axioms coarse_global
#print axioms fine_global
#print axioms test_count
#print axioms both_sums
#print axioms global_event
#print axioms global_bound
end
end Manin.Replay.Canonical
