import Std

/-! §30, v1 p. 115. Scan the remaining stages in increasing order.
At the next stage either stop at its direct block, enter a tagged list,
or skip that stage. A skip keeps scanning the same outer list. -/

namespace Manin

inductive EntropyLeaf (T : Nat) : Nat → Type where
  | stop {n} : EntropyLeaf T (n+1)
  | more {n} (tag : Option (Fin T)) (tail : EntropyLeaf T n) : EntropyLeaf T (n+1)
  deriving DecidableEq

/-- Stage i has n later stages. The third field scans the remaining
destinations in the same list. Only the middle field adds a copy tag. -/
inductive EntropyNested (W : Nat → Type) (T : Nat) : Nat → Nat → Type where
  | done {i} : EntropyNested W T i 0
  | step {i n} (raw : W (i+1)) (copies : Fin T → EntropyNested W T (i+1) n)
      (rest : EntropyNested W T (i+1) n) : EntropyNested W T i (n+1)

variable {T i n : Nat} {W : Nat → Type}

def entropyTarget (i : Nat) : {n : Nat} → EntropyLeaf T n → Nat
  | _, .stop => i+1
  | _, .more _ p => entropyTarget (i+1) p

theorem entropy_target_bounds (p : EntropyLeaf T n) :
    i < entropyTarget i p ∧ entropyTarget i p ≤ i+n := by
  induction p generalizing i with
  | stop => simp [entropyTarget]
  | more _ _ ih =>
    have h := ih (i := i+1)
    rw [entropyTarget]
    omega

abbrev EntropyFlat (W : Nat → Type) (T i n : Nat) :=
  (p : EntropyLeaf T n) → W (entropyTarget i p)

def entropyFlatten : {i n : Nat} → EntropyNested W T i n → EntropyFlat W T i n
  | _, _, .done => fun p => nomatch p
  | _, _, .step w copies rest => fun
    | .stop => w
    | .more none p => entropyFlatten rest p
    | .more (some j) p => entropyFlatten (copies j) p

def entropyPack : {i n : Nat} → EntropyFlat W T i n → EntropyNested W T i n
  | _, 0, _ => .done
  | _, _+1, f => .step (f .stop)
      (fun j => entropyPack (fun p => f (.more (some j) p)))
      (entropyPack (fun p => f (.more none p)))

theorem entropy_pack_flatten (x : EntropyNested W T i n) :
    entropyPack (entropyFlatten x) = x := by
  induction x with
  | done => rfl
  | step w copies rest hc hr =>
    simp only [entropyPack, entropyFlatten]
    rw [funext hc, hr]

theorem entropy_flatten_pack (f : EntropyFlat W T i n) :
    entropyFlatten (entropyPack f) = f := by
  induction n generalizing i with
  | zero => funext p; cases p
  | succ n ih =>
    funext p
    cases p with
    | stop => simp [entropyPack, entropyFlatten]
    | more tag p =>
      cases tag with
      | none =>
        simp only [entropyPack, entropyFlatten]
        exact congrFun (ih (i := i+1) (fun q => f (.more none q))) p
      | some j =>
        simp only [entropyPack, entropyFlatten]
        exact congrFun (ih (i := i+1) (fun q => f (.more (some j) q))) p

def entropyTags (T : Nat) : List (Option (Fin T)) :=
  (List.finRange T).map some ++ [none]

def entropyLeaves (T : Nat) : (n : Nat) → List (EntropyLeaf T n)
  | 0 => []
  | n+1 => .stop :: (entropyTags T).flatMap fun j =>
      (entropyLeaves T n).map (EntropyLeaf.more j)

private theorem entropy_fin_once {k : Nat} (j : Fin k) :
    (List.finRange k).countP (fun x => decide (x = j)) = 1 := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    cases j using Fin.cases with
    | zero => simp [List.finRange_succ, List.countP_cons, List.countP_map,
        Function.comp_def, List.countP_eq_zero]; intro a _; exact Fin.succ_ne_zero a
    | succ j => simp [List.finRange_succ, List.countP_cons, List.countP_map,
        Function.comp_def, ih]; exact Ne.symm (Fin.succ_ne_zero j)

private theorem entropy_tag_once (j : Option (Fin T)) :
    (entropyTags T).countP (fun x => decide (x = j)) = 1 := by
  cases j <;> simp [entropyTags, List.countP_map, Function.comp_def,
    List.countP_cons, List.countP_eq_zero, entropy_fin_once]

private theorem entropy_sum_bits {α : Type} (l : List α) (f : α → Bool) :
    (l.map (fun a => if f a then 1 else 0)).sum = l.countP f := by
  induction l <;> simp_all [List.countP_cons, Nat.add_comm]

theorem entropy_leaf_once (p : EntropyLeaf T n) :
    (entropyLeaves T n).countP (fun q => decide (q = p)) = 1 := by
  induction p with
  | stop =>
    rw [entropyLeaves, List.countP_cons]
    have hz : ∀ (l : List (Option (Fin T))) (k : Nat),
        (l.flatMap fun j => (entropyLeaves T k).map (EntropyLeaf.more j)).countP
          (fun q => decide (q = .stop)) = 0 := by
      intro l k
      rw [List.countP_eq_zero]
      simp
      intro a x _ y _ eq; subst a; simp
    rw [hz]
    simp
  | @more k j p ih =>
    have h (a : Option (Fin T)) :
        ((entropyLeaves T k).map (EntropyLeaf.more a)).countP
          (fun q => decide (q = .more j p)) = if decide (a = j) then 1 else 0 := by
      by_cases he : a = j
      · subst a
        simp [List.countP_map, Function.comp_def, ih]
      · simp [List.countP_map, Function.comp_def, he, List.countP_eq_zero]
    rw [entropyLeaves, List.countP_cons, List.countP_flatMap]
    simp only [Function.comp_def, h]
    rw [entropy_sum_bits, entropy_tag_once]
    simp

private theorem entropy_sum_constant {α : Type} (l : List α) (v : Nat) :
    (l.map (fun _ => v)).sum = l.length * v := by
  induction l <;> simp_all [Nat.succ_mul, Nat.add_comm]

theorem entropy_leaf_count {d : Nat} (hi : i < d) (hd : d ≤ i+n) :
    (entropyLeaves T n).countP (fun p => decide (entropyTarget i p = d)) =
      (T+1)^(d-i-1) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [entropyLeaves, List.countP_cons, List.countP_flatMap]
    simp only [Function.comp_def, List.countP_map, entropyTarget]
    rw [entropy_sum_constant (entropyTags T)
      ((entropyLeaves T n).countP (fun p => decide (entropyTarget (i+1) p = d)))]
    have ht : (entropyTags T).length = T+1 := by simp [entropyTags]
    rw [ht]
    by_cases he : i+1 = d
    · subst d
      have hz : (entropyLeaves T n).countP
          (fun p => decide (entropyTarget (i+1) p = i+1)) = 0 := by
        rw [List.countP_eq_zero]
        intro p _
        simp [Nat.ne_of_gt ((entropy_target_bounds (i := i+1) p).1)]
      simp [hz, show i+1-i-1 = 0 by omega]
    · rw [ih (i := i+1) (by omega) (by omega)]
      rw [show d-i-1 = d-(i+1)-1+1 by omega, Nat.pow_succ]
      simp [he, Nat.mul_comm]

variable {M : Type}

/-- In order: direct block, the T recursively weighted copies, then
the remaining destinations. No path enumeration is used here. -/
def entropyNestedFactors (w : ∀ d, W d → M) :
    {i n : Nat} → EntropyNested W T i n → List M
  | _, _, .done => []
  | i, _, .step v copies rest =>
    w (i+1) v :: ((List.finRange T).flatMap (fun j => entropyNestedFactors w (copies j))
      ++ entropyNestedFactors w rest)

def entropyFlatFactors (w : ∀ d, W d → M) (f : EntropyFlat W T i n) : List M :=
  (entropyLeaves T n).map (fun p => w (entropyTarget i p) (f p))

theorem entropy_flatten_factors (w : ∀ d, W d → M) (x : EntropyNested W T i n) :
    entropyFlatFactors w (entropyFlatten x) = entropyNestedFactors w x := by
  induction x with
  | done => rfl
  | step v copies rest hc hr =>
    unfold entropyFlatFactors at *
    simp only [entropyLeaves, entropyTags, List.flatMap_append, List.flatMap_map,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_append,
      List.map_flatMap, List.map_map, Function.comp_def, entropyFlatten, entropyTarget,
      entropyNestedFactors, hc, hr]

/-- Arbitrary ordered product, in particular for nonnegative real weights.
The factor list identity needs no normalization or commutativity. -/
theorem entropy_flatten_weight [Mul M] [OfNat M 1] (w : ∀ d, W d → M)
    (x : EntropyNested W T i n) :
    (entropyFlatFactors w (entropyFlatten x)).foldr (· * ·) 1 =
      (entropyNestedFactors w x).foldr (· * ·) 1 := by
  rw [entropy_flatten_factors]

/-- With one copy and two destinations the two final-stage values are separate. -/
def entropyExampleTree : EntropyNested (fun _ => Fin 3) 1 0 2 :=
  .step 0 (fun _ => .step 1 (fun _ => .done) .done)
    (.step 2 (fun _ => .done) .done)

def entropyExampleFlat : EntropyFlat (fun _ => Fin 3) 1 0 2
  | .stop => 0
  | .more (some _) .stop => 1
  | .more none .stop => 2

example : entropyFlatten entropyExampleTree = entropyExampleFlat := by
  funext p
  cases p with
  | stop => simp [entropyFlatten, entropyExampleTree, entropyExampleFlat]
  | more j q =>
    cases q with
    | stop => cases j <;> simp [entropyFlatten, entropyExampleTree, entropyExampleFlat]
    | more _ r => cases r

example : entropyPack entropyExampleFlat = entropyExampleTree := by
  simp [entropyPack, entropyExampleFlat, entropyExampleTree]

#print axioms entropy_target_bounds
#print axioms entropy_pack_flatten
#print axioms entropy_flatten_pack
#print axioms entropy_leaf_once
#print axioms entropy_leaf_count
#print axioms entropy_flatten_factors
#print axioms entropy_flatten_weight

end Manin
