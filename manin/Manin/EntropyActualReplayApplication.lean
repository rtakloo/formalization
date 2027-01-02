import Manin.EntropyAuxiliarySampleBridge
import Manin.EntropyRecordDeterminacy
import Manin.EntropyAttainedFiber

/-! §30, pp. 115–117. Right multiplication of live reductions, with
one insertion per direct block and passive reads after that insertion. -/

namespace Manin
namespace Replay

variable {W : ℕ → Type} {H S M E C : Type} [Group H] {T i n : ℕ}

/-- The depth profile counts every occurrence of a prime within a block. -/
def depth (e : ℕ) (slots : Sigma W → List ℕ) (w : Sigma W) (p : ℕ) :=
  e * (slots w).count p

/-- Arithmetic input. H can include the rational group alongside padded local images.
Choose Q at the full depth profile of the tagged raw block. The state,
archimedean cell and test residue are retained via S and M. -/
structure Rule (W : ℕ → Type) (H S M : Type) [Group H] where
  e : ℕ
  slots : Sigma W → List ℕ
  residue : Sigma W → (ℕ → ℕ) → Type
  [mon : ∀ w d, Monoid (residue w d)]
  red : ∀ w, H →* residue w (depth e slots w)
  excluded : Sigma W → Bool
  choose : ∀ w, S → residue w (depth e slots w) → H × S
  mark : ℕ → S → H → M

attribute [instance] Rule.mon

variable (r : Rule W H S M)

abbrev Q (w : Sigma W) := r.residue w (depth r.e r.slots w)

def insert (w : Sigma W) (s : S) (q : Q r w) : H × S × M :=
  let z := if r.excluded w || !(r.slots w).Nodup then (1,s) else r.choose w s q
  (z.1,z.2,r.mark w.1 z.2 z.1)

def raw (x : EntropyNested W T i n) (p : EntropyLeaf T n) : Sigma W :=
  ⟨entropyTarget i p, entropyFlatten x p⟩

abbrev Decor (T i n : ℕ) :=
  EntropyRecordedBlock (fun x : EntropyNested W T i n => ∀ p, Q r (raw x p))

def decorate (h : H) (x : EntropyNested W T i n) : Decor r T i n :=
  ⟨x, fun p => r.red (raw x p) h⟩

/-- A stage stores its state and mark (including the emitted test residue),
integer and exactly the selected decorated lists, indexed by tag. -/
def History (T : ℕ) : ℕ → ℕ → Type
  | _, 0 => Unit
  | b, k+1 => (S × List M × Fin T × (Fin T → Option (Decor r T (b+1) k))) ×
      History T (b+1) k

def run : {b k : ℕ} → EntropyNested W T b k → S → H → (Fin k → Fin T) →
    History r T b k
  | _, _, .done, _, _, _ => ()
  | b, _, .step w copies rest, s, h, u =>
    let z := entropyActualTrace (Q r) r.red (insert r) s h 1 [⟨b+1,w⟩]
    let h' := h * z.2.1
    ((z.1, z.2.2, u 0, fun j =>
      if j < u 0 then some (decorate r h' (copies j)) else none),
      run rest z.1 h' (fun k => u k.succ))

theorem run_eq (x : EntropyNested W T i n) (s : S) (h g : H)
    (u : Fin n → Fin T) (hr : ∀ p, r.red (raw x p) h = r.red (raw x p) g) :
    run r x s h u = run r x s g u := by
  induction x generalizing s h g with
  | done => rfl
  | @step b k w copies rest _ ih =>
    have hz := entropy_trace_determined_by_base_reductions (Q r) r.red
      (insert r) s h g 1 [⟨b+1,w⟩] (by
        intro v hv
        obtain rfl := List.mem_singleton.mp hv
        simpa only [raw, entropyTarget, entropyFlatten] using hr .stop)
    have hp (j : Fin T) (v : H) :
        decorate r (h * v) (copies j) = decorate r (g * v) (copies j) := by
      unfold decorate
      congr 1
      funext p
      rw [map_mul, map_mul]
      apply congrArg (· * _)
      simpa only [raw, entropyTarget, entropyFlatten] using hr (.more (some j) p)
    have ht (t : S) (v : H) :
        run r rest t (h * v) (fun l => u l.succ) =
        run r rest t (g * v) (fun l => u l.succ) := by
      apply ih
      intro p
      rw [map_mul, map_mul]
      apply congrArg (· * _)
      simpa only [raw, entropyTarget, entropyFlatten] using hr (.more none p)
    simp only [run, hz, hp, ht]

theorem decode (x y : EntropyNested W T i n) (s : S) (h g : H)
    (u : Fin n → Fin T) (he : decorate r h x = decorate r g y) :
    run r x s h u = run r y s g u := by
  obtain rfl : x = y := congrArg Sigma.fst he
  have heq := (Sigma.mk.inj he).2
  exact run_eq r x s h g u (congrFun (eq_of_heq heq))

abbrev RawSpace (E : Type) (W : ℕ → Type) (T i n : ℕ) :=
  E × (Fin (T+1) → EntropyIndexedTail W T i n)

abbrev Space (E : Type) (W : ℕ → Type) (T i n : ℕ) :=
  RawSpace E W T i n × (Fin n → Fin T)

variable (prev : E → C × S) (base : E → H)

noncomputable def exchange (a : Fin T) (z : Space E W T i n) : Space E W T i n :=
  let y := entropySampleBridge E W T i n (z.1.1,z.1.2,a,z.2)
  let t := entropyAuxiliarySwap a y.1
  ((t.earlier,t.tails),y.2)

noncomputable def prefixRecord (k : ℕ) (z : RawSpace E W T i n) :
    (C × S) × (Fin T → Option (Decor r T i n)) :=
  (prev z.1, fun j => if j.val < k then some
    (decorate r (base z.1) ((entropyTailEquiv W T i n).symm (z.2 j.succ))) else none)

noncomputable def later (_a : Fin T) (z : Space E W T i n) :=
  run r ((entropyTailEquiv W T i n).symm (z.1.2 0)) (prev z.1.1).2
    (base z.1.1) z.2

theorem replay (a : Fin T) (x y : Space E W T i n)
    (h : (prefixRecord r prev base (a.val+1) x.1,x.2) =
      (prefixRecord r prev base (a.val+1) y.1,y.2)) :
    (prefixRecord r prev base a.val (exchange a x).1,later r prev base a (exchange a x)) =
    (prefixRecord r prev base a.val (exchange a y).1,later r prev base a (exchange a y)) := by
  obtain ⟨hc,hu⟩ := Prod.mk.inj h
  obtain ⟨hs,hl⟩ := Prod.mk.inj hc
  apply Prod.ext
  · apply Prod.ext
    · exact hs
    funext j
    by_cases hj : j.val < a.val
    · have hne := Fin.succ_injective T |>.ne (show j ≠ a from ne_of_lt hj)
      have hh : j.val < a.val + 1 := by omega
      simpa only [prefixRecord, exchange, entropySampleBridge, entropyAuxiliarySwap,
        Equiv.coe_fn_mk, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j) hne,
        if_pos hj, if_pos hh] using congrFun hl j
    · simp only [prefixRecord, if_neg hj]
  · have hd := congrFun hl a
    simp only [if_pos (Nat.lt_succ_self a.val), Option.some.injEq] at hd
    simp only [later, exchange, entropySampleBridge, entropyAuxiliarySwap, Equiv.coe_fn_mk,
      Equiv.swap_apply_left, hs, hu]
    exact decode r _ _ _ _ _ _ hd

noncomputable def enlarged (a : Fin T) (z : Space E W T i n) :=
  (prefixRecord r prev base (a.val+1) z.1,z.2)

noncomputable def fine (a : Fin T) (z : Space E W T i n) :=
  (prefixRecord r prev base a.val (exchange a z).1,later r prev base a (exchange a z))

/-- Arbitrary weights include the named slice law, with zero atoms removed.
No extension to empty fibers and no finite ambient frame group required. -/
theorem attained (a : Fin T) (mass : Space E W T i n → ℝ) :
    let P := fun z : EntropyPositiveSupport mass => enlarged r prev base a z.val
    ∃ f : EntropyAttainedLabel P → _,
      ∀ z : EntropyPositiveSupport mass, f ⟨P z, ⟨z,rfl⟩⟩ = fine r prev base a z.val := by
  intro P
  let D := fun z : EntropyPositiveSupport mass => fine r prev base a z.val
  have hd : ∀ x y, P x = P y → D x = D y :=
    fun x y => replay r prev base a x.val y.val
  exact ⟨entropyAttainedProjection P D hd, entropy_attained_fiber_factorization P D hd⟩

namespace Test

abbrev Bit := Multiplicative (ZMod 2)
abbrev Blocks (_ : ℕ) := Fin 2

/-- Repeated prime 3 in each direct block. Only passive value one
reads the nontrivial projection. -/
noncomputable def rule : Rule Blocks Bit Unit Unit where
  e := 2
  slots w := if w.2 = 0 then [3,3] else [5]
  residue _ _ := Bit
  red w := if w.2 = 0 then 1 else MonoidHom.id _
  excluded _ := false
  choose _ s _ := (Multiplicative.ofAdd 1,s)
  mark _ _ _ := ()

def tree : EntropyNested Blocks 2 0 2 :=
  .step 0 (fun _ => .step 1 (fun _ => .done) .done)
    (.step 0 (fun _ => .done) .done)

theorem collision (h g : Bit) (hne : h ≠ g) :
    depth rule.e rule.slots ⟨1,0⟩ 3 = 4 ∧
    insert rule ⟨1,0⟩ () h = (1,(),()) ∧
    run rule tree () h (fun _ => 0) = run rule tree () g (fun _ => 0) ∧
    run rule tree () h (fun _ => 1) ≠ run rule tree () g (fun _ => 1) := by
  refine ⟨by rfl, by simp [insert,rule], ?_, ?_⟩
  · simp [run,tree,entropyActualTrace,insert,rule]
  · intro he
    have he' := congrFun (congrArg (fun t => t.1.2.2.2) he) (0 : Fin 2)
    simp [run,tree,entropyActualTrace,insert,rule,decorate] at he'
    apply hne
    have hh := congrFun he' EntropyLeaf.stop
    simpa [raw,entropyTarget,entropyFlatten] using hh

end Test

/-- Finite common label spaces even when the ambient frame, state or
mark types are infinite. Only prefix lengths through T are needed. -/
abbrev PrefixImage (T i n : ℕ) :=
  Set.range (fun z : Fin (T+1) × RawSpace E W T i n =>
    prefixRecord r prev base z.1.val z.2)

abbrev LaterImage (T i n : ℕ) :=
  Set.range (fun z : Fin T × Space E W T i n => later r prev base z.1 z.2)

noncomputable def P (k : ℕ) (z : RawSpace E W T i n) : PrefixImage r prev base T i n :=
  ⟨prefixRecord r prev base (min k T) z,
    ⟨(⟨min k T, Nat.lt_succ_of_le (min_le_right k T)⟩,z),rfl⟩⟩

noncomputable def D (a : Fin T) (z : Space E W T i n) : LaterImage r prev base T i n :=
  ⟨later r prev base a z,⟨(a,z),rfl⟩⟩

theorem finite_replay (a : Fin T) (x y : Space E W T i n)
    (h : (P r prev base (a.val+1) x.1,x.2) = (P r prev base (a.val+1) y.1,y.2)) :
    (P r prev base a.val (exchange a x).1,D r prev base a (exchange a x)) =
    (P r prev base a.val (exchange a y).1,D r prev base a (exchange a y)) := by
  obtain ⟨hp,hu⟩ := Prod.mk.inj h
  have hc := congrArg Subtype.val hp
  simp only [P,min_eq_left (show a.val+1 ≤ T from a.isLt)] at hc
  have he := replay r prev base a x y (Prod.ext hc hu)
  apply Prod.ext
  · apply Subtype.ext
    simpa only [P,min_eq_left a.isLt.le] using congrArg Prod.fst he
  · exact Subtype.ext (congrArg Prod.snd he)

theorem finite_images [Fintype E] [∀ d, Fintype (W d)] :
    Finite (PrefixImage r prev base T i n) ∧ Finite (LaterImage r prev base T i n) :=
  ⟨Set.finite_range _, Set.finite_range _⟩

#print axioms run_eq
#print axioms decode
#print axioms replay
#print axioms attained
#print axioms finite_replay
#print axioms finite_images
#print axioms Test.collision
end Replay
end Manin
