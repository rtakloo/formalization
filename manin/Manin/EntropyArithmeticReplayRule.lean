import Manin.EntropyReplayGainApplication

/-! §30 (30.1). Integral coordinates are used only while live.
The rational component is retained independently. -/
namespace Manin.Replay
namespace Arithmetic
noncomputable section
open scoped Classical

variable {W : ℕ → Type} {F S B A : Type} [Group F]

structure Data (W : ℕ → Type) (F S B A : Type) [Group F] where
  e : ℕ
  slots : Sigma W → List ℕ
  excluded : Sigma W → Bool
  L : ℕ → Type
  [groupL : ∀ p, Group (L p)]
  K : ∀ p, Subgroup (L p)
  Z : ℕ → Type
  [action : ∀ p, MulAction (L p) (Z p)]
  loc : ∀ p, F →* L p
  R : ℕ → ℕ → Type
  [groupR : ∀ p d, Group (R p d)]
  reduce : ∀ p d, K p →* R p d
  background : F
  contact : Sigma W → ∀ p, Z p
  rep : S → ∀ p, Z p
  size : F → ℝ
  rank : F → ℕ
  cell : F → B
  test : F → A

attribute [local instance] Data.groupL Data.action Data.groupR

variable (d : Data W F S B A)

abbrev Live := F × (∀ p, d.K p)
abbrev Place (b : Sigma W) := {p // p ∈ d.slots b}
abbrev Image (b : Sigma W) (δ : ℕ → ℕ) := ∀ p : Place d b, d.R p.val (δ p.val)
abbrev Mod (b : Sigma W) := Image d b (depth d.e d.slots b)

def reduction (b : Sigma W) : Live d →* Mod d b where
  toFun h p := d.reduce p.val _ (h.2 p.val)
  map_one' := by funext p; exact map_one (d.reduce p.val _)
  map_mul' x y := by funext p; exact map_mul (d.reduce p.val _) _ _

def pad (h : F) : Live d :=
  (h, fun p => if hi : d.loc p h ∈ d.K p then ⟨_,hi⟩ else 1)

def Accurate (x : Live d) (p : ℕ) := (x.2 p).val = d.loc p x.1

theorem live_mul (x : Live d) (h : F) (p : ℕ) (hx : Accurate d x p)
    (hh : d.loc p h ∈ d.K p) : Accurate d (x * pad d h) p := by
  change (x.2 p).val * ((pad d h).2 p).val = d.loc p (x.1 * h)
  unfold Accurate at hx
  simp only [pad, dif_pos hh, map_mul, hx]

def Good (b : Sigma W) := d.excluded b = false ∧ (d.slots b).Nodup

/-- Geometric stabilizer input on each admissible contact coset. -/
def KernelFix : Prop :=
  ∀ b, Good d b → ∀ p ∈ d.slots b, ∀ k : d.K p, d.reduce p d.e k = 1 →
    k.val • d.contact b p = d.contact b p

def target (b : Sigma W) (s : S) (h : F) (p : ℕ) :=
  if p ∈ d.slots b then (d.loc p (d.background * h))⁻¹ • d.contact b p
  else d.rep s p

def Reach (b : Sigma W) (x : Live d) :=
  ∀ p ∈ d.slots b, d.loc p d.background ∈ d.K p ∧ Accurate d x p

theorem target_eq (hk : KernelFix d) (b : Sigma W) (hb : Good d b) (s : S)
    (x y : Live d) (hx : Reach d b x) (hy : Reach d b y)
    (he : reduction d b x = reduction d b y) :
    target d b s x.1 = target d b s y.1 := by
  funext p
  by_cases hp : p ∈ d.slots b
  · have hr := congrFun he (⟨p,hp⟩ : Place d b)
    change d.reduce p (d.e * (d.slots b).count p) (x.2 p) =
      d.reduce p (d.e * (d.slots b).count p) (y.2 p) at hr
    rw [List.count_eq_one_of_mem hb.2 hp, mul_one] at hr
    let a : d.K p := ⟨d.loc p d.background, (hx p hp).1⟩
    have hf := hk b hb p hp ((a * y.2 p) * (a * x.2 p)⁻¹) (by
      rw [map_mul, map_inv, map_mul, map_mul, hr, mul_inv_cancel])
    change ((d.loc p d.background * (y.2 p).val) *
      (d.loc p d.background * (x.2 p).val)⁻¹) • d.contact b p = _ at hf
    have h1 := (hx p hp).2
    have h2 := (hy p hp).2
    unfold Accurate at h1 h2
    simp only [target, if_pos hp, map_mul, ← h1, ← h2]
    rw [mul_smul] at hf
    exact (inv_smul_eq_iff.mpr hf.symm).symm
  · simp [target, hp]

def Fits (z : ∀ p, d.Z p) (a : F × S) :=
  ∀ p, d.loc p a.1 • d.rep a.2 p = z p

def Best (z : ∀ p, d.Z p) (a : F × S) :=
  Fits d z a ∧ ∀ c, Fits d z c → d.size a.1 < d.size c.1 ∨
    (d.size a.1 = d.size c.1 ∧ d.rank a.1 ≤ d.rank c.1)

def select (s : S) (z : ∀ p, d.Z p) : F × S :=
  if h : ∃ a, Best d z a then Classical.choose h else (1,s)

def choose (b : Sigma W) (s : S) (q : Mod d b) : Live d × S :=
  if h : ∃ x, Reach d b x ∧ reduction d b x = q then
    let a := select d s (target d b s (Classical.choose h).1)
    (pad d a.1, a.2)
  else (1,s)

def rule : Rule W (Live d) S (B × A) where
  e := d.e
  slots := d.slots
  excluded := d.excluded
  residue := Image d
  red := reduction d
  choose := choose d
  mark _ _ h := (d.cell h.1, d.test h.1)


theorem insert_best (hk : KernelFix d) (b : Sigma W) (hb : Good d b)
    (s : S) (x : Live d) (hx : Reach d b x) (a : F × S)
    (ha : Best d (target d b s x.1) a)
    (hu : ∀ c, Best d (target d b s x.1) c → c = a) :
    insert (rule d) b s (reduction d b x) =
      (pad d a.1, a.2, d.cell a.1, d.test a.1) := by
  have h : ∃ y, Reach d b y ∧ reduction d b y = reduction d b x := ⟨x,hx,rfl⟩
  have hy := Classical.choose_spec h
  have ht := target_eq d hk b hb s _ x hy.1 hx hy.2
  have hs : select d s (target d b s x.1) = a := by
    unfold select
    rw [dif_pos (show ∃ c, Best d (target d b s x.1) c from ⟨a,ha⟩)]
    exact hu _ (Classical.choose_spec _)
  have hc : choose d b s (reduction d b x) = (pad d a.1,a.2) := by
    simp only [choose, dif_pos h, ht, hs]
  simp [insert, rule, hb.1, hb.2, hc, pad]

theorem collision (b : Sigma W) (hb : ¬ Good d b) (s : S) (x : Live d) :
    insert (rule d) b s (reduction d b x) = (1,s,d.cell 1,d.test 1) := by
  by_cases h : d.excluded b = false
  · have hn : ¬ (d.slots b).Nodup := fun hn => hb ⟨h,hn⟩
    simp [insert, rule, h, hn]
  · simp [insert, rule, Bool.eq_true_of_not_eq_false h]

/-- For a fixed size the tie order distinguishes candidates. The state
is unique on a given finite coset tuple as in (20.3). -/
theorem best_unique {z : ∀ p, d.Z p} (hr : Function.Injective d.rank)
    (hs : ∀ a c, Fits d z a → Fits d z c → a.2 = c.2)
    {a c : F × S} (ha : Best d z a) (hc : Best d z c) : c = a := by
  apply Prod.ext _ (hs c a hc.1 ha.1)
  apply hr
  rcases ha.2 c hc.1 with h|h
  · rcases hc.2 a ha.1 with g|g
    · exact False.elim (asymm h g)
    · exact False.elim (ne_of_lt h g.1.symm)
  · rcases hc.2 a ha.1 with g|g
    · exact False.elim (ne_of_lt g h.1.symm)
    · exact le_antisymm g.2 h.2

/-- Off the support of the state representatives the common coset
has stabilizer contained in K. This also applies at an unused test prime. -/
def Outside (p : ℕ) : Prop :=
  ∃ z : d.Z p, (∀ s, d.rep s p = z) ∧ ∀ g : d.L p, g • z = z → g ∈ d.K p

theorem later_integral (b : Sigma W) (s : S) (h : F) (a : F × S)
    (ha : Fits d (target d b s h) a) (p : ℕ) (hp : p ∉ d.slots b)
    (ho : Outside d p) : d.loc p a.1 ∈ d.K p := by
  obtain ⟨z,hz,hk⟩ := ho
  apply hk
  simpa only [target, if_neg hp, hz] using ha p

theorem step_correct (hk : KernelFix d) (hr : Function.Injective d.rank)
    (b : Sigma W) (hb : Good d b) (s : S) (x : Live d) (hx : Reach d b x)
    (hs : ∀ a c, Fits d (target d b s x.1) a → Fits d (target d b s x.1) c → a.2 = c.2)
    (a : F × S) (ha : Best d (target d b s x.1) a) :
    let z := insert (rule d) b s (reduction d b x)
    z = (pad d a.1, a.2, d.cell a.1, d.test a.1) ∧
    ∀ p ∉ d.slots b, Outside d p → Accurate d x p →
      d.loc p a.1 ∈ d.K p ∧ Accurate d (x * z.1) p := by
  dsimp only
  rw [insert_best d hk b hb s x hx a ha (fun _ hc => best_unique d hr hs ha hc)]
  refine ⟨rfl, fun p hp ho hxp => ?_⟩
  have hi := later_integral d b s x.1 a ha.1 p hp ho
  exact ⟨hi, live_mul d x a.1 p hxp hi⟩

theorem passive {T i n : ℕ} (z : EntropyNested W T i n) (j : EntropyLeaf T n)
    (x : Live d) (p : Place d (raw z j)) :
    (decorate (rule d) x z).2 j p =
      d.reduce p.val (depth d.e d.slots (raw z j) p.val) (x.2 p.val) := rfl

variable {T : ℕ} {Ω : Type} {w : ∀ i, W i → ℝ} {μ : Ω → ℝ}
  [∀ i, Fintype (W i)] (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)


include hw hw1 in
theorem arithmetic_replay (v : View w T μ A (Live d) S (B × A)) :
    GainReplay (stage (rule d) v hw hw1).early (stage (rule d) v hw hw1).block
      (stage (rule d) v hw hw1).prefixMap (stage (rule d) v hw hw1).extra :=
  stage_replay (rule d) v hw hw1

variable [Fintype Ω] [Fintype A] [DecidableEq A] {J : Type} [Fintype J]

include hw hw1 in
theorem arithmetic_union (hT : 0 < T) (hμ : ∀ x, 0 ≤ μ x)
    (views : J → View w T μ A (Live d) S (B × A))
    {L Q : ℝ} (hcard : Real.log (2 * (Fintype.card A : ℝ)) ≤ L * Real.log (2 * Q))
    {t : ℝ} (ht : 0 < t) :
    (∑ x, if ∃ j, (stage (rule d) (views j) hw hw1).bad t x then μ x else 0) ≤
      (Fintype.card J : ℝ) * 192 * L * Real.log (2 * Q) / (T * t * min t 1) :=
  replay_union (rule d) hw hw1 hT hμ views hcard ht

#print axioms Arithmetic.live_mul
#print axioms Arithmetic.target_eq
#print axioms Arithmetic.insert_best
#print axioms Arithmetic.collision
#print axioms Arithmetic.best_unique
#print axioms Arithmetic.later_integral
#print axioms Arithmetic.step_correct
#print axioms Arithmetic.passive
#print axioms Arithmetic.arithmetic_replay
#print axioms Arithmetic.arithmetic_union
end
end Arithmetic
end Manin.Replay
