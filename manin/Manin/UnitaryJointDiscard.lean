import Manin.UnitaryBlockEscape
import Manin.UnitaryContactCutoffRemoval

/-! Provisional A144. arXiv:2612.37749v1, §§30, 32, lines 7105–7119,
7380–7394 and 7447–7466. The mass of the second cutoff uses unrestricted
prefix fibers. The first cutoff uses a single record and frame for all
last primes, with the original conditional block law at fixed outside data. -/

namespace Manin

open Finset Filter Real
open scoped Classical

section Prefix

variable {Ω R G H : Type} [Fintype Ω] [Fintype G] [DecidableEq G]
    [Fintype H] [DecidableEq H] {m : ℕ} {P : Fin m → Type}

/-- The second cutoff fails at a block whose reduced residue avoids the first cutoff. -/
def unitaryResidueSmall (w : Ω → ℝ) (record : Ω → R) (residue : Ω → Fin m → G)
    (project : ∀ b, R → P b) (red : G → H) (n : ℕ) (δ δ' q : ℝ)
    (b : Fin m) (ω : Ω) : Prop :=
  let μ := unitaryResidueMu w record residue project (record ω) b
  red (residue ω b) ∉ unitaryResidueOmega n δ q red μ ∧
    unitaryResidueMass n δ q red μ < q ^ (-δ')

/-- Cross-multiply the conditional masses on the whole prefix fiber, including
zero-weight fibers, before summing over the possible prefixes. -/
theorem unitary_residue_small_mass (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (hwSum : ∑ ω, w ω = 1)
    (record : Ω → R) (residue : Ω → Fin m → G) (project : ∀ b, R → P b) (red : G → H)
    (n : ℕ) (δ : ℝ) {δ' q Q : ℝ} (hδ' : 0 < δ') (hQ : 0 < Q) (hq : Q ≤ q) (b : Fin m) :
    (∑ ω, w ω * if unitaryResidueSmall w record residue project red n δ δ' q b ω then 1
      else 0) ≤ Q ^ (-δ') := by
  let key := fun ω ↦ project b (record ω)
  let test := fun ω ↦ w ω * if unitaryResidueSmall w record residue project red n δ δ' q b ω
    then 1 else 0
  let keys := univ.image key
  have hmap (ω : Ω) (hω : ω ∈ univ) : key ω ∈ keys := mem_image_of_mem key hω
  have hbound (k : P b) (hk : k ∈ keys) :
      (∑ ω ∈ univ.filter (fun ω ↦ key ω = k), test ω) ≤
        (∑ ω ∈ univ.filter (fun ω ↦ key ω = k), w ω) * Q ^ (-δ') := by
    obtain ⟨ω₀, _, rfl⟩ := mem_image.mp hk
    let fiber := univ.filter (fun ω ↦ key ω = key ω₀)
    let mass := ∑ ω ∈ fiber, w ω
    let μ := unitaryResidueMu w record residue project (record ω₀) b
    have hm : 0 ≤ mass := sum_nonneg fun ω _ ↦ hw ω
    have hcross (y : G) : mass * μ y =
        ∑ ω ∈ fiber.filter (fun ω ↦ residue ω b = y), w ω := by
      let s := fiber.filter (fun ω ↦ residue ω b = y)
      change mass * ((∑ ω ∈ s, w ω) / mass) = ∑ ω ∈ s, w ω
      by_cases hz : mass = 0
      · rw [hz, zero_mul]
        exact le_antisymm (sum_nonneg fun ω _ ↦ hw ω)
          ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ ↦ hw ω).trans_eq hz)
      exact mul_div_cancel₀ _ hz
    let A := unitaryResidueOmega n δ q red μ
    have heq : (∑ ω ∈ fiber, test ω) =
        mass * (if unitaryResidueMass n δ q red μ < q ^ (-δ') then
          unitaryResidueMass n δ q red μ else 0) := by
      rw [← sum_fiberwise fiber (fun ω ↦ residue ω b) test]
      by_cases hsmall : unitaryResidueMass n δ q red μ < q ^ (-δ')
      · rw [if_pos hsmall]
        unfold unitaryResidueMass
        rw [mul_sum]
        refine sum_congr rfl fun y _ ↦ ?_
        have htest (ω) (hω : ω ∈ fiber.filter (fun ω ↦ residue ω b = y)) :
            test ω = if red y ∉ A then w ω else 0 := by
          obtain ⟨hω, hy⟩ := mem_filter.mp hω
          have hμ : unitaryResidueMu w record residue project (record ω) b = μ := by
            unfold unitaryResidueMu μ
            rw [show project b (record ω) = project b (record ω₀) from (mem_filter.mp hω).2]
            rfl
          simp only [test, unitaryResidueSmall, hμ, hy, hsmall, and_true, mul_ite, mul_one,
            mul_zero, A]
        rw [sum_congr rfl htest]
        split
        · exact (hcross y).symm
        · simp
      · rw [if_neg hsmall, mul_zero]
        refine sum_eq_zero fun y _ ↦ sum_eq_zero fun ω hω ↦ ?_
        have hμ : unitaryResidueMu w record residue project (record ω) b = μ := by
          unfold unitaryResidueMu μ
          rw [show project b (record ω) = project b (record ω₀) from
            (mem_filter.mp (mem_filter.mp hω).1).2]
          rfl
        simp [test, unitaryResidueSmall, hμ, hsmall]
    rw [heq]
    apply mul_le_mul_of_nonneg_left _ hm
    split
    · rename_i hsmall
      exact hsmall.le.trans (rpow_le_rpow_of_nonpos hQ hq (neg_nonpos.mpr hδ'.le))
    · exact rpow_nonneg hQ.le _
  change (∑ ω, test ω) ≤ _
  rw [← sum_fiberwise_of_maps_to hmap test]
  refine (sum_le_sum hbound).trans_eq ?_
  rw [← sum_mul, sum_fiberwise_of_maps_to hmap w, hwSum, one_mul]

end Prefix



/-- At one stage, the original tuple law splits into an outside law and
the original conditional block laws. The record and frame for a tuple
are chosen independently of the last prime and its contact. The alphabet
`A` is local to the block estimate. At each outside index the geometric
family and its degree bound must cover any padding of the reachable labels. -/
structure UnitaryDiscardBlock (Ω A : Type) [Fintype A] (w : Ω → ℝ) (T : Finset ℕ)
    (a d C L Q C₁ R₁ : ℝ) (n : ℕ) where
  O : Type
  W : Type
  X : Type
  ι : Type
  G : Type
  R : Type
  [finiteOutside : Fintype O]
  [finiteBlock : Fintype W]
  [finiteCoeff : Fintype ι]
  [addGroup : AddCommGroup G]
  [finiteEval : Fintype G]
  [zeroValue : Zero R]
  split : Ω ≃ O × W
  outside : O → ℝ
  block : O → W → ℝ
  outside_nonneg : ∀ o, 0 ≤ outside o
  outside_total : ∑ o, outside o = 1
  block_nonneg : ∀ o u, 0 ≤ block o u
  block_total : ∀ o, ∑ u, block o u = 1
  weight : ∀ ω, w ω = outside (split ω).1 * block (split ω).1 (split ω).2
  prefixIndex : Ω → A
  frame : Ω → X
  regular : O → W → Prop
  frames : O → W → Set X
  hits : O → A → X → Finset ℕ
  eval : O → A → (ι → ℤ) →+ G
  value : O → A → (ι → ℤ) → X → R
  norm : R → ℤ
  sectionOf : O → A → (ι → ℤ) → X → Prop
  proper : (X → Prop) → Prop
  degree : (X → Prop) → ℕ
  budget : O → ℝ
  size : O → ℕ
  whole : ∀ o, UnitaryWholeBlock univ (block o) (regular o) (frames o) proper degree
    (budget o) C₁ R₁
  box : ∀ o, a * Q ^ (n + 1) / L ^ (2 * n + 1) ≤
    log ((size o + 1 : ℕ) : ℝ) * Fintype.card ι
  list : log (Fintype.card G : ℝ) ≤ d * Q ^ (n + 1) / L ^ (2 * n + 4)
  zero_norm : ∀ y, norm y = 0 → y = 0
  section_mem : ∀ o r z x, value o r z x = 0 → sectionOf o r z x
  subset : ∀ o u, regular o u → ∀ x ∈ frames o u, ∀ r, hits o r x ⊆ T
  family : ∀ o (z : A → ι → ℤ),
    (∀ r, z r ≠ 0 ∧ (∀ i, |z r i| ≤ (size o : ℤ)) ∧ eval o r (z r) = 0) →
      (∀ r, proper (sectionOf o r (z r))) ∧
      (∑ r, (degree (sectionOf o r (z r)) : ℝ)) ≤ budget o
  geometry : ∀ o r z, z ≠ 0 → (∀ i, |z i| ≤ (size o : ℤ)) → eval o r z = 0 →
    ∀ u, regular o u → ∀ x ∈ frames o u,
      (∀ p ∈ hits o r x, (p : ℤ) ∣ norm (value o r z x)) ∧
      (norm (value o r z x) ≠ 0 → log |(norm (value o r z x) : ℝ)| ≤ C * (Q / L))

section LastContact

variable {Ω I : Type} [Fintype Ω] [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    {w : Ω → ℝ} {v : I → ℝ} {ξ : ∀ i, J i → ℝ}

/-- Sum the last-contact weights only after bounding the restricted indicator
by a test independent of the contact. -/
private lemma last_mass_le_aux (hw : ∀ ω, 0 ≤ w ω) (hv : ∀ i, 0 ≤ v i)
    (hξ : ∀ i j, 0 ≤ ξ i j) (hξSum : ∀ i, ∑ j, ξ i j = 1)
    (F : ∀ i, Ω → J i → Prop) (f : I → Ω → ℝ)
    (h : ∀ i ω j, (if F i ω j then 1 else 0) ≤ f i ω) :
    unitaryLastMass w v ξ F ≤ ∑ i, v i * ∑ ω, w ω * f i ω := by
  refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hv i)
  calc
    _ ≤ ∑ j, ξ i j * ∑ ω, w ω * f i ω :=
      sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (h i ω j) (hw ω)) (hξ i j)
    _ = _ := by rw [← sum_mul, hξSum, one_mul]

/-- Average the permitted-frame supremum against the original conditional law
at each fixed outside index. -/
private lemma block_average_aux {A : Type} [Fintype A] {T : Finset ℕ}
    {a d C L Q C₁ R₁ : ℝ} {n : ℕ} (B : UnitaryDiscardBlock Ω A w T a d C L Q C₁ R₁ n)
    (f : B.O → A → B.X → ℝ) (g : Ω → ℝ)
    (h : ∀ ω, g ω ≤ unitaryBlockSup (B.regular (B.split ω).1 (B.split ω).2)
      (B.frames (B.split ω).1 (B.split ω).2) (f (B.split ω).1))
    {bound : ℝ} (havg : ∀ o, unitaryBlockAverage (@univ B.W B.finiteBlock)
      (B.block o) (B.regular o) (B.frames o) (f o) ≤ bound) :
    (∑ ω, w ω * g ω) ≤ bound := by
  letI := B.finiteOutside
  letI := B.finiteBlock
  let sup (o : B.O) (u : B.W) := unitaryBlockSup (B.regular o u) (B.frames o u) (f o)
  calc
    _ ≤ ∑ ω, w ω * sup (B.split ω).1 (B.split ω).2 :=
      sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (h ω)
        (by rw [B.weight]; exact mul_nonneg (B.outside_nonneg _) (B.block_nonneg _ _))
    _ = ∑ z : B.O × B.W, B.outside z.1 * (B.block z.1 z.2 * sup z.1 z.2) :=
      Fintype.sum_equiv B.split _ _ fun ω ↦ by rw [B.weight, mul_assoc]
    _ ≤ ∑ o, B.outside o * bound := by
      rw [Fintype.sum_prod_type]
      refine sum_le_sum fun o _ ↦ ?_
      simp only [Prod.fst, Prod.snd, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (havg o) (B.outside_nonneg o)
    _ = bound := by rw [← sum_mul, B.outside_total, one_mul]

private lemma block_hit_aux {A : Type} [Fintype A] {T : Finset ℕ}
    {a d C L Q C₁ R₁ K : ℝ} {n : ℕ} (B : UnitaryDiscardBlock Ω A w T a d C L Q C₁ R₁ n)
    (p : I ≃ ↥T) (hv : ∀ i, 0 ≤ v i) (hvSum : ∑ i, v i = 1)
    (F : ∀ i, Ω → J i → Prop)
    (hmap : ∀ i ω j, F i ω j → B.regular (B.split ω).1 (B.split ω).2 ∧
      B.frame ω ∈ B.frames (B.split ω).1 (B.split ω).2 ∧
      (p i).val ∈ B.hits (B.split ω).1 (B.prefixIndex ω) (B.frame ω))
    (hw : ∀ ω, 0 ≤ w ω) (hξ : ∀ i j, 0 ≤ ξ i j) (hξSum : ∀ i, ∑ j, ξ i j = 1)
    (havg : ∀ o, unitaryBlockAverage (@univ B.W B.finiteBlock)
      (B.block o) (B.regular o) (B.frames o)
      (fun r x ↦ ∑ q ∈ B.hits o r x, if h : q ∈ T then v (p.symm ⟨q, h⟩) else 0) ≤
        K * (L ^ (-(1 : ℝ) / 2) + C₁ * R₁ ^ (-(1 : ℝ) / 2))) :
    unitaryLastMass w v ξ F ≤ K * (L ^ (-(1 : ℝ) / 2) + C₁ * R₁ ^ (-(1 : ℝ) / 2)) := by
  let u (q : ℕ) := if h : q ∈ T then v (p.symm ⟨q, h⟩) else 0
  have hu (q : ℕ) : 0 ≤ u q := by
    unfold u
    split
    · exact hv _
    · exact le_rfl
  have huSum : ∑ q ∈ T, u q = 1 := by
    rw [← sum_coe_sort T]
    exact (Fintype.sum_equiv p v (fun q ↦ u q) (fun i ↦ by simp [u])).symm.trans hvSum
  let f (o : B.O) (r : A) (x : B.X) := ∑ q ∈ B.hits o r x, u q
  let g (i : I) (ω : Ω) : ℝ := if ∃ j, F i ω j then 1 else 0
  refine (last_mass_le_aux hw hv hξ hξSum F g ?_).trans ?_
  · intro i ω j
    by_cases h : F i ω j
    · simp [g, h, show ∃ j, F i ω j from ⟨j, h⟩]
    · rw [if_neg h]
      unfold g
      split <;> norm_num
  simp only [mul_sum, mul_left_comm (v _) (w _)]
  rw [sum_comm]
  simp only [← mul_sum]
  refine block_average_aux B f (fun ω ↦ ∑ i, v i * g i ω) ?_ havg
  intro ω
  let o := (B.split ω).1
  let z := (B.split ω).2
  let S : Set ℝ := {r | r = 0 ∨ B.regular o z ∧ ∃ x ∈ B.frames o z, ∃ a, r = f o a x}
  have hb : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro _ (rfl | ⟨hr, x, hx, a, rfl⟩)
    · exact zero_le_one
    · exact (sum_le_sum_of_subset_of_nonneg (B.subset o z hr x hx a)
        fun q _ _ ↦ hu q).trans_eq huSum
  by_cases hF : ∃ i j, F i ω j
  · obtain ⟨i, j, hj⟩ := hF
    obtain ⟨hr, hx, _⟩ := hmap i ω j hj
    have hs : f o (B.prefixIndex ω) (B.frame ω) ∈ S :=
      Or.inr ⟨hr, B.frame ω, hx, B.prefixIndex ω, rfl⟩
    refine le_trans ?_ (le_csSup hb hs)
    let H := B.hits o (B.prefixIndex ω) (B.frame ω)
    have hsub := B.subset o z hr _ hx (B.prefixIndex ω)
    calc
      _ ≤ ∑ i, v i * if (p i).val ∈ H then 1 else 0 := by
        refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hv i)
        unfold g
        split
        · rename_i h
          obtain ⟨j, hj⟩ := h
          rw [if_pos (hmap i ω j hj).2.2]
        · split <;> norm_num
      _ = ∑ q ∈ T, u q * if q ∈ H then 1 else 0 := by
        rw [← sum_coe_sort T]
        exact Fintype.sum_equiv p _ _ fun i ↦ by simp [u]
      _ = f o (B.prefixIndex ω) (B.frame ω) := by
        simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
        rw [filter_mem_eq_inter, inter_eq_right.mpr hsub]
  · have hn (i : I) : ¬ ∃ j, F i ω j := fun h ↦ hF ⟨i, h⟩
    simp only [g, if_neg (hn _), mul_zero, sum_const_zero]
    exact le_csSup hb (Or.inl rfl)

private lemma joint_union_aux {m : ℕ} (hw : ∀ ω, 0 ≤ w ω) (hv : ∀ i, 0 ≤ v i)
    (hξ : ∀ i j, 0 ≤ ξ i j) (F : ∀ i, Ω → J i → Prop)
    (small : Fin m → I → Ω → Prop) (hit : Fin m → ∀ i, Ω → J i → Prop)
    {d : ℝ} {c : Fin m → ℝ}
    (hsmall : ∀ b, unitaryLastMass w v ξ (fun i ω _ ↦ small b i ω) ≤ d)
    (hblock : ∀ b, unitaryLastMass w v ξ (hit b) ≤ c b)
    (hcover : ∀ i ω j, F i ω j → ∃ b, small b i ω ∨ hit b i ω j) :
    unitaryLastMass w v ξ F ≤ (∑ _b : Fin m, d) + ∑ b, c b := by
  let s (b : Fin m) (i : I) (ω : Ω) : ℝ := if small b i ω then 1 else 0
  let r (b : Fin m) (i : I) (ω : Ω) (j : J i) : ℝ := if hit b i ω j then 1 else 0
  have hpoint (i ω j) :
      (if F i ω j then 1 else 0) ≤ ∑ b, (s b i ω + r b i ω j) := by
    have hs (b : Fin m) : 0 ≤ s b i ω := by unfold s; split <;> norm_num
    have hr (b : Fin m) : 0 ≤ r b i ω j := by unfold r; split <;> norm_num
    split
    · rename_i h
      obtain ⟨b, hb⟩ := hcover i ω j h
      refine le_trans ?_ (single_le_sum (f := fun b ↦ s b i ω + r b i ω j)
        (fun b _ ↦ add_nonneg (hs b) (hr b)) (mem_univ b))
      rcases hb with hl | ho
      · exact le_add_of_le_of_nonneg (by simp [s, hl]) (hr b)
      · exact le_add_of_nonneg_of_le (hs b) (by simp [r, ho])
    · exact sum_nonneg fun b _ ↦ add_nonneg (hs b) (hr b)
  unfold unitaryLastMass unitaryLastAverage
  refine (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (sum_le_sum fun ω _ ↦
      mul_le_mul_of_nonneg_left (hpoint i ω j) (hw ω)) (hξ i j)) (hv i)).trans ?_
  refine le_trans (le_of_eq ?_) (add_le_add (sum_le_sum fun b _ ↦ hsmall b)
    (sum_le_sum fun b _ ↦ hblock b))
  simp only [unitaryLastMass, unitaryLastAverage, s, r, mul_add, sum_add_distrib, mul_sum]
  simp_rw [sum_comm (s := (univ : Finset Ω)) (t := (univ : Finset (Fin m)))]
  simp_rw [sum_comm (t := (univ : Finset (Fin m)))]

end LastContact

/-- The joint discard in §32 under the unrestricted (LC) law. Each permitted
frame has one encoded prefix index for every eligible prime. The hit sets
compare the reduced residues with cutoffs computed on the full `P b` fibers.
Only the local alphabet `A b` enters the degree sum at fixed outside data.
The encoding on reachable prefixes and the geometric budget on the entire
local alphabet, including any unused labels, are inputs. -/
theorem unitary_joint_discard {a d c C : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ {Q : ℝ} {T : Finset ℕ}, 1 < Q →
      (∀ p ∈ T, p.Prime ∧ Q ≤ (p : ℝ) ∧ (p : ℝ) < 2 * Q) →
      c * L ^ (-(1 : ℝ) / 4) * (Q / log Q) ≤ (T.card : ℝ) →
      ∀ {m n : ℕ} {Ω I : Type} [Fintype Ω] [Fintype I] {R G H J : I → Type}
        {P A : Fin m → Type} [∀ b, Fintype (A b)] [∀ i, DecidableEq (R i)]
        [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)] [∀ i, Fintype (H i)]
        [∀ i, DecidableEq (H i)] [∀ i, Fintype (J i)]
        (p : I ≃ ↥T) (q : I → ℝ) (red : ∀ i, G i → H i)
        (w : Ω → ℝ) (v : I → ℝ) (ξ : ∀ i, J i → ℝ)
        (record : ∀ i, Ω → R i) (residue : ∀ i, Ω → Fin m → G i)
        (project : ∀ i b, R i → P b) (F : ∀ i, Ω → J i → Prop)
        (δ δ' K : ℝ) (C₁ R₁ : Fin m → ℝ)
        (B : ∀ b, UnitaryDiscardBlock Ω (A b) w T a d C L Q (C₁ b) (R₁ b) n)
        (encode : ∀ b, (B b).O → P b → A b),
        0 < δ' → 0 ≤ K → (∀ i, q i = ((p i).val : ℝ)) →
        (∀ ω, 0 ≤ w ω) → (∑ ω, w ω) = 1 →
        (∀ i, 0 ≤ v i) → (∑ i, v i) = 1 → (∀ i, v i ≤ K / (T.card : ℝ)) →
        (∀ i j, 0 ≤ ξ i j) → (∀ i, ∑ j, ξ i j = 1) →
        (∀ b o, Set.InjOn (encode b o)
          {r | ∃ i ω, ((B b).split ω).1 = o ∧ project i b (record i ω) = r}) →
        (∀ b i ω, encode b ((B b).split ω).1 (project i b (record i ω)) =
          (B b).prefixIndex ω) →
        (∀ b i ω j, F i ω j → (B b).regular ((B b).split ω).1 ((B b).split ω).2 ∧
          (B b).frame ω ∈ (B b).frames ((B b).split ω).1 ((B b).split ω).2) →
        (∀ b i ω, (B b).regular ((B b).split ω).1 ((B b).split ω).2 →
          (B b).frame ω ∈ (B b).frames ((B b).split ω).1 ((B b).split ω).2 →
          ((p i).val ∈ (B b).hits ((B b).split ω).1
            (encode b ((B b).split ω).1 (project i b (record i ω)))
            ((B b).frame ω) ↔
            red i (residue i ω b) ∈ unitaryResidueOmega n δ (q i) (red i)
              (unitaryResidueMu w (record i) (residue i) (project i) (record i ω) b))) →
        unitaryLastMass w v ξ (fun i ω j ↦ F i ω j ∧ ¬unitaryResidueRetained w (record i)
          (residue i) (project i) (red i) n δ δ' (q i) ω) ≤
          (m : ℝ) * Q ^ (-δ') +
            ∑ b, K * (L ^ (-(1 : ℝ) / 2) + C₁ b * R₁ b ^ (-(1 : ℝ) / 2)) := by
  filter_upwards [unitary_block_escape (d := d) (C := C) ha hc] with L hescape
  intro Q T hQ hT hcount m n Ω I _ _ R G H J P A _ _ _ _ _ _ _ p q red w v ξ record
    residue project F δ δ' K C₁ R₁ B encode hδ' hK hq hw hwSum hv hvSum hcap hξ hξSum
    _hinj hprefix hframe hhit
  let small (b : Fin m) (i : I) (ω : Ω) :=
    unitaryResidueSmall w (record i) (residue i) (project i) (red i) n δ δ' (q i) b ω
  let hit (b : Fin m) (i : I) (ω : Ω) (j : J i) :=
    F i ω j ∧ red i (residue i ω b) ∈ unitaryResidueOmega n δ (q i) (red i)
      (unitaryResidueMu w (record i) (residue i) (project i) (record i ω) b)
  have hsmall (b : Fin m) :
      unitaryLastMass w v ξ (fun i ω _ ↦ small b i ω) ≤ Q ^ (-δ') := by
    refine (last_mass_le_aux hw hv hξ hξSum (fun i ω _ ↦ small b i ω)
      (fun i ω ↦ if small b i ω then 1 else 0) (fun _ _ _ ↦ le_rfl)).trans ?_
    calc
      _ ≤ ∑ i, v i * Q ^ (-δ') := by
        refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hv i)
        exact unitary_residue_small_mass w hw hwSum (record i) (residue i) (project i) (red i)
          n δ hδ' (zero_lt_one.trans hQ) ((hT _ (p i).property).2.1.trans_eq (hq i).symm) b
      _ = _ := by rw [← sum_mul, hvSum, one_mul]
  have hblock (b : Fin m) : unitaryLastMass w v ξ (hit b) ≤
      K * (L ^ (-(1 : ℝ) / 2) + C₁ b * R₁ b ^ (-(1 : ℝ) / 2)) := by
    let D := B b
    letI := D.finiteOutside
    letI := D.finiteBlock
    letI := D.finiteCoeff
    letI := D.addGroup
    letI := D.finiteEval
    letI := D.zeroValue
    refine block_hit_aux D p hv hvSum (hit b) ?_ hw hξ hξSum ?_
    · intro i ω j hj
      obtain ⟨hr, hx⟩ := hframe b i ω j hj.1
      exact ⟨hr, hx, (hprefix b i ω) ▸ (hhit b i ω hr hx).mpr hj.2⟩
    · intro o
      obtain ⟨_, _, _, _, havg⟩ := hescape hQ hT hcount univ (D.block o) (D.regular o)
        (D.frames o) (D.eval o) (D.value o) D.norm (D.sectionOf o) (D.hits o) D.proper D.degree
        (fun u _ ↦ D.block_nonneg o u) (D.block_total o) (D.whole o) (D.box o) D.list D.zero_norm
        (D.section_mem o) (fun u _ ↦ D.subset o u) (D.family o)
        (fun r z hz hb he u _ ↦ D.geometry o r z hz hb he u)
      let u (q : ℕ) := if h : q ∈ T then v (p.symm ⟨q, h⟩) else 0
      refine havg hK u (fun q h ↦ by simpa [u, h] using hv (p.symm ⟨q, h⟩)) ?_
        (fun q h ↦ by simpa [u, h] using hcap (p.symm ⟨q, h⟩))
      rw [← sum_coe_sort T]
      exact (Fintype.sum_equiv p v (fun q ↦ u q) (fun i ↦ by simp [u])).symm.trans hvSum
  have hm : ∑ _b : Fin m, Q ^ (-δ') = (m : ℝ) * Q ^ (-δ') := by simp
  rw [← hm]
  refine joint_union_aux hw hv hξ _ small hit hsmall hblock ?_
  intro i ω j h
  obtain ⟨b, hb⟩ := not_forall.mp h.2
  by_cases ho : red i (residue i ω b) ∈ unitaryResidueOmega n δ (q i) (red i)
      (unitaryResidueMu w (record i) (residue i) (project i) (record i ω) b)
  · exact ⟨b, Or.inr ⟨h.1, ho⟩⟩
  exact ⟨b, Or.inl ⟨ho, lt_of_not_ge fun hm ↦ hb ⟨ho, hm⟩⟩⟩

end Manin
