import Manin.UnitaryWholeBlockInduction
import Manin.UnitaryWholePoleFiber
import Manin.UnitaryWholeWedgeTransport

/-! Provisional A164. arXiv:2612.37749v1, §28, lines 6591–6633 and 6653–6693.
For each chosen label, remove its slot and test the original law on the
remaining record and the removed draw. The unequal translates give children
for the dimension induction. On equal translates, a positive pole is tested
on a single transported line per reduction class.

For the geometric application take G to be the geometric points, K the
rational good-place subgroup and the adjoint space and wedge line extended
to the geometric field. The stabilizer tests then compare geometric
translates. The integral representative and pole data require descent to
the number field. -/

namespace Manin

open Finset Real Module
open scoped Classical

variable {W I P Z G H : Type} [Group G] [Group H] {K : Subgroup G}

/-- A split of the original tail and a fixed rule for the residual frame.
The insertion list and the Bézout cover precede the choice of any draw. -/
structure UnitaryWholeBlockSlot (W P Z : Type) {G : Type} [Group G] (K : Subgroup G) where
  residual : UnitaryWholeTranslateLaw Z
  slot : Z → UnitaryWholeTranslateLaw (ℕ × P)
  split : W → Z × (ℕ × P)
  frame : Z → G
  list : Finset K
  components : Finset (Set G)
  scale : ℝ

namespace UnitaryWholeBlockSlot

variable (s : UnitaryWholeBlockSlot W P Z K) (b : UnitaryWholeBlockData W I (ℕ × P) G)
  (l : ℕ) (past : ℕ → I → Option (ℕ × P)) (V : Set G)

/-- A permitted full witness at the specified residual record and draw.
The insertion is the right factor after the prescribed residual frame. -/
def permits (z : Z) (y : ℕ × P) (h : K) : Prop :=
  ∃ e ∈ (b.layer l).records, ∃ w ∈ (b.tail (l + 1)).records,
    s.split (b.join l e w) = (z, y) ∧ b.regular l past (b.join l e w) ∧
    s.frame z * h ∈ b.frames l past (b.join l e w) ∧ V (b.relative b.base (s.frame z * h))

/-- The removed draw may vary while all residual data stay fixed. -/
def insertion (z : Z) (h : K) : Prop :=
  ∃ y, s.permits b l past V z y h

variable (i : I) (irreducible : Set G → Prop) (dim degree : Set G → ℕ) (A D : ℕ)

/-- The split retains the selected draw. The residual rule is available for
every full witness, and the fixed list includes every permitted insertion. -/
structure Geometry : Prop where
  product : UnitaryWholePoleFactorization (b.tail l) s.residual s.slot s.split
  draw : ∀ e ∈ (b.layer l).records, ∀ w ∈ (b.tail (l + 1)).records,
    (s.split (b.join l e w)).2 = e i
  frame : ∀ e ∈ (b.layer l).records, ∀ w ∈ (b.tail (l + 1)).records,
    b.regular l past (b.join l e w) → ∀ y ∈ b.frames l past (b.join l e w),
    let z := (s.split (b.join l e w)).1
    let p := unitaryWholeBlockPast past l e i
    b.regular (l + 1) p w ∧ s.frame z ∈ b.frames (l + 1) p w ∧
      ∃ h : K, y = s.frame z * h
  listed : ∀ z h, s.insertion b l past V z h → h ∈ s.list
  cover : UnitaryWholeTranslateCover b.relative V s.list s.components
    irreducible dim degree (b.cap l) A D

variable {s b l past V i irreducible dim degree A D}

theorem _root_.Manin.UnitaryWholeBlockSlot.Geometry.child
    (g : s.Geometry b l past V i irreducible dim degree A D)
    (hmul : ∀ x a c, b.relative (b.relative x a) c = b.relative x (a * c))
    {e : I → ℕ × P} (he : e ∈ (b.layer l).records)
    {w : W} (hw : w ∈ (b.tail (l + 1)).records)
    (hr : b.regular l past (b.join l e w)) {y : G} (hy : y ∈ b.frames l past (b.join l e w))
    (hex : UnitaryWholeTranslateException b.relative V
      (s.insertion b l past V (s.split (b.join l e w)).1)) :
    ∃ U ∈ s.components, UnitaryWholeBlockHit b (l + 1) (unitaryWholeBlockPast past l e i) U w := by
  obtain ⟨h₀, h, ⟨_, hi₀⟩, ⟨_, hi⟩, hne⟩ := hex
  have hm := g.cover.2.2.2 h₀ (g.listed _ _ ⟨_, hi₀⟩) h (g.listed _ _ ⟨_, hi⟩) hne
  let r := s.frame (s.split (b.join l e w)).1
  have hx : b.relative b.base r ∈
      unitaryWholeTranslate b.relative V h₀ ∩ unitaryWholeTranslate b.relative V h := by
    change V (b.relative (b.relative b.base r) h₀) ∧ V (b.relative (b.relative b.base r) h)
    rw [hmul, hmul]
    obtain ⟨_, _, _, _, _, _, _, hv₀⟩ := hi₀
    obtain ⟨_, _, _, _, _, _, _, hv⟩ := hi
    exact ⟨hv₀, hv⟩
  by_cases hz : dim V = 0
  · rw [hm.1 hz] at hx
    exact hx.elim
  obtain ⟨U, hU, hu⟩ := hm.2 hz _ hx
  obtain ⟨hreg, hf, _⟩ := g.frame e he w hw hr y hy
  exact ⟨U, hU, hreg, r, hf, hu⟩

variable (s b l past V) (red : K →* H) {M : Type} (line : G → M) (pole : M → ℤ)

/-- A class is active if some permitted insertion has a positive pole. -/
def active (z : Z) (c : H) : Prop :=
  ∃ h, s.insertion b l past V z h ∧ red h = c ∧ 0 < pole (line (s.frame z * h))

/-- Select a representative from the residual record alone. -/
noncomputable def representative (z : Z) (c : H) : K :=
  if h : s.active b l past V red line pole z c then h.choose else 1

/-- The class event is defined from full witnesses. Only insertions with the
same transported line as the representative are charged to this test. -/
def classWitness (z : Z) (h₀ : K) (p : ℕ) (x : P) : Prop :=
  ∃ h, s.permits b l past V z (p, x) h ∧ red h = red h₀ ∧
    line (s.frame z * h) = line (s.frame z * h₀)

/-- Local inputs for the transported line at a fixed representative.
The comparison of scalar orders and cleared norms is required for each
compatible full witness, and contact is measured on the entire coset space. -/
structure PoleData (B C K₀ : ℝ) where
  test : Z → K → UnitaryWholePoleSlot P
  law : ∀ z ∈ s.residual.records, ∀ h₀, s.insertion b l past V z h₀ →
    0 < pole (line (s.frame z * h₀)) → UnitaryWholePoleSameLaw (s.slot z) (test z h₀)
  order : ∀ z ∈ s.residual.records, ∀ h₀, s.insertion b l past V z h₀ →
    0 < pole (line (s.frame z * h₀)) → (test z h₀).order = pole (line (s.frame z * h₀))
  localData : ∀ z ∈ s.residual.records, ∀ h₀, s.insertion b l past V z h₀ →
    0 < pole (line (s.frame z * h₀)) →
    let S := test z h₀
    (∀ p ∈ S.primes, p.Prime ∧ s.scale ≤ (p : ℝ) ∧ (p : ℝ) < 2 * s.scale) ∧
    (∀ p ∈ S.primes, S.weight p ≤ s.scale ^ (-(7 : ℝ) / 8)) ∧
    S.exceptional ≠ 0 ∧ log |(S.exceptional : ℝ)| ≤ C * log B ∧
    (∀ p ∈ S.primes, ∀ x ∈ S.cosets p, ∀ h, s.permits b l past V z (p, x) h →
      red h = red h₀ → line (s.frame z * h) = line (s.frame z * h₀) →
      ∃ a D : ℤ, 0 ≤ a + S.minimum p x ∧ (1 ≤ a → (p : ℤ) ∣ D) ∧
        D ≠ 0 ∧ |D| < (p : ℤ)) ∧
    ∀ p ∈ S.primes, ¬(p : ℤ) ∣ S.exceptional →
      (∑ x ∈ (S.cosets p).filter (fun x ↦ -S.order < S.minimum p x), S.contact p x) ≤
        K₀ / (p : ℝ)

variable {B C K₀ : ℝ} (d : s.PoleData b l past V red line pole B C K₀)

noncomputable def classTest (z : Z) (c : H) : UnitaryWholePoleSlot P :=
  let h₀ := s.representative b l past V red line pole z c
  { d.test z h₀ with witness := s.classWitness b l past V red line z h₀ }

variable [Fintype H]

noncomputable def classes (z : Z) : Finset H :=
  univ.filter (s.active b l past V red line pole z)

variable {s b l past V red line pole}

private theorem representative_spec {z : Z} {c : H}
    (hc : c ∈ s.classes b l past V red line pole z) :
    let h₀ := s.representative b l past V red line pole z c
    s.insertion b l past V z h₀ ∧ red h₀ = c ∧ 0 < pole (line (s.frame z * h₀)) := by
  have ha := (mem_filter.mp hc).2
  simp only [representative, dif_pos ha]
  exact ha.choose_spec

theorem _root_.Manin.UnitaryWholeBlockSlot.pole_mass
    (d : s.PoleData b l past V red line pole B C K₀)
    (hstar : 2 ≤ b.scale l) (hscale : b.scale l ≤ s.scale)
    (hB : log B ≤ b.scale l ^ (1 / 8 : ℝ)) (hC : 0 ≤ C) (hK : 0 ≤ K₀)
    (hprod : UnitaryWholePoleFactorization (b.tail l) s.residual s.slot s.split) :
    unitaryWholeTranslateMass (b.tail l) (unitaryWholePoleFiberEvent s.split
      (s.classes b l past V red line pole) (s.classTest b l past V red line pole d)) ≤
      Fintype.card H * (C / log 2 + 2 * K₀) * b.scale l ^ (-(3 : ℝ) / 4) := by
  apply unitary_whole_pole_fiber _ _ _ _ _ _ hstar hscale hB hC hK hprod
  · exact fun z _ ↦ Nat.cast_le.mpr (card_le_univ _)
  · intro z hz c hc
    obtain ⟨hi, _, hp⟩ := representative_spec hc
    exact d.law z hz _ hi hp
  · intro z hz c hc
    obtain ⟨hi, _, hp⟩ := representative_spec hc
    obtain ⟨ht, hw, hn, hl, ha, hcontact⟩ := d.localData z hz _ hi hp
    refine ⟨ht, hw, (d.order z hz _ hi hp).symm ▸ hp, hn, hl, ?_, hcontact⟩
    rintro p hp' x hx ⟨h, hh, hr, he⟩
    exact ha p hp' x hx h hh hr he

theorem _root_.Manin.UnitaryWholeBlockSlot.Geometry.class_or_child
    (g : s.Geometry b l past V i irreducible dim degree A D)
    (d : s.PoleData b l past V red line pole B C K₀)
    (hone : ∀ x, b.relative x 1 = x)
    (hmul : ∀ x a c, b.relative (b.relative x a) c = b.relative x (a * c))
    (hline : ∀ h₀ ∈ s.list, ∀ h ∈ s.list,
      (∀ x, V (b.relative x (↑(h₀⁻¹ * h) : G)) ↔ V x) → h₀⁻¹ * h ∈ red.ker →
      ∀ r, line (r * h) = line (r * h₀))
    {e : I → ℕ × P} (he : e ∈ (b.layer l).records)
    {w : W} (hw : w ∈ (b.tail (l + 1)).records)
    (hr : b.regular l past (b.join l e w)) {y : G} (hy : y ∈ b.frames l past (b.join l e w))
    (hv : V (b.relative b.base y)) (hp : 0 < pole (line y)) :
    unitaryWholePoleFiberEvent s.split (s.classes b l past V red line pole)
      (s.classTest b l past V red line pole d) (b.join l e w) ∨
    ∃ U ∈ s.components, UnitaryWholeBlockHit b (l + 1) (unitaryWholeBlockPast past l e i) U w := by
  let z := (s.split (b.join l e w)).1
  by_cases hex : UnitaryWholeTranslateException b.relative V (s.insertion b l past V z)
  · exact Or.inr (g.child hmul he hw hr hy hex)
  obtain ⟨_, _, h, rfl⟩ := g.frame e he w hw hr y hy
  have hh : s.permits b l past V z (s.split (b.join l e w)).2 h :=
    ⟨e, he, w, hw, rfl, hr, hy, hv⟩
  have hi : s.insertion b l past V z h := ⟨_, hh⟩
  have hc : red h ∈ s.classes b l past V red line pole z :=
    mem_filter.mpr ⟨mem_univ _, h, hi, rfl, hp⟩
  obtain ⟨hi₀, hr₀, _⟩ := representative_spec hc
  have hratio := unitary_whole_translate_off_exception b.relative hone hmul V red
    (s.insertion b l past V z) hex _ h hi₀ hi
  exact Or.inl ⟨_, hc, h, hh, hr₀.symm, hline _ (g.listed _ _ hi₀)
    h (g.listed _ _ hi) hratio.1 (hratio.2 hr₀) _⟩

end UnitaryWholeBlockSlot

private theorem block_slot_union {J : Finset I} (law : UnitaryWholeTranslateLaw W)
    (event : I → W → Prop) :
    unitaryWholeTranslateMass law (fun w ↦ ∃ i ∈ J, event i w) ≤
      ∑ i ∈ J, unitaryWholeTranslateMass law (event i) := by
  unfold unitaryWholeTranslateMass
  rw [sum_comm (s := J)]
  refine sum_le_sum fun w hw ↦ ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (law.nonneg w hw)
  have hn (i) (_ : i ∈ J) : 0 ≤ (if event i w then (1 : ℝ) else 0) := by split <;> simp
  split
  · rename_i he
    obtain ⟨i, hi, hw'⟩ := he
    have hle := single_le_sum hn hi
    rw [if_pos hw'] at hle
    exact hle
  · exact sum_nonneg hn

variable {F M : Type} [Field F] [AddCommGroup M] [Module F M] [Fintype H]

/-- At a fixed history, the line and labels are chosen together. The action
on the line is the inverse full frame, with the same line for all labels. -/
def UnitaryWholeBlockLineInputs (b : UnitaryWholeBlockData W I (ℕ × P) G)
    (irreducible : Set G → Prop) (dim degree : Set G → ℕ) (red : K →* H)
    (Ad : G →* (End F M)ˣ) (A D E N : ℕ) (B C K₀ : ℝ) (l : ℕ)
    (past : ℕ → I → Option (ℕ × P)) (V : Set G) : Prop :=
  ∃ (t : ℕ) (L : Submodule F (⋀[F]^t (End F M))) (J : Finset I)
    (s : I → UnitaryWholeBlockSlot W P Z K)
    (pole : I → Submodule F (⋀[F]^t (End F M)) → ℤ),
    let line := fun y : G ↦ L.map (unitaryWholeWedgeRight Ad t y⁻¹)
    finrank F L = 1 ∧ (∃ g, L.map (unitaryWholeWedgeRight Ad t g) ≠ L) ∧
    J.card ≤ N ∧ (N : ℝ) ≤ b.cap l ^ E ∧
    (∀ y : G, ∃ i ∈ J, 0 < pole i (line y)) ∧
    ∀ i ∈ J, (s i).Geometry b l past V i irreducible dim degree A D ∧
      b.scale l ≤ (s i).scale ∧
      (∀ h₀ ∈ (s i).list, ∀ h ∈ (s i).list,
        (∀ x, V (b.relative x (↑(h₀⁻¹ * h) : G)) ↔ V x) → h₀⁻¹ * h ∈ red.ker →
        L.map (unitaryWholeWedgeRight Ad t (↑(h₀⁻¹ * h) : G)⁻¹) = L) ∧
      Nonempty ((s i).PoleData b l past V red line (pole i) B C K₀)

open UnitaryWholeBlockSlot

/-- Assemble the original-law pole event and the tagged Bézout components.
The exponent E absorbs the bounded number of selected labels. -/
theorem unitary_whole_block_step (b : UnitaryWholeBlockData W I (ℕ × P) G)
    (irreducible : Set G → Prop) (dim degree : Set G → ℕ) (red : K →* H)
    (Ad : G →* (End F M)ˣ) (A D E N : ℕ) (B C K₀ : ℝ)
    (hone : ∀ x, b.relative x 1 = x)
    (hmul : ∀ x a c, b.relative (b.relative x a) c = b.relative x (a * c))
    (hstar : ∀ l < b.layers, 2 ≤ b.scale l)
    (hcap' : ∀ l < b.layers, 0 ≤ b.cap l)
    (hB : ∀ l < b.layers, log B ≤ b.scale l ^ (1 / 8 : ℝ))
    (hC : 0 ≤ C) (hK : 0 ≤ K₀)
    (hdata : ∀ l past V, l + dim V < b.layers → irreducible V → (degree V : ℝ) ≤ b.scale l →
      UnitaryWholeBlockLineInputs (Z := Z) b irreducible dim degree red Ad A D E N B C K₀
        l past V) :
    UnitaryWholeBlockStep b irreducible dim degree (E + D)
      (N * (Fintype.card H * (C / log 2 + 2 * K₀))) := by
  intro l past V hl hV hdeg
  have hl' : l < b.layers := by omega
  obtain ⟨t, L, J, s, pole, _, _, hcard, hcap, hpos, hslot⟩ := hdata l past V hl hV hdeg
  let line := fun y : G ↦ L.map (unitaryWholeWedgeRight Ad t y⁻¹)
  let d := fun i hi ↦ Classical.choice (hslot i hi).2.2.2
  let event := fun i w ↦ ∃ hi : i ∈ J,
    unitaryWholePoleFiberEvent (s i).split ((s i).classes b l past V red line (pole i))
      ((s i).classTest b l past V red line (pole i) (d i hi)) w
  let tagged : I → Finset (I × (G → Prop)) := fun i ↦ (s i).components.image (Prod.mk i)
  refine ⟨fun w ↦ ∃ i ∈ J, event i w, J.biUnion tagged, ?_, ?_, ?_, ?_⟩
  · refine (block_slot_union _ event).trans ?_
    let cost := (Fintype.card H : ℝ) * (C / log 2 + 2 * K₀) * b.scale l ^ (-(3 : ℝ) / 4)
    calc
      _ ≤ ∑ _i ∈ J, cost := by
        refine sum_le_sum fun i hi ↦ ?_
        obtain ⟨g, hs, _, _⟩ := hslot i hi
        have hd := pole_mass (d i hi) (hstar l hl') hs (hB l hl') hC hK g.product
        have heq : event i = unitaryWholePoleFiberEvent (s i).split
            ((s i).classes b l past V red line (pole i))
            ((s i).classTest b l past V red line (pole i) (d i hi)) := by
          funext w
          exact propext ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨hi, hw⟩⟩
        rw [heq]
        exact hd
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_assoc (N : ℝ)]
        have hp := log_pos (show (1 : ℝ) < 2 by norm_num)
        have hr := hstar l hl'
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by unfold cost; positivity)

  · intro j hj
    obtain ⟨i, hi, hj⟩ := mem_biUnion.mp hj
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hj
    exact (hslot i hi).1.cover.2.1 U hU
  · have hd : (J : Set I).PairwiseDisjoint tagged := by
      intro i _ j _ hij
      change Disjoint (tagged i) (tagged j)
      rw [disjoint_left]
      intro x hx hy
      obtain ⟨U, _, rfl⟩ := mem_image.mp hx
      obtain ⟨T, _, he⟩ := mem_image.mp hy
      exact hij (congrArg Prod.fst he.symm)
    rw [sum_biUnion hd, pow_add]
    calc
      _ ≤ ∑ _i ∈ J, b.cap l ^ D := by
        refine sum_le_sum fun i hi ↦ ?_
        let f := fun j : I × (G → Prop) ↦ (degree j.2 : ℝ)
        have hinj : Set.InjOn (Prod.mk i : Set G → I × (G → Prop)) (s i).components :=
          fun _ _ _ _ he ↦ congrArg Prod.snd he
        exact (sum_image (f := f) hinj).le.trans (hslot i hi).1.cover.2.2.1
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hcard).trans hcap)
          (pow_nonneg (hcap' l hl') _)
  · intro e he w hw hit
    obtain ⟨hr, y, hy, hv⟩ := hit
    obtain ⟨i, hi, hp⟩ := hpos y
    obtain ⟨g, _, hratio, _⟩ := hslot i hi
    have hline (h₀) (h₀L : h₀ ∈ (s i).list) (h) (hL : h ∈ (s i).list)
        (hv' : ∀ x, V (b.relative x (↑(h₀⁻¹ * h) : G)) ↔ V x)
        (hker : h₀⁻¹ * h ∈ red.ker) (r : G) : line (r * h) = line (r * h₀) := by
      have heq := hratio h₀ h₀L h hL hv' hker
      rw [Subgroup.coe_mul, Subgroup.coe_inv] at heq
      have ht := unitary_whole_wedge_residual Ad L r h₀ h heq
      unfold line
      rw [mul_inv_rev r (h₀ : G), unitary_whole_wedge_right_mul, Submodule.map_comp]
      exact ht
    rcases g.class_or_child (d i hi) hone hmul hline he hw hr hy hv hp with h | ⟨U, hU, h⟩
    · exact Or.inl ⟨i, hi, hi, h⟩
    · exact Or.inr ⟨(i, U), mem_biUnion.mpr ⟨i, hi, mem_image.mpr ⟨U, hU, rfl⟩⟩, h⟩

end Manin
