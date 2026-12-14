import QuadraticTwists.CommonPeriod
import QuadraticTwists.Cost
import Mathlib.NumberTheory.ArithmeticFunction

/-! # The Möbius decomposition and grouped lattice weights of §§8–9 -/
noncomputable section
namespace QuadraticTwists.MobiusBox
open Finset Real Arithmetic.TraceError
open scoped Classical ArithmeticFunction

abbrev Pair := ℕ × ℕ
abbrev Row := Pair × Pair × ℕ

def size (p : Pair) := p.1*p.2

def domain (q N : ℕ) : Finset Row :=
  let J := Icc 1 (q^2*N)
  ((J ×ˢ J) ×ˢ (J ×ˢ J) ×ˢ Icc 1 N).filter fun r =>
    size r.1 + size r.2.1 = q^2*r.2.2

def free (q : ℕ) (r : Row) := r.2.1.1.Coprime q
def primitive (r : Row) := r.1.2.Coprime r.2.1.1
def common (r : Row) := r.1.2.gcd r.2.1.1
def up (e : ℕ) (r : Row) : Row :=
  ((r.1.1, e*r.1.2), (e*r.2.1.1,r.2.1.2),e*r.2.2)
def down (e : ℕ) (r : Row) : Row :=
  ((r.1.1, r.1.2/e), (r.2.1.1/e,r.2.1.2),r.2.2/e)

def mu (n : ℕ) : ℂ := (ArithmeticFunction.moebius n : ℤ)

variable {q N e n g : ℕ} {r : Row} {p : Pair}

theorem mu_bound (n : ℕ) : ‖mu n‖ ≤ 1 := by
  rw [mu,Complex.norm_intCast]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

theorem inversion (n : ℕ) : ∑ e ∈ n.divisors, mu e = if n = 1 then (1:ℂ) else 0 := by
  have h : ∑ e ∈ n.divisors, ArithmeticFunction.moebius e = if n = 1 then 1 else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  simp only [mu,← Int.cast_sum,h]
  split <;> simp

theorem pair_interval {X : ℕ} (hp : 0 < size p) (h : size p ≤ X) :
    p ∈ Icc 1 X ×ˢ Icc 1 X := by
  have ha := Nat.pos_of_mul_pos_right hp
  have hb := Nat.pos_of_mul_pos_left hp
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨ha,(Nat.le_mul_of_pos_right _ hb).trans h⟩,
    mem_Icc.mpr ⟨hb,(Nat.le_mul_of_pos_left _ ha).trans h⟩⟩

theorem mem_domain : r ∈ domain q N ↔
    0 < size r.1 ∧ 0 < size r.2.1 ∧ 0 < r.2.2 ∧ r.2.2 ≤ N ∧
      size r.1 + size r.2.1 = q^2*r.2.2 := by
  constructor
  · simp only [domain,mem_filter,mem_product,mem_Icc]
    rintro ⟨⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅,h₆⟩,h⟩
    exact ⟨Nat.mul_pos h₁.1 h₂.1,Nat.mul_pos h₃.1 h₄.1,h₅,h₆,h⟩
  · rintro ⟨ha,hb,hv,hn,h⟩
    have hl := h.trans_le (Nat.mul_le_mul_left _ hn)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨pair_interval ha (by omega),
      mem_product.mpr ⟨pair_interval hb (by omega),mem_Icc.mpr ⟨hv,hn⟩⟩⟩,h⟩

theorem common_pos (hr : r ∈ domain q N) : 0 < common r :=
  Nat.gcd_pos_of_pos_left _ (Nat.pos_of_mul_pos_left (mem_domain.mp hr).1)

theorem divide (hr : r ∈ domain q N) (f : free q r) (hd : e ∈ (common r).divisors) :
    e ∣ r.2.2 := by
  obtain ⟨hb,hc⟩ := Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp hd).1
  have hq : e.Coprime q := Nat.Coprime.of_dvd_left hc f
  apply (hq.pow_right 2).dvd_of_dvd_mul_left
  rw [← (mem_domain.mp hr).2.2.2.2]
  exact dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left hc _)

theorem bounded (hr : r ∈ domain q N) (f : free q r) :
    (common r).divisors ⊆ Icc 1 N := by
  intro e he
  have h := mem_domain.mp hr
  exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors he,
    (Nat.le_of_dvd h.2.2.1 (divide hr f he)).trans h.2.2.2.1⟩

theorem down_up (he : 0 < e) (r : Row) : down e (up e r) = r := by
  simp [down,up,Nat.mul_div_cancel_left _ he]

theorem up_down (hr : r ∈ domain q N) (f : free q r) (hd : e ∈ (common r).divisors) :
    up e (down e r) = r := by
  obtain ⟨hb,hc⟩ := Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp hd).1
  simp [up,down,Nat.mul_div_cancel' hb,Nat.mul_div_cancel' hc,Nat.mul_div_cancel' (divide hr f hd)]

theorem membership (he : 0 < e) : up e r ∈ domain q N ↔ r ∈ domain q (N/e) := by
  rw [mem_domain,mem_domain]
  dsimp only [up,size]
  rw [show r.1.1*(e*r.1.2) = e*(r.1.1*r.1.2) by ring,
      mul_assoc e r.2.1.1,← mul_add,mul_left_comm (q^2) e, Nat.le_div_iff_mul_le he,
      mul_comm r.2.2 e]
  simp only [Nat.mul_pos_iff_of_pos_left he,mul_right_inj' he.ne']

theorem sieve_at (F : Row → ℂ) (hr : r ∈ domain q N) :
    (if free q r ∧ primitive r then F r else 0) =
    ∑ e ∈ Icc 1 N, mu e * (if free q r ∧ e ∈ (common r).divisors then F r else 0) := by
  by_cases f : free q r
  · simp only [f,true_and,mul_ite,mul_zero]
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (bounded hr f),
      ← sum_mul,inversion]
    rw [show primitive r ↔ common r = 1 from Iff.rfl]
    split <;> simp
  · simp [f]


theorem change_vars (he : 0 < e) (F : Row → ℂ) :
    (∑ r ∈ domain q N, if free q r ∧ e ∈ (common r).divisors then F r else 0) =
      ∑ r ∈ domain q (N/e), if free q (up e r) then F (up e r) else 0 := by
  rw [← sum_filter,← sum_filter]
  symm
  apply sum_bij' (fun r _ => up e r) (fun r _ => down e r)
  · intro r hr
    obtain ⟨h,hc⟩ := mem_filter.mp hr
    have hu := (membership he).mpr h
    exact mem_filter.mpr ⟨hu,hc,Nat.mem_divisors.mpr
      ⟨Nat.dvd_gcd (dvd_mul_right e _) (dvd_mul_right e _),(common_pos hu).ne'⟩⟩
  · intro r hr
    obtain ⟨h,hc,hd⟩ := mem_filter.mp hr
    rw [mem_filter,← membership he,up_down h hc hd]
    exact ⟨h,hc⟩
  · exact fun r _ => down_up he r
  · intro r hr
    obtain ⟨h,hc,hd⟩ := mem_filter.mp hr
    exact up_down h hc hd
  · exact fun _ _ => rfl

/-- Any extension off the coprime locus has the same total. -/
theorem sieve (q N : ℕ) (F : Row → ℂ) :
    (∑ r ∈ domain q N, if free q r ∧ primitive r then F r else 0) =
      ∑ e ∈ Icc 1 N, mu e * ∑ r ∈ domain q (N/e),
        if free q (up e r) then F (up e r) else 0 := by
  rw [sum_congr rfl (fun r hr => sieve_at F hr),sum_comm]
  exact sum_congr rfl fun e he => by
    rw [← mul_sum,change_vars (mem_Icc.mp he).1]

/-- Lattice coordinates are x and w. The missing coordinate is y = q² w − x. -/
def grid (q N : ℕ) :=
  (Icc 1 (q^2*N) ×ˢ Icc 1 N).filter fun p => p.1 < q^2*p.2

def xy (r : Row) : Pair := (size r.1, r.2.2)
def y (q : ℕ) (p : Pair) := q^2*p.2-p.1

theorem mem_grid : p ∈ grid q N ↔
    0 < p.1 ∧ 0 < p.2 ∧ p.2 ≤ N ∧ p.1 < q^2*p.2 := by
  simp only [grid,mem_filter,mem_product,mem_Icc]
  constructor
  · exact fun h => ⟨h.1.1.1,h.1.2.1,h.1.2.2,h.2⟩
  · rintro ⟨hx,hw,hu,h⟩
    exact ⟨⟨⟨hx,h.le.trans (Nat.mul_le_mul_left _ hu)⟩,hw,hu⟩,h⟩

theorem grid_map (hr : r ∈ domain q N) : xy r ∈ grid q N := by
  obtain ⟨ha,hb,hv,hu,h⟩ := mem_domain.mp hr
  exact mem_grid.mpr ⟨ha,hv,hu,(Nat.lt_add_of_pos_right hb).trans_eq h⟩

theorem y_eq (hr : r ∈ domain q N) : y q (xy r) = size r.2.1 := by
  dsimp only [y,xy]
  rw [← (mem_domain.mp hr).2.2.2.2,Nat.add_sub_cancel_left]

theorem group_one (F : Row → ℂ) (hp : p ∈ grid q N) :
    (∑ r ∈ (domain q N).filter (fun r => xy r = p), F r) =
      ∑ a ∈ p.1.divisorsAntidiagonal, ∑ b ∈ (y q p).divisorsAntidiagonal, F (a,b,p.2) := by
  obtain ⟨hx,hw,hn,hl⟩ := mem_grid.mp hp
  have hy : 0 < y q p := Nat.sub_pos_of_lt hl
  rw [← sum_product' _ _]
  refine sum_bij' (fun r _ => (r.1,r.2.1)) (fun a _ => (a.1,a.2,p.2)) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    obtain ⟨hr,he⟩ := mem_filter.mp hr
    have hx' : size r.1 = p.1 := congrArg Prod.fst he
    exact mem_product.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨hx',hx.ne'⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨(y_eq hr).symm.trans (congrArg (y q) he),hy.ne'⟩⟩
  · intro a ha
    obtain ⟨h₁,h₂⟩ := mem_product.mp ha
    have hx' : size a.1 = p.1 := (Nat.mem_divisorsAntidiagonal.mp h₁).1
    have hy' : size a.2 = y q p := (Nat.mem_divisorsAntidiagonal.mp h₂).1
    rw [mem_filter, mem_domain]
    dsimp only [xy]
    rw [hx',hy']
    exact ⟨⟨hx,hy,hw,hn,Nat.add_sub_of_le hl.le⟩,rfl⟩
  · intro r hr
    have h : r.2.2 = p.2 := congrArg Prod.snd (mem_filter.mp hr).2
    dsimp
    rw [← h]
  · exact fun _ _ => rfl
  · intro r hr
    have h : r.2.2 = p.2 := congrArg Prod.snd (mem_filter.mp hr).2
    dsimp
    rw [← h]

theorem grouping (q N : ℕ) (F : Row → ℂ) :
    (∑ r ∈ domain q N, F r) = ∑ p ∈ grid q N,
      ∑ a ∈ p.1.divisorsAntidiagonal, ∑ b ∈ (y q p).divisorsAntidiagonal, F (a,b,p.2) := by
  rw [← sum_fiberwise_of_maps_to (t := grid q N) (g := xy) (fun r hr => grid_map hr) F]
  exact sum_congr rfl fun _ hp => group_one F hp


theorem cutoff (R : ℝ) (u e : ℕ) :
    ⌊R/u⌋₊ / e = ⌊R/((u:ℝ)*e)⌋₊ := by
  rw [div_mul_eq_div_div]
  exact (Nat.floor_div_natCast _ _).symm

def kernel (M w x y : ℝ) : ℂ :=
  Lattice.e ((M-1)*Projection.phase x y) * ((1/(√w*(x*y)^(1/4:ℝ)):ℝ):ℂ)

def original (M : ℝ) (g : ℕ) (A B : Pair → ℂ) (L : ℕ → ℂ) (r : Row) : ℂ :=
  A r.1 * B r.2.1 * L r.2.2 * kernel M r.2.2 ((g:ℝ)^2*size r.1) ((g:ℝ)^2*size r.2.1)

def left (e : ℕ) (A : Pair → ℂ) (a : Pair) := A (a.1,e*a.2)
def right (q e : ℕ) (B : Pair → ℂ) (b : Pair) :=
  if (e*b.1).Coprime q then B (e*b.1,b.2) else 0

def pairSum (A : Pair → ℂ) (m : ℕ) := ∑ p ∈ m.divisorsAntidiagonal, A p
def entry (M : ℝ) (q : ℕ) (A B : ℕ → ℂ) (L : ℕ → ℂ) (p : Pair) :=
  A p.1 * B (y q p) * L p.2 * kernel M p.2 p.1 (y q p)

theorem phase_weight (M w X Y : ℝ) (hx : 0 < X) (hy : 0 < Y)
    (hg : 0 < g) (he : 0 < e) :
    kernel M ((e:ℝ)*w) ((g:ℝ)^2*(e*X)) ((g:ℝ)^2*(e*Y)) =
      ((1/((g:ℝ)*e):ℝ):ℂ)*kernel M w X Y := by
  have hg' : 0 < (g:ℝ) := by exact_mod_cast hg
  have he' : 0 < (e:ℝ) := by exact_mod_cast he
  rw [kernel,kernel,← mul_assoc ((g:ℝ)^2) (e:ℝ) X,← mul_assoc ((g:ℝ)^2) (e:ℝ) Y,
    Aggregate.phase_rescale (by positivity) hx.le hy.le,Aggregate.weight_rescale hg' he' hx hy,
    Complex.ofReal_mul,mul_left_comm]

theorem scaled (M : ℝ) (A B : Pair → ℂ) (L : ℕ → ℂ) (hg : 0 < g) (he : 0 < e)
    (hp : p ∈ grid q N) {a b : Pair}
    (ha : a ∈ p.1.divisorsAntidiagonal) (hb : b ∈ (y q p).divisorsAntidiagonal) :
    (if free q (up e (a,b,p.2)) then original M g A B L (up e (a,b,p.2)) else 0) =
      ((1/((g:ℝ)*e):ℝ):ℂ) * (left e A a * right q e B b *
      L (e*p.2) * kernel M p.2 p.1 (y q p)) := by
  have xh := (Nat.mem_divisorsAntidiagonal.mp ha).1
  have yh := (Nat.mem_divisorsAntidiagonal.mp hb).1
  have hx : (0:ℝ) < p.1 := by exact_mod_cast (mem_grid.mp hp).1
  have hy : (0:ℝ) < y q p := by exact_mod_cast Nat.sub_pos_of_lt (mem_grid.mp hp).2.2.2
  dsimp only [free,up,original,size,left,right]
  rw [mul_left_comm a.1 e, mul_assoc e b.1,xh,yh,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    phase_weight M _ _ _ hx hy hg he]
  split <;> ring

theorem grouped_scaled (M : ℝ) (A B : Pair → ℂ) (L : ℕ → ℂ)
    (hg : 0 < g) (he : 0 < e) (hp : p ∈ grid q N) :
    (∑ a ∈ p.1.divisorsAntidiagonal, ∑ b ∈ (y q p).divisorsAntidiagonal,
      if free q (up e (a,b,p.2)) then original M g A B L (up e (a,b,p.2)) else 0) =
      ((1/((g:ℝ)*e):ℝ):ℂ) * entry M q (pairSum (left e A)) (pairSum (right q e B))
        (fun w => L (e*w)) p := by
  dsimp only [entry,pairSum]
  simp only [sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  exact scaled M A B L hg he hp ha hb

/-- The full transformation of one separated summand, including
1/(ge) and both unchanged phase choices. N = floor(R/u). -/
theorem equation_8_1 (M : ℝ) (q N : ℕ) (A B : Pair → ℂ) (L : ℕ → ℂ) (hg : 0 < g) :
    (∑ r ∈ domain q N, if free q r ∧ primitive r then original M g A B L r else 0) =
      ∑ e ∈ Icc 1 N, mu e * ((1/((g:ℝ)*e):ℝ):ℂ) *
        ∑ p ∈ grid q (N/e), entry M q (pairSum (left e A)) (pairSum (right q e B))
          (fun w => L (e*w)) p := by
  rw [sieve]
  apply sum_congr rfl
  intro e he
  rw [grouping,mul_assoc]
  refine congrArg (mu e * ·) ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl (fun _ hp => grouped_scaled M A B L hg (mem_Icc.mp he).1 hp)


def Small (F : Pair → ℂ) := ∀ p, ‖F p‖ ≤ 1

theorem small_left {A : Pair → ℂ} (h : Small A) (e : ℕ) : Small (left e A) :=
  fun _ => h _

theorem small_right {B : Pair → ℂ} (h : Small B) (q e : ℕ) : Small (right q e B) := by
  intro p
  unfold right
  split
  · exact h _
  · simp

theorem pair_bound {A : Pair → ℂ} (h : Small A) (n : ℕ) :
    ‖pairSum A n‖ ≤ tau n := by
  rw [pairSum,tau]
  apply (norm_sum_le _ _).trans
  exact (sum_le_sum fun p (_ : p ∈ n.divisorsAntidiagonal) => h p).trans_eq (by simp)

theorem uniform_pair (d : Arithmetic.Cost.DivisorBound) {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ (K : ℝ), 0 < K → ∀ A : Pair → ℂ, Small A →
      ∀ n : ℕ, (n:ℝ) ≤ K → ‖pairSum A n‖ ≤ D*K^ε := by
  obtain ⟨D,hD,h⟩ := d ε he
  refine ⟨D,hD,?_⟩
  intro K hK A ha n hn
  by_cases h0 : n = 0
  · simp [h0,pairSum]
    positivity
  exact (pair_bound ha n).trans ((h n (Nat.pos_of_ne_zero h0)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hn he.le) hD.le))

open Lattice

variable {s : Finset Pt} {K U V Δ M T C : ℝ}
def modSq (q : ℕ) : ℤ := (q^2:ℕ)
def embed (p : Pair) : Pt := (p.1,p.2)
def extract (z : Pt) : Pair := (z.1.toNat,z.2.toNat)

theorem coords (d : Data s (modSq q) K U V Δ) {z : Pt} (hz : z ∈ s) :
    0 < z.1 ∧ 0 < z.2 ∧ 0 < Y (modSq q) z := by
  obtain ⟨hx,_,hy,_⟩ := (d.box z).mp hz
  have hp := d.q
  have h₁ : 0 < (z.1:ℝ) := by linarith [d.u]
  have h₂ : 0 < (Y (modSq q) z:ℝ) := by linarith [d.u,d.v]
  have h₃ : 0 < (z.2:ℝ) := by
    apply pos_of_mul_pos_right _ (show 0 ≤ (modSq q:ℝ) by linarith)
    unfold Y at h₂
    push_cast at h₂
    linarith
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₃, by exact_mod_cast h₂⟩

theorem embed_extract (d : Data s (modSq q) K U V Δ) {z : Pt} (hz : z ∈ s) :
    embed (extract z) = z := by
  have h := coords d hz
  simp [embed,extract,Int.toNat_of_nonneg h.1.le,Int.toNat_of_nonneg h.2.1.le]

theorem extract_mem (d : Data s (modSq q) K U V Δ) {z : Pt} (hz : z ∈ s)
    (hn : z.2.toNat ≤ N) : extract z ∈ grid q N := by
  obtain ⟨hx,hw,hy⟩ := coords d hz
  rw [mem_grid]
  refine ⟨show 0 < z.1.toNat by omega,show 0 < z.2.toNat by omega,hn,?_⟩
  have hb := sub_pos.mp (show 0 < modSq q * z.2 - z.1 from hy)
  rw [← Int.ofNat_lt]
  dsimp only [extract]
  rw [Int.toNat_of_nonneg hx.le,Nat.cast_mul,Int.toNat_of_nonneg hw.le]
  exact hb

theorem grid_sum (d : Data s (modSq q) K U V Δ) (N : ℕ) (f : Pair → ℂ) :
    (∑ p ∈ (grid q N).filter (fun p => embed p ∈ s), f p) =
      ∑ z ∈ s, if z.2.toNat ≤ N then f (extract z) else 0 := by
  rw [← sum_filter]
  refine sum_bij' (fun p _ => embed p) (fun z _ => extract z) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp,hs⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hs, by simpa [embed] using (mem_grid.mp hp).2.2.1⟩
  · intro z hz
    obtain ⟨hz,hn⟩ := mem_filter.mp hz
    rw [mem_filter,embed_extract d hz]
    exact ⟨extract_mem d hz hn,hz⟩
  · exact fun p _ => by simp [extract,embed]
  · exact fun z hz => embed_extract d (mem_filter.mp hz).1
  · exact fun p _ => by simp [extract,embed]



def third (q N : ℕ) (L : ℕ → ℂ) (z : ℤ) :=
  let w := (z / modSq q).toNat
  if w ≤ N then L w else 0

theorem third_exact (d : Data s (modSq q) K U V Δ) (N : ℕ)
    (L : ℕ → ℂ) (z : Pt) :
    third q N L (modSq q*z.2) = if z.2.toNat ≤ N then L z.2.toNat else 0 := by
  have hn : modSq q ≠ 0 := by exact_mod_cast (show (modSq q:ℝ) ≠ 0 by linarith [d.q])
  rw [third,Int.mul_ediv_cancel_left _ hn]

theorem third_bounded {L : ℕ → ℂ} (hL : ∀ n, ‖L n‖ ≤ 1) :
    Lattice.bounded (third q N L) := by
  intro z
  dsimp only [third]
  split
  · exact hL _
  · simp

theorem y_cast (d : Data s (modSq q) K U V Δ) {z : Pt} (hz : z ∈ s) :
    (y q (extract z) : ℤ) = Y (modSq q) z := by
  obtain ⟨hx,hw,hy⟩ := coords d hz
  dsimp only [extract,y]
  have hl : z.1.toNat ≤ q^2*z.2.toNat := by
    rw [← Int.ofNat_le,Int.toNat_of_nonneg hx.le,Nat.cast_mul,Int.toNat_of_nonneg hw.le]
    exact (sub_pos.mp hy).le
  rw [Nat.cast_sub hl,Nat.cast_mul,Int.toNat_of_nonneg hx.le,Int.toNat_of_nonneg hw.le]
  rfl

theorem entry_exact (d : Data s (modSq q) K U V Δ) (A B L : ℕ → ℂ)
    (M : ℝ) (N : ℕ) {z : Pt} (hz : z ∈ s) :
    (if z.2.toNat ≤ N then entry M q A B L (extract z) else 0) =
      (↑(√((modSq q:ℝ)/V)) : ℂ) *
      (Cw (CommonPeriod.radial V (third q N L)) (modSq q) z *
        plain (fun x => A x.toNat) (fun y => B y.toNat) (modSq q) M z /
        ((((z.1:ℝ)*Y (modSq q) z)^(1/4:ℝ):ℝ):ℂ)) := by
  have hx : 0 ≤ (z.1:ℝ) := by exact_mod_cast (coords d hz).1.le
  have hy : V ≤ (Y (modSq q) z:ℝ) := ((d.box z).mp hz).2.2.1
  have hw := (coords d hz).2.1
  have hr := CommonPeriod.radial_exact (show 0 < (modSq q:ℝ) by linarith [d.q])
    (show 0 < V by linarith [d.u,d.v]) (third q N L) z hx hy
  rw [third_exact d N L] at hr
  rw [Cw,← mul_div_assoc,← mul_assoc,hr]
  by_cases hn : z.2.toNat ≤ N
  · rw [if_pos hn,if_pos hn,entry,kernel,plain,phaseAt,← y_cast d hz]
    have h₁ : ((extract z).1:ℝ) = (z.1:ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (coords d hz).1.le
    have h₂ : ((extract z).2:ℝ) = (z.2:ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hw.le
    rw [h₁,h₂,Int.toNat_natCast,Int.cast_natCast]
    push_cast
    dsimp only [extract]
    ring
  · simp [hn]

def box (s : Finset Pt) (q N : ℕ) (M : ℝ) (A B L : ℕ → ℂ) :=
  ∑ p ∈ (grid q N).filter (fun p => embed p ∈ s), entry M q A B L p

theorem box_exact (d : Data s (modSq q) K U V Δ) (A B L : ℕ → ℂ)
    (M : ℝ) (N : ℕ) :
    box s q N M A B L =
      (↑(√((modSq q:ℝ)/V)) : ℂ) *
        W s (modSq q) M (fun x => A x.toNat) (fun y => B y.toNat)
          (CommonPeriod.radial V (third q N L)) := by
  rw [box,grid_sum d,W,Finset.mul_sum]
  exact sum_congr rfl fun _ hz => entry_exact d A B L M N hz


/-- Normalize on the dyadic support, extending by zero elsewhere. -/
def scaledWeight (A : ℕ → ℂ) (U T : ℝ) (z : ℤ) :=
  if U ≤ (z:ℝ) ∧ (z:ℝ) < 2*U then A z.toNat / T else 0

theorem scaled_bounded {A : ℕ → ℂ} (hu : 1 ≤ U) (ht : 0 < T)
    (hA : ∀ n : ℕ, (n:ℝ) ≤ 2*U → ‖A n‖ ≤ T) :
    Lattice.bounded (scaledWeight A U T) := by
  intro z
  rw [scaledWeight]
  split
  · rename_i h
    have hz : 0 ≤ z := by exact_mod_cast (show (0:ℝ) ≤ z by linarith [h.1])
    have he : (z.toNat:ℝ) = (z:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,div_le_one ht]
    exact hA z.toNat (he.trans_le h.2.le)
  · simp

theorem normalize (d : Data s (modSq q) K U V Δ) (A B L : ℕ → ℂ)
    (M : ℝ) (N : ℕ) (ht : 0 < T) :
    box s q N M A B L =
      (((√((modSq q:ℝ)/V)*T^2:ℝ)):ℂ) *
        W s (modSq q) M (scaledWeight A U T) (scaledWeight B V T)
          (CommonPeriod.radial V (third q N L)) := by
  rw [box_exact d,Complex.ofReal_mul,mul_assoc]
  refine congrArg (_ * ·) ?_
  rw [W,W,mul_sum]
  apply sum_congr rfl
  intro z hz
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (d.box z).mp hz
  dsimp only [plain]
  rw [scaledWeight,scaledWeight,if_pos ⟨h₁,h₂⟩,if_pos ⟨h₃,h₄⟩]
  have hn : (T:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  push_cast
  rw [← mul_div_assoc]
  refine congrArg (· / _) ?_
  field_simp
  ring

theorem box_bound (d : Data s (modSq q) K U V Δ)
    (vd : Differencing) (cf : FirstDerivative C) (hc : 1 ≤ C)
    (hv : V ≤ K^(2/3:ℝ)*(modSq q:ℝ)^(1/3:ℝ)) (hs : M = K ∨ M = 2-K)
    {A B L : ℕ → ℂ} (ht : 0 < T)
    (hA : ∀ n : ℕ, (n:ℝ) ≤ 2*U → ‖A n‖ ≤ T)
    (hB : ∀ n : ℕ, (n:ℝ) ≤ 2*V → ‖B n‖ ≤ T)
    (hL : ∀ n, ‖L n‖ ≤ 1) (N : ℕ) :
    ‖box s q N M A B L‖ ≤
      √((modSq q:ℝ)/V)*T^2 * (240*C*K^(1/6:ℝ)*(modSq q:ℝ)^(-(2/3):ℝ)*
      (U*V)^(1/2:ℝ)*√(log (2*U))) := by
  have hV := d.u.trans d.v
  rw [normalize d _ _ _ _ _ ht,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ √((modSq q:ℝ)/V)*T^2)]
  exact mul_le_mul_of_nonneg_left
    (trilinear d vd cf hc hv (scaled_bounded d.u ht hA) (scaled_bounded hV ht hB)
      (CommonPeriod.radial_bound (by linarith : 0 < V) (third_bounded hL)) hs).2 (by positivity)


def idx (q : ℕ) (p : Pair) : Pair := (Nat.log 2 p.1,Nat.log 2 (y q p))
def scales (q N : ℕ) :=
  let R := range (Nat.log 2 (q^2*N)+1)
  R ×ˢ R

theorem y_pos (hp : p ∈ grid q N) : 0 < y q p := Nat.sub_pos_of_lt (mem_grid.mp hp).2.2.2

theorem y_le (hp : p ∈ grid q N) : y q p ≤ q^2*N :=
  (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (mem_grid.mp hp).2.2.1)

theorem x_le (hp : p ∈ grid q N) : p.1 ≤ q^2*N :=
  (mem_grid.mp hp).2.2.2.le.trans (Nat.mul_le_mul_left _ (mem_grid.mp hp).2.2.1)

theorem idx_mem (hp : p ∈ grid q N) : idx q p ∈ scales q N :=
  mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (x_le hp))),
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (y_le hp)))⟩

def block (q N : ℕ) (m : Pair) (M : ℝ) (A B L : ℕ → ℂ) :=
  ∑ p ∈ (grid q N).filter (fun p => idx q p = m), entry M q A B L p

theorem partition (q N : ℕ) (M : ℝ) (A B L : ℕ → ℂ) :
    (∑ p ∈ grid q N, entry M q A B L p) =
      ∑ m ∈ scales q N, block q N m M A B L :=
  (sum_fiberwise_of_maps_to (g := idx q) (fun _ hp => idx_mem hp) _).symm

theorem scales_card (q N : ℕ) :
    (scales q N).card = (Nat.log 2 (q^2*N)+1)^2 := by
  simp [scales,sq]

theorem interval {n j : ℕ} (h : 0 < n) : Nat.log 2 n = j ↔
    (2:ℝ)^j ≤ n ∧ (n:ℝ) < 2*2^j := by
  rw [Nat.log_eq_iff (.inr ⟨by decide,h.ne'⟩),pow_succ']
  norm_cast

theorem y_embed (hp : p ∈ grid q N) : Y (modSq q) (embed p) = (y q p:ℤ) := by
  rw [y,Nat.cast_sub (mem_grid.mp hp).2.2.2.le,Nat.cast_mul]
  rfl

theorem box_eq {m : Pair} (d : Data s (modSq q) K (2^m.1) (2^m.2) Δ)
    (N : ℕ) (M : ℝ) (A B L : ℕ → ℂ) :
    block q N m M A B L = box s q N M A B L := by
  apply sum_congr _ (fun _ _ => rfl)
  apply filter_congr
  intro p hp
  rw [idx,Prod.mk.injEq,interval (mem_grid.mp hp).1,interval (y_pos hp),
    d.box,InBox,y_embed hp]
  simp only [embed,Int.cast_natCast,and_assoc]

def flip (q : ℕ) (p : Pair) : Pair := (y q p,p.2)

theorem flip_mem (hp : p ∈ grid q N) : flip q p ∈ grid q N := by
  obtain ⟨hx,hw,hn,hl⟩ := mem_grid.mp hp
  exact mem_grid.mpr ⟨Nat.sub_pos_of_lt hl,hw,hn,Nat.sub_lt (hx.trans hl) hx⟩

theorem flip_y (hp : p ∈ grid q N) : y q (flip q p) = p.1 :=
  Nat.sub_sub_self (mem_grid.mp hp).2.2.2.le

theorem flip_flip (hp : p ∈ grid q N) : flip q (flip q p) = p := by
  rw [flip,flip_y hp]
  rfl

theorem flip_idx (hp : p ∈ grid q N) : idx q (flip q p) = (idx q p).swap := by
  rw [idx,flip_y hp]
  rfl

theorem transpose_kernel (M w x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    kernel M w x y = Lattice.e ((M-1)*(π/2)) * kernel (2-M) w y x := by
  have hg : 0 < x^(1/2:ℝ)/y^(1/2:ℝ) := by positivity
  have ha : Projection.phase y x = π/2 - Projection.phase x y := by
    rw [Projection.phase,Projection.phase,← inv_div,Real.arctan_inv_of_pos hg]
  rw [kernel,kernel,ha,mul_comm y x,← mul_assoc]
  unfold Lattice.e
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem transpose (q N : ℕ) (m : Pair) (M : ℝ) (A B L : ℕ → ℂ) :
    block q N m M A B L = Lattice.e ((M-1)*(π/2)) * block q N m.swap (2-M) B A L := by
  rw [block,block,mul_sum]
  refine sum_bij' (fun p _ => flip q p) (fun p _ => flip q p) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨flip_mem hp,by rw [flip_idx hp,h]⟩
  · intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨flip_mem hp,by rw [flip_idx hp,h,Prod.swap_swap]⟩
  · exact fun p hp => flip_flip (mem_filter.mp hp).1
  · exact fun p hp => flip_flip (mem_filter.mp hp).1
  · intro p hp
    have h := (mem_filter.mp hp).1
    rw [entry,entry,flip_y h,transpose_kernel M _ _ _
      (by exact_mod_cast (mem_grid.mp h).1) (by exact_mod_cast y_pos h)]
    dsimp only [flip]
    ring


/-- Uniform cost for the lattice with unsigned modulus q², total
conductor l, global cutoff R and fixed u,e. -/
def price (K C T l R : ℝ) (u e : ℕ) :=
  T^2 * (240*C*K^(1/6:ℝ)) * √(log (2*K)) *
    (l^(2/3:ℝ)*√R/(√(u:ℝ)*√(e:ℝ)))

variable {l R : ℝ} {u : ℕ} {A B L : ℕ → ℂ}

structure Parameters (q N u e : ℕ) (K C l R : ℝ) : Prop where
  k : 2 ≤ K
  hC : 1 ≤ C
  r : 0 < R
  period : 0 < l
  modulus : 1 ≤ (modSq q:ℝ)
  sub : (modSq q:ℝ) ≤ l^2
  u_index : u ∈ Aggregate.indices R
  e_index : e ∈ Aggregate.indices R
  global_size : l^(4/3:ℝ)*R ≤ K^(2/3:ℝ)
  cap : ((q^2*N : ℕ):ℝ) ≤ K
  cut : ((q^2*N : ℕ):ℝ) ≤ (modSq q:ℝ)*R/((u:ℝ)*e)

theorem one_box (h : Parameters q N u e K C l R) (d : Data s (modSq q) K U V Δ)
    (vd : Differencing) (cf : FirstDerivative C) (hs : M = K ∨ M = 2-K)
    (ht : 0 < T) (hA : ∀ n : ℕ, (n:ℝ) ≤ 2*K → ‖A n‖ ≤ T)
    (hB : ∀ n : ℕ, (n:ℝ) ≤ 2*K → ‖B n‖ ≤ T) (hL : ∀ n, ‖L n‖ ≤ 1)
    (hv : V ≤ ((q^2*N:ℕ):ℝ)) :
    ‖box s q N M A B L‖ ≤ price K C T l R u e := by
  have hp := zero_lt_one.trans_le h.modulus
  have hx := hv.trans h.cut
  have hu := zero_lt_one.trans_le d.u
  have hv' := hu.trans_le d.v
  have hk : 0 < K := by linarith [h.k]
  have hc := zero_lt_one.trans_le h.hC
  have hr := Aggregate.lattice_range h.period h.r.le h.global_size hp h.sub h.u_index h.e_index hx
  have hy := Aggregate.box_bound h.period h.r hp h.sub h.u_index h.e_index hv' d.v hx
  have huK := d.v.trans (hv.trans h.cap)
  have ha : ∀ n : ℕ, (n:ℝ) ≤ 2*U → ‖A n‖ ≤ T :=
    fun n hn => hA n (hn.trans (by linarith))
  have hb : ∀ n : ℕ, (n:ℝ) ≤ 2*V → ‖B n‖ ≤ T :=
    fun n hn => hB n (hn.trans (by linarith [h.cap]))
  apply (box_bound d vd cf h.hC hr hs ht ha hb hL N).trans
  rw [← Real.sqrt_eq_rpow,price]
  have ht' := Real.sqrt_le_sqrt (Real.log_le_log (show 0 < 2*U by positivity)
    (show 2*U ≤ 2*K by linarith))
  apply le_trans (b := T^2 * (240*C*K^(1/6:ℝ)) * √(log (2*U)) *
    (√((modSq q:ℝ)/V) * (modSq q:ℝ)^(-(2/3:ℝ)) * √(U*V)))
  · exact le_of_eq (by ring)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left ht' (by positivity)) hy
      (by positivity) (by positivity)

theorem ordered_block (h : Parameters q N u e K C l R) {m : Pair}
    (hord : m.1 ≤ m.2) (vd : Differencing) (cf : FirstDerivative C) (hs : M = K ∨ M = 2-K)
    (ht : 0 < T) (hA : ∀ n : ℕ, (n:ℝ) ≤ 2*K → ‖A n‖ ≤ T)
    (hB : ∀ n : ℕ, (n:ℝ) ≤ 2*K → ‖B n‖ ≤ T) (hL : ∀ n, ‖L n‖ ≤ 1) :
    ‖block q N m M A B L‖ ≤ price K C T l R u e := by
  by_cases hn : ((grid q N).filter (fun p => idx q p = m)).Nonempty
  · obtain ⟨p,hp⟩ := hn
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    have hy : 2^m.2 ≤ q^2*N := by
      rw [← he]
      exact (Nat.pow_log_le_self 2 (y_pos hp).ne').trans (y_le hp)
    obtain ⟨s,d⟩ := box_exists h.modulus h.k (show (1:ℝ) ≤ 2^m.1 by
      exact one_le_pow₀ (by norm_num)) (show (2:ℝ)^m.1 ≤ 2^m.2 by gcongr; norm_num)
    rw [box_eq d]
    exact one_box h d vd cf hs ht hA hB hL (by exact_mod_cast hy)
  · rw [block,not_nonempty_iff_eq_empty.mp hn,sum_empty,norm_zero,price]
    have hk : 0 < K := by linarith [h.k]
    have hc := zero_lt_one.trans_le h.hC
    have hl := h.period
    positivity

theorem block_bound (h : Parameters q N u e K C l R) (m : Pair)
    (vd : Differencing) (cf : FirstDerivative C) (hs : M = K ∨ M = 2-K)
    (ht : 0 < T) (hA : ∀ n : ℕ, (n:ℝ) ≤ 2*K → ‖A n‖ ≤ T)
    (hB : ∀ n : ℕ, (n:ℝ) ≤ 2*K → ‖B n‖ ≤ T) (hL : ∀ n, ‖L n‖ ≤ 1) :
    ‖block q N m M A B L‖ ≤ price K C T l R u e := by
  rcases le_total m.1 m.2 with h'|h'
  · exact ordered_block h h' vd cf hs ht hA hB hL
  rw [transpose,norm_mul,e_norm,one_mul]
  have hsign : 2-M = K ∨ 2-M = 2-K := by rcases hs with rfl|rfl <;> simp
  exact ordered_block h (m := m.swap) h' vd cf hsign ht hB hA hL


theorem from_cutoff (hk : 2 ≤ K) (hc : 1 ≤ C) (hr : 0 < R) (hl : 0 < l)
    (hq : 0 < q) (hql : (q:ℝ) ≤ l) (hs : l^(4/3:ℝ)*R ≤ K^(2/3:ℝ))
    (hz : l^2*R ≤ K) (hu : u ∈ Aggregate.indices R) (he : e ∈ Icc 1 ⌊R/u⌋₊) :
    Parameters q (⌊R/u⌋₊ / e) u e K C l R := by
  have hQ : 1 ≤ (modSq q:ℝ) := by
    rw [modSq,Int.cast_natCast]
    exact_mod_cast (show 0 < q^2 by positivity)
  have hle : (modSq q:ℝ) ≤ l^2 := by
    rw [modSq,Int.cast_natCast,Nat.cast_pow]
    gcongr
  have h₁ : (1:ℝ) ≤ u := by exact_mod_cast (mem_Icc.mp hu).1
  have h₂ : (1:ℝ) ≤ e := by exact_mod_cast (mem_Icc.mp he).1
  have hu' := Aggregate.pos_index hu
  have he' := zero_lt_one.trans_le h₂
  have hei : e ∈ Aggregate.indices R := mem_Icc.mpr ⟨(mem_Icc.mp he).1,
    (mem_Icc.mp he).2.trans (Nat.floor_mono (div_le_self hr.le h₁))⟩
  have cut : ((q^2*(⌊R/u⌋₊ / e):ℕ):ℝ) ≤ (modSq q:ℝ)*R/((u:ℝ)*e) := by
    rw [cutoff,Nat.cast_mul,modSq,Int.cast_natCast,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)
  refine ⟨hk,hc,hr,hl,hQ,hle,hu,hei,hs,cut.trans ?_,cut⟩
  exact (div_le_self (mul_nonneg (zero_le_one.trans hQ) hr.le)
    (one_le_mul_of_one_le_of_one_le h₁ h₂)).trans
    ((mul_le_mul_of_nonneg_right hle hr.le).trans hz)

def boxCount (K : ℝ) : ℝ := ((Nat.log 2 ⌊K⌋₊ + 1 : ℕ):ℝ)^2

theorem grid_bound (h : Parameters q N u e K C l R)
    (vd : Differencing) (cf : FirstDerivative C) (hs : M = K ∨ M = 2-K)
    (ht : 0 < T) (hA : ∀ n : ℕ, (n:ℝ) ≤ 2*K → ‖A n‖ ≤ T)
    (hB : ∀ n : ℕ, (n:ℝ) ≤ 2*K → ‖B n‖ ≤ T) (hL : ∀ n, ‖L n‖ ≤ 1) :
    ‖∑ p ∈ grid q N, entry M q A B L p‖ ≤ boxCount K * price K C T l R u e := by
  rw [partition]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun m _ => block_bound h m vd cf hs ht hA hB hL)).trans
  rw [sum_const,nsmul_eq_mul,scales_card,Nat.cast_pow]
  apply mul_le_mul_of_nonneg_right
  · unfold boxCount
    exact pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.mpr (Nat.add_le_add_right (Nat.log_mono_right (Nat.le_floor h.cap)) _)) _
  · unfold price
    have hk := zero_lt_one.trans_le (show 1 ≤ K by linarith [h.k])
    have hc := zero_lt_one.trans_le h.hC
    have hl := h.period
    positivity

theorem price_nonneg (hk : 2 ≤ K) (hc : 1 ≤ C) (hl : 0 < l) (T R : ℝ) (u e : ℕ) :
    0 ≤ price K C T l R u e := by
  have hk' : 0 < K := by linarith
  have hc' : 0 < C := by linarith
  unfold price
  positivity

theorem price_relation (K C T l R : ℝ) (u e g : ℕ) :
    1 / ((g:ℝ) * e) * (boxCount K * price K C T l R u e) =
      (boxCount K * price K C T l R u 1 / g) * Aggregate.decay e := by
  simp only [price,Aggregate.decay,Nat.cast_one,Real.sqrt_one,div_eq_mul_inv,mul_inv]
  ring


/-- All Möbius divisors and dyadic blocks for a single separated term,
including the original summation cutoff and both signs. -/
theorem separated_bound (hk : 2 ≤ K) (hc : 1 ≤ C) (hr : 0 < R) (hl : 0 < l)
    (hq : 0 < q) (hql : (q:ℝ) ≤ l) (hs : l^(4/3:ℝ)*R ≤ K^(2/3:ℝ))
    (hz : l^2*R ≤ K) (hu : u ∈ Aggregate.indices R) (hg : 0 < g)
    (vd : Differencing) (cf : FirstDerivative C) (hM : M = K ∨ M = 2-K)
    (ht : 0 < T) (htau : ∀ n : ℕ, (n:ℝ) ≤ 2*K → tau n ≤ T)
    {F G : Pair → ℂ} (hf : Small F) (hg' : Small G) (hL : ∀ n, ‖L n‖ ≤ 1) :
    ‖∑ r ∈ domain q ⌊R/u⌋₊,
      if free q r ∧ primitive r then original M g F G L r else 0‖ ≤
      (boxCount K * price K C T l R u 1 / g) * Aggregate.Z := by
  rw [equation_8_1 M q ⌊R/u⌋₊ F G L hg]
  have hnn : 0 ≤ boxCount K * price K C T l R u 1 / g :=
    div_nonneg (mul_nonneg (by unfold boxCount; positivity) (price_nonneg hk hc hl _ _ _ _))
      (by positivity)
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (Aggregate.decay_sum (Icc 1 ⌊R/u⌋₊)) hnn)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro e he
  have hp := from_cutoff hk hc hr hl hq hql hs hz hu he
  have ha (n : ℕ) (hn : (n:ℝ) ≤ 2*K) :=
    (pair_bound (small_left hf e) n).trans (htau n hn)
  have hb (n : ℕ) (hn : (n:ℝ) ≤ 2*K) :=
    (pair_bound (small_right hg' q e) n).trans (htau n hn)
  have h := grid_bound hp vd cf hM ht ha hb (L := fun w => L (e*w)) (fun _ => hL _)
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 1/((g:ℝ)*e)),← price_relation]
  exact mul_le_mul (mul_le_of_le_one_left (by positivity) (mu_bound _)) h
    (norm_nonneg _) (by positivity)


theorem divisor_estimate (d : Arithmetic.Cost.DivisorBound) {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ K : ℝ, 2 ≤ K → ∀ n : ℕ, (n:ℝ) ≤ 2*K → tau n ≤ D*K^ε := by
  obtain ⟨D,hD,h⟩ := d ε he
  refine ⟨D*(2:ℝ)^ε,by positivity,?_⟩
  intro K hk n hn
  have hp : 0 < K := by linarith
  by_cases h0 : n = 0
  · rw [h0,tau]
    simp
    positivity
  rw [mul_assoc,← Real.mul_rpow (by norm_num) hp.le]
  exact (h n (Nat.pos_of_ne_zero h0)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hn he.le) hD.le)

theorem dyadic_count (hk : 2 ≤ K) :
    boxCount K ≤ (1 + log K / log 2)^2 := by
  have h₀ : 1 ≤ ⌊K⌋₊ := Nat.le_floor (by push_cast; linarith)
  have he : (2:ℝ)^(Nat.log 2 ⌊K⌋₊) ≤ K :=
    (show (2:ℝ)^(Nat.log 2 ⌊K⌋₊) ≤ (⌊K⌋₊:ℝ) by
      exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt h₀)).trans
        (Nat.floor_le (by linarith))
  have hl := Real.log_le_log (by positivity) he
  rw [Real.log_pow] at hl
  have hb := (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr hl
  unfold boxCount
  apply pow_le_pow_left₀ (by positivity) _ 2
  push_cast
  linarith




/-- Summation over all u with the factor χ(u)/u. Coefficients may vary
with u arbitrarily, including the β(uv) of the dual sum. -/
theorem dual_bound (hk : 2 ≤ K) (hc : 1 ≤ C) (hr : 0 < R) (hl : 0 < l)
    (hq : 0 < q) (hql : (q:ℝ) ≤ l) (hs : l^(4/3:ℝ)*R ≤ K^(2/3:ℝ))
    (hz : l^2*R ≤ K) (hg : 0 < g)
    (vd : Differencing) (cf : FirstDerivative C) (hM : M = K ∨ M = 2-K)
    (ht : 0 < T) (htau : ∀ n : ℕ, (n:ℝ) ≤ 2*K → tau n ≤ T)
    {F G : ℕ → Pair → ℂ} {J : ℕ → ℕ → ℂ} {χ : ℕ → ℂ}
    (hf : ∀ u, Small (F u)) (hg' : ∀ u, Small (G u))
    (hJ : ∀ u n, ‖J u n‖ ≤ 1) (hχ : ∀ u, ‖χ u‖ ≤ 1) :
    ‖∑ u ∈ Aggregate.indices R, (χ u / u) * ∑ r ∈ domain q ⌊R/u⌋₊,
      if free q r ∧ primitive r then original M g (F u) (G u) (J u) r else 0‖ ≤
      (boxCount K * price K C T l R 1 1 / g) * Aggregate.Z^2 := by
  have hnn : 0 ≤ boxCount K * price K C T l R 1 1 / g :=
    div_nonneg (mul_nonneg (by unfold boxCount; positivity) (price_nonneg hk hc hl _ _ _ _))
      (by positivity)
  rw [sq Aggregate.Z,← mul_assoc]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (Aggregate.decay_sum (Aggregate.indices R))
    (mul_nonneg hnn Aggregate.Z_nonneg))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro u hu
  have H := separated_bound hk hc hr hl hq hql hs hz hu hg vd cf hM ht htau (hf u) (hg' u) (hJ u)
  rw [norm_mul,norm_div,Complex.norm_natCast]
  apply (mul_le_mul (div_le_div_of_nonneg_right (hχ u) (Nat.cast_nonneg _)) H
    (norm_nonneg _) (by positivity)).trans_eq
  simp only [price,Aggregate.decay,Nat.cast_one,Real.sqrt_one,div_eq_mul_inv,mul_inv]
  ring

end QuadraticTwists.MobiusBox
