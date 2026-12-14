import QuadraticTwists.Projection

/-!
# Two differences on a congruence lattice (§3)

We use integer coordinates (x,m), so y = Qm − x. The standard
van der Corput inequality and first derivative test are separate
universal premises. Their statements do not mention this phase.
-/
noncomputable section
namespace QuadraticTwists.Lattice
open Finset Real ComplexConjugate Projection
abbrev Pt := ℤ × ℤ
def Y (Q : ℤ) (p : Pt) := Q*p.2 - p.1
def InBox (Q : ℤ) (U V : ℝ) (p : Pt) : Prop :=
  U ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) < 2*U ∧ V ≤ (Y Q p : ℝ) ∧ (Y Q p : ℝ) < 2*V

def e (r : ℝ) := Complex.exp (r * Complex.I)

theorem e_diff (r s : ℝ) : e r * conj (e s) = e (r-s) := by
  unfold e
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_sub]
  ring

theorem e_norm (r : ℝ) : ‖e r‖ = 1 := Complex.norm_exp_ofReal_mul_I r

def step (d : Pt) (t : ℕ) (p : Pt) : Pt :=
  (p.1 + d.1*t, p.2 + d.2*t)
def both (s : Finset Pt) (d : Pt) (t : ℕ) :=
  s.filter fun p => step d t p ∈ s
def corr (f : Pt → ℂ) (d : Pt) (t : ℕ) (p : Pt) :=
  f (step d t p) * conj (f p)
def total (s : Finset Pt) (f : Pt → ℂ) (N : ℝ) :=
  ‖∑ p ∈ s, f p‖ / N

/-- Standard discrete van der Corput inequality with an invariant
weight of modulus at most one. The rectangle contains every translate
of the support by −t d for 0 ≤ t < H. -/
def Differencing : Prop :=
  ∀ (s : Finset Pt) (d : Pt) (w f : Pt → ℂ) (H : ℕ) (X Y N : ℝ),
    0 < H → 0 ≤ X → 0 ≤ Y → (X+1)*(Y+1) ≤ N →
    (∀ p ∈ s, ∀ t : ℕ, t < H →
      0 ≤ (p.1:ℝ) - d.1*t ∧ (p.1:ℝ) - d.1*t ≤ X ∧
      0 ≤ (p.2:ℝ) - d.2*t ∧ (p.2:ℝ) - d.2*t ≤ Y) →
    (∀ p, ‖w p‖ ≤ 1) → (∀ p, ‖f p‖ ≤ 1) →
    (∀ p t, w (step d t p) = w p) →
    total s (fun p => w p * f p) N ^ 2 ≤
      2 / H * (1 + ∑ h ∈ Ico 1 H, total (both s d h) (corr f d h) N)

/-- The classical first derivative test with phase in radians, on a
finite interval of consecutive integers. The derivative is between
λ and 1/8 and is nonincreasing on the convex hull. -/
def FirstDerivative (C : ℝ) : Prop :=
  ∀ (s : Finset ℤ) (g : ℝ → ℝ) (l : ℝ), 0 < l → l ≤ 1/8 →
    (∀ a ∈ s, ∀ b ∈ s, ∀ m : ℤ, a ≤ m → m ≤ b → m ∈ s) →
    (∀ a ∈ s, ∀ b ∈ s, ∀ t : ℝ, a ≤ t → t ≤ b →
      DifferentiableAt ℝ g t ∧ l ≤ deriv g t ∧ deriv g t ≤ 1/8) →
    (∀ a ∈ s, ∀ b ∈ s, ∀ t u : ℝ, a ≤ t → t ≤ u → u ≤ b →
      deriv g u ≤ deriv g t) →
    ‖∑ m ∈ s, e (g m)‖ ≤ C / l

/-- Elementary harmonic-sum estimate. -/
def Harmonic : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∑ h ∈ Ico 1 n, 1/(h:ℝ) ≤ 1 + log n

def d₁ : Pt := (1,0)
def d₂ (Q : ℤ) : Pt := (Q,1)

structure Data (s : Finset Pt) (Q : ℤ) (K U V D : ℝ) : Prop where
  box : ∀ p, p ∈ s ↔ InBox Q U V p
  q : 1 ≤ (Q:ℝ)
  k : 2 ≤ K
  u : 1 ≤ U
  v : U ≤ V
  D_eq : D = (U*V)^(3/2:ℝ) / (K*(Q:ℝ)^2)

variable {s : Finset Pt} {Q : ℤ} {K U V D C : ℝ}

def subbox (s : Finset Pt) (Q : ℤ) (h k : ℕ) :=
  both (both s d₁ h) (d₂ Q) k

def sectionAt (s : Finset Pt) (x : ℤ) :=
  (s.filter fun p => p.1 = x).image Prod.snd

theorem mem_section (s : Finset Pt) (x m : ℤ) :
    m ∈ sectionAt s x ↔ (x,m) ∈ s := by
  simp [sectionAt]

theorem mem_subbox (d : Data s Q K U V D) (h k : ℕ) (x m : ℤ) :
    (x,m) ∈ subbox s Q h k ↔
    U ≤ (x:ℝ) ∧ (x:ℝ)+Q*k+h < 2*U ∧
    V ≤ (Q:ℝ)*m-x-h ∧ (Q:ℝ)*m-x < 2*V := by
  have hq : (0:ℝ) ≤ Q * (k:ℝ) := mul_nonneg (by linarith [d.q]) (by positivity)
  have hh : (0:ℝ) ≤ h := by positivity
  simp only [subbox,both,mem_filter,d.box,InBox,Y,step,d₁,d₂]
  push_cast
  constructor
  · rintro ⟨⟨a,b⟩,c,e'⟩
    exact ⟨a.1,by linarith only [e'.2.1],by linarith only [b.2.2.1],a.2.2.2⟩
  · rintro ⟨a,b,c,f⟩
    repeat' first | constructor | linarith only [a,b,c,f,hq,hh]

theorem progression (d : Data s Q K U V D) (cf : FirstDerivative C)
    {h k : ℕ} (hh : 0 < (h:ℝ)) (hk : 0 < (k:ℝ)) (hd : (h:ℝ)*k ≤ D) (x : ℤ) :
    ‖∑ m ∈ sectionAt (subbox s Q h k) x,
      e (shifted (K-1) x Q h k m)‖ ≤ C / ((h:ℝ)*k/(128*D)) := by
  have hp := (mul_pos hh hk).trans_le hd
  have pq : (0:ℝ) < Q := by linarith [d.q]
  have pu : 0 < U := by linarith [d.u]
  have pv := pu.trans_le d.v
  have limits (a b : ℤ) (ha : a ∈ sectionAt (subbox s Q h k) x)
      (hb : b ∈ sectionAt (subbox s Q h k) x) (t : ℝ) (hat : a ≤ t) (htb : t ≤ b) :
      U ≤ (x:ℝ) ∧ (x:ℝ)+Q*k+h < 2*U ∧ V ≤ (Q:ℝ)*t-x-h ∧ (Q:ℝ)*t-x < 2*V := by
    rw [mem_section,mem_subbox d] at ha hb
    exact ⟨ha.1,ha.2.1,by linarith only [ha.2.2.1, mul_le_mul_of_nonneg_left hat pq.le],
      by linarith only [hb.2.2.2,mul_le_mul_of_nonneg_left htb pq.le]⟩
  apply cf _ _ _ (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
  · intro a ha b hb m ham hmb
    rw [mem_section,mem_subbox d]
    exact limits a b ha hb m (by exact_mod_cast ham) (by exact_mod_cast hmb)
  · intro a ha b hb t hat htb
    obtain ⟨hx,hx',hy,hy'⟩ := limits a b ha hb t hat htb
    obtain ⟨lo,hi,hi'⟩ := shifted_deriv_bounds d.k pq hh.le hk.le pu pv hx hy
      hx'.le hy'.le D d.D_eq hd
    exact ⟨(shifted_derivative (K-1) (pu.trans_le hx)
      (show (h:ℝ) < Q*t-x by linarith) hh.le (mul_pos pq hk).le).differentiableAt,
      lo,hi.trans hi'⟩
  · intro a ha b hb t u hat htu hub
    obtain ⟨hx,_,hy,_⟩ := limits a b ha hb t hat (htu.trans hub)
    exact shifted_deriv_anti (pu.trans_le hx) pq (by linarith [d.k])
      hh.le hk.le (by linarith) htu


def phaseAt (Q : ℤ) (K : ℝ) (p : Pt) := (K-1) * phase p.1 (Y Q p)
def xdiff (A : ℤ → ℂ) (h : ℕ) (x : ℤ) := A (x+h)*conj (A x)
def plain (A B : ℤ → ℂ) (Q : ℤ) (K : ℝ) (p : Pt) :=
  A p.1 * B (Y Q p) * e (phaseAt Q K p)
def after (A : ℤ → ℂ) (Q : ℤ) (K : ℝ) (h : ℕ) (p : Pt) :=
  xdiff A h p.1 * e (phaseAt Q K (step d₁ h p) - phaseAt Q K p)
def rowWeight (A : ℤ → ℂ) (Q : ℤ) (h k : ℕ) (x : ℤ) :=
  xdiff A h (x+Q*k) * conj (xdiff A h x)
def Bw (B : ℤ → ℂ) (Q : ℤ) (h : ℕ) (p : Pt) :=
  B (Y Q p-h)*conj (B (Y Q p))
def Cw (L : ℤ → ℂ) (Q : ℤ) (p : Pt) := L (Q*p.2)

theorem corr_one (A B : ℤ → ℂ) (h : ℕ) :
    corr (plain A B Q K) d₁ h = fun p => Bw B Q h p * after A Q K h p := by
  funext p
  simp only [corr,plain,Bw,after,xdiff,map_mul,← e_diff]
  have he : Y Q (step d₁ h p) = Y Q p - h := by unfold Y step d₁; dsimp; ring
  rw [he]
  simp only [step,d₁,one_mul]
  ring

theorem corr_two (A : ℤ → ℂ) (h k : ℕ) (p : Pt) :
    corr (after A Q K h) (d₂ Q) k p = rowWeight A Q h k p.1 *
      e (shifted (K-1) p.1 Q h k p.2) := by
  simp only [corr,after,map_mul,rowWeight]
  have he : (phaseAt Q K (step d₁ h (step (d₂ Q) k p)) -
            phaseAt Q K (step (d₂ Q) k p)) - (phaseAt Q K (step d₁ h p) - phaseAt Q K p) =
      shifted (K-1) p.1 Q h k p.2 := by
    unfold phaseAt shifted Y step d₁ d₂
    dsimp
    push_cast
    have hh : (Q:ℝ)*(p.2+k) - (p.1 + Q*(k:ℝ)) = Q*(p.2:ℝ)-p.1 := by ring
    simp only [zero_mul,add_zero,one_mul,sub_add_eq_sub_sub,hh]
    ring_nf
  rw [← he]
  conv_rhs => rw [← e_diff]
  simp only [step,d₂]
  ring

theorem card_x (d : Data s Q K U V D) {t : Finset Pt} (sub : t ⊆ s) :
    ((t.image Prod.fst).card : ℝ) ≤ 3*U := by
  have hu : 1 ≤ U := d.u
  have h : t.image Prod.fst ⊆ Icc (0:ℤ) ⌊2*U⌋ := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b,_⟩ := (d.box p).mp (sub hp)
    refine mem_Icc.mpr ⟨?_,Int.le_floor.mpr b.le⟩
    exact_mod_cast (show (0:ℝ) ≤ p.1 by linarith)
  have hc : (0:ℤ) ≤ ⌊2*U⌋ := Int.floor_nonneg.mpr (by linarith)
  refine le_trans (Nat.cast_le.mpr (card_le_card h)) ?_
  rw [Int.card_Icc,sub_zero,← Int.cast_natCast (R := ℝ),Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.floor_le (2*U)]

theorem fibre_sum (t : Finset Pt) (x : ℤ) (f : Pt → ℂ) :
    ∑ p ∈ t.filter (fun p => p.1 = x), f p =
    ∑ m ∈ sectionAt t x, f (x,m) := by
  unfold sectionAt
  rw [sum_image]
  · apply sum_congr rfl
    intro p hp
    rw [← (mem_filter.mp hp).2]
  · intro a ha b hb h
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) h

def bounded (A : ℤ → ℂ) := ∀ x, ‖A x‖ ≤ 1
theorem xd_le {A : ℤ → ℂ} (hA : bounded A) (h : ℕ) (x : ℤ) : ‖xdiff A h x‖ ≤ 1 := by
  rw [xdiff,norm_mul,RCLike.norm_conj]
  exact mul_le_one₀ (hA _) (norm_nonneg _) (hA _)

theorem twice (d : Data s Q K U V D) (cf : FirstDerivative C) (hc : 0 < C)
    {A : ℤ → ℂ} (hA : bounded A)
    {h k : ℕ} (hh : 0 < (h:ℝ)) (hk : 0 < (k:ℝ)) (hd : (h:ℝ)*k ≤ D) :
    ‖∑ p ∈ subbox s Q h k, corr (after A Q K h) (d₂ Q) k p‖ ≤
      3*U * (C / ((h:ℝ)*k/(128*D))) := by
  let t := subbox s Q h k
  have sub : t ⊆ s := (filter_subset _ _).trans (filter_subset _ _)
  have hD := (mul_pos hh hk).trans_le hd
  rw [← sum_fiberwise_of_maps_to (s := t) (g := Prod.fst) (t := t.image Prod.fst)
        (fun i hi => mem_image_of_mem _ hi)]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (card_x d sub)
      (by positivity : 0 ≤ C / ((h:ℝ)*k/(128*D))))
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro x _
  rw [fibre_sum]
  simp only [corr_two, ← mul_sum]
  rw [norm_mul]
  have hw : ‖rowWeight A Q h k x‖ ≤ 1 := by
    rw [rowWeight,norm_mul,RCLike.norm_conj]
    exact mul_le_one₀ (xd_le hA h _) (norm_nonneg _) (xd_le hA h _)
  exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans (progression d cf hh hk hd x)


def N (Q : ℤ) (U V : ℝ) := 24 * U * V / Q

def S (s : Finset Pt) (Q : ℤ) (K : ℝ) (A B L : ℤ → ℂ) :=
  ∑ p ∈ s, Cw L Q p * plain A B Q K p

def r (s : Finset Pt) (Q : ℤ) (K U V : ℝ) (A B : ℤ → ℂ) (h : ℕ) :=
  total (both s d₁ h) (corr (plain A B Q K) d₁ h) (N Q U V)

theorem support (d : Data s Q K U V D) (pq : (Q:ℝ) ≤ 4*V) :
    (2*U+1)*(4*V/Q+1) ≤ N Q U V := by
  have hq : (0:ℝ) < Q := by linarith [d.q]
  have hu := d.u
  have hv := d.v
  have pv : 0 < V := by linarith
  calc
    _ ≤ (3*U)*(8*V/Q) := mul_le_mul (by linarith)
      (by rw [show 8*V/Q = 4*V/Q+4*V/Q by ring]; exact add_le_add le_rfl ((le_div_iff₀ hq).mpr (by linarith))) (by positivity) (by linarith)
    _ = _ := by unfold N; ring

theorem mlim (d : Data s Q K U V D) {p : Pt} (hp : p ∈ s) :
    U ≤ (p.1:ℝ) ∧ (p.1:ℝ) ≤ 2*U ∧ U ≤ (Q:ℝ)*p.2 ∧ (p.2:ℝ) ≤ 4*V/Q := by
  obtain ⟨a,b,c,f⟩ := (d.box p).mp hp
  unfold Y at c f
  push_cast at c f
  exact ⟨a,b.le,by linarith [d.u,d.v],(le_div_iff₀ (by linarith [d.q])).mpr
    (by linarith [d.v])⟩

theorem first (d : Data s Q K U V D) (vd : Differencing) (pq : (Q:ℝ) ≤ 4*V)
    {A B L : ℤ → ℂ} (hA : bounded A) (hB : bounded B) (hL : bounded L)
    {H : ℕ} (ph : 1 ≤ H) (lh : (H:ℝ) ≤ U) :
    (‖S s Q K A B L‖ / N Q U V)^2 ≤
      2/H * (1 + ∑ h ∈ Ico 1 H, r s Q K U V A B h) := by
  have pu : 0 < U := by linarith [d.u]
  have pv := pu.trans_le d.v
  have hq : (0:ℝ) < Q := by linarith [d.q]
  apply vd s d₁ (Cw L Q) (plain A B Q K) H _ _ _ ph (by positivity : 0 ≤ 2*U)
    (by positivity : 0 ≤ 4*V/Q) (support d pq)
  · intro p hp t ht
    obtain ⟨a,b,c,f⟩ := mlim d hp
    have ht' : (t:ℝ) < H := by exact_mod_cast ht
    have hm := nonneg_of_mul_nonneg_right (pu.le.trans c) hq
    simp only [d₁, Int.cast_one,Int.cast_zero,one_mul,zero_mul,sub_zero]
    exact ⟨by linarith,by linarith [(Nat.cast_nonneg (α := ℝ) t)],hm,f⟩
  · exact fun _ => hL _
  · intro p
    rw [plain,norm_mul,e_norm,mul_one,norm_mul]
    exact mul_le_one₀ (hA _) (norm_nonneg _) (hB _)
  · intro p t
    simp [Cw,step,d₁]


theorem second (d : Data s Q K U V D) (vd : Differencing) (cf : FirstDerivative C)
    (hc : 0 < C) (harm : Harmonic) (pq : (Q:ℝ) ≤ 4*V)
    {A B : ℤ → ℂ} (hA : bounded A) (hB : bounded B)
    {h J : ℕ} (ph : 0 < (h:ℝ)) (pj : 1 ≤ J) (lj : (Q:ℝ)*J ≤ U)
    (hj : (h:ℝ)*J ≤ D) :
    (r s Q K U V A B h)^2 ≤
      2/J * (1 + (16*C*Q*D/V)*(1/h)*(1+log J)) := by
  have pu : 0 < U := by linarith [d.u]
  have pv := pu.trans_le d.v
  have hq : (0:ℝ) < Q := by linarith [d.q]
  have hj' : 0 < (J:ℝ) := by exact_mod_cast pj
  have hd := (mul_pos ph hj').trans_le hj
  unfold r
  rw [corr_one]
  refine le_trans (vd (both s d₁ h) (d₂ Q) (Bw B Q h) (after A Q K h) J _ _ _ pj
    (by positivity : 0 ≤ 2*U) (by positivity : 0 ≤ 4*V/Q) (support d pq) ?_ ?_ ?_ ?_) ?_
  · intro p hp t ht
    obtain ⟨a,b,c,f⟩ := mlim d (mem_filter.mp hp).1
    have ht' : (t:ℝ) ≤ J := by exact_mod_cast ht.le
    have hqt := (mul_le_mul_of_nonneg_left ht' hq.le).trans lj
    simp only [d₂,Int.cast_one,one_mul]
    exact ⟨by linarith,by linarith [mul_nonneg hq.le (Nat.cast_nonneg (α := ℝ) t)],
      sub_nonneg.mpr (le_of_mul_le_mul_left (hqt.trans c) hq),
      by linarith [Nat.cast_nonneg (α := ℝ) t]⟩
  · intro p
    rw [Bw,norm_mul,RCLike.norm_conj]
    exact mul_le_one₀ (hB _) (norm_nonneg _) (hB _)
  · intro p
    rw [after,norm_mul,e_norm,mul_one]
    exact xd_le hA h _
  · intro p t
    have hy : Y Q (step (d₂ Q) t p) = Y Q p := by unfold Y step d₂; dsimp; ring
    simp only [Bw,hy]
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add le_rfl
    apply le_trans _ (mul_le_mul_of_nonneg_left (harm J pj)
      (by positivity : 0 ≤ (16*C*Q*D/V)*(1/h)))
    rw [mul_sum]
    apply sum_le_sum
    intro k hk
    obtain ⟨k1,kj⟩ := mem_Ico.mp hk
    have pk : 0 < (k:ℝ) := by exact_mod_cast k1
    have kD := (mul_le_mul_of_nonneg_left (show (k:ℝ) ≤ J by exact_mod_cast kj.le) ph.le).trans hj
    apply le_trans (div_le_div_of_nonneg_right (twice d cf hc hA ph pk kD)
      (by unfold N; positivity : 0 ≤ N Q U V))
    unfold N
    exact le_of_eq (by field_simp; ring)


/-- Cauchy on the first shift average, retaining its diagonal separately. -/
theorem combine {H J : ℕ} {z b : ℝ} (f : ℕ → ℝ) (hb : 0 ≤ b)
    (ph : 1 ≤ H) (pj : 1 ≤ J) (harm : Harmonic)
    (a : z^2 ≤ 2/H * (1 + ∑ h ∈ Ico 1 H, f h))
    (g : ∀ h ∈ Ico 1 H, (f h)^2 ≤ 2/J * (1+b*(1/h)*(1+log J))) :
    z^4 ≤ 8/(H:ℝ)^2 + 16/J + 16*b/(H*J)*(1+log H)*(1+log J) := by
  have hp : (0:ℝ) < H := by exact_mod_cast ph
  have jp : (0:ℝ) < J := by exact_mod_cast pj
  have hn : 0 ≤ 1+log J := by
    have := log_nonneg (by exact_mod_cast pj : 1 ≤ (J:ℝ))
    linarith
  have hcard : ((Ico 1 H).card:ℝ) ≤ H := by
    exact_mod_cast (show (Ico 1 H).card ≤ H by rw [Nat.card_Ico]; omega)
  have av : (∑ h ∈ Ico 1 H, f h)^2 ≤ H*(2/J*(H+b*(1+log H)*(1+log J))) := by
    have cs := sum_mul_sq_le_sq_mul_sq (Ico 1 H) (fun _ => (1:ℝ)) f
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
    apply cs.trans
    apply mul_le_mul hcard _ (sum_nonneg fun _ _ => sq_nonneg _) hp.le
    apply (sum_le_sum g).trans
    rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,
      ← sum_mul,← mul_sum]
    exact mul_le_mul_of_nonneg_left (add_le_add hcard
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (harm H ph) hb) hn))
      (by positivity)
  rw [show z^4 = (z^2)^2 by ring]
  refine (pow_le_pow_left₀ (sq_nonneg _) a 2).trans ?_
  rw [mul_pow]
  let m := ∑ h ∈ Ico 1 H, f h
  have h0 : (1+m)^2 ≤ 2*(1+H*(2/J*(H+b*(1+log H)*(1+log J)))) := by
    change m^2 ≤ _ at av
    linarith only [sq_nonneg (1-m),av]
  apply (mul_le_mul_of_nonneg_left h0 (sq_nonneg (2/(H:ℝ)))).trans
  exact le_of_eq (by field_simp; ring)


def scale (K q U V : ℝ) :=
  (U*V)^(1/2:ℝ) / (K^(1/3:ℝ)*q^(2/3:ℝ))

theorem scale_eq (d : Data s Q K U V D) : scale K Q U V ^ 3 = D := by
  have pu : 0 < U := by linarith [d.u]
  have pv := pu.trans_le d.v
  have hq : (0:ℝ) < Q := by linarith [d.q]
  have hk : 0 < K := by linarith [d.k]
  rw [scale,div_pow,mul_pow,← Real.rpow_mul_natCast (by positivity),
      ← Real.rpow_mul_natCast hk.le,← Real.rpow_mul_natCast hq.le,d.D_eq]
  norm_num [show (1/2:ℝ) * 3 = 3/2 by norm_num,show (1/3:ℝ)*3=1 by norm_num,
    show (2/3:ℝ)*3 = 2 by norm_num]

theorem scale_le (d : Data s Q K U V D) (v : V ≤ K^(2/3:ℝ)*(Q:ℝ)^(1/3:ℝ)) :
    Q * scale K Q U V ^ 2 ≤ U := by
  have pu : 0 < U := by linarith [d.u]
  have pv := pu.trans_le d.v
  have hq : (0:ℝ) < Q := by linarith [d.q]
  have hk : 0 < K := by linarith [d.k]
  rw [scale,div_pow,mul_pow,← Real.rpow_mul_natCast (by positivity),
      ← Real.rpow_mul_natCast hk.le,← Real.rpow_mul_natCast hq.le]
  push_cast
  rw [show (1/2:ℝ) * 2 = 1 by norm_num,Real.rpow_one,show (1/3:ℝ)*2=2/3 by norm_num,
    show (2/3:ℝ)*2 = 1/3+1 by norm_num,Real.rpow_add_one hq.ne']
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left v (show 0 ≤ (Q:ℝ)*U by positivity)]

theorem log_bound {X : ℝ} (hx : 1 ≤ X) (hu : X ≤ U) :
    1+log X ≤ 2*log (2*U) := by
  rw [Real.log_mul (by norm_num) (by linarith)]
  linarith [Real.log_two_gt_d9,Real.log_nonneg hx,Real.log_le_log (by linarith) hu]

theorem optimize {H J : ℕ} {z q Z : ℝ}
    (hc : 1 ≤ C) (_pu : 1 ≤ U) (pv : U ≤ V) (pq : 1 ≤ q)
    (hz : 1 ≤ Z) (he : D = Z^3) (hu : q*Z^2 ≤ U)
    (hH : H = ⌊Z⌋₊) (hJ : J = ⌊Z^2⌋₊)
    (bound : z^4 ≤ 8/(H:ℝ)^2 + 16/J +
      16*(16*C*q*D/V)/(H*J)*(1+log H)*(1+log J)) :
    z^4 ≤ (10*C)^4 * log (2*U)^2 / Z^2 := by
  have pz : 0 < Z := by linarith
  have pc : 0 < C := by linarith
  have P : 0 < q := by linarith
  have hv : 0 < V := by linarith
  have z2 : 1 ≤ Z^2 := one_le_pow₀ hz
  have h1 : 1 ≤ (H:ℝ) := by
    rw [hH]; exact_mod_cast (Nat.le_floor (by simpa using hz) : 1 ≤ ⌊Z⌋₊)
  have j1 : 1 ≤ (J:ℝ) := by
    rw [hJ]; exact_mod_cast (Nat.le_floor (by simpa using z2) : 1 ≤ ⌊Z^2⌋₊)
  have ph : 0 < (H:ℝ) := by linarith
  have pj : 0 < (J:ℝ) := by linarith
  have zh : Z ≤ 2*H := by rw [hH] at *; linarith only [h1,Nat.lt_floor_add_one Z]
  have zj : Z^2 ≤ 2*J := by rw [hJ] at *; linarith only [j1,Nat.lt_floor_add_one (Z^2)]
  have zu : Z^2 ≤ U := (le_mul_of_one_le_left (sq_nonneg Z) pq).trans hu
  have uh : (H:ℝ) ≤ U := by
    rw [hH]; exact (Nat.floor_le pz.le).trans (by nlinarith only [zu,hz])
  have uj : (J:ℝ) ≤ U := by rw [hJ]; exact (Nat.floor_le (sq_nonneg Z)).trans zu
  have hd : D ≤ 4*H*J := by
    rw [he]; linarith only [mul_le_mul zh zj (sq_nonneg _) (by positivity)]
  have b1 : 8/(H:ℝ)^2 ≤ 32/Z^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [pow_le_pow_left₀ pz.le zh 2]
  have b2 : 16/(J:ℝ) ≤ 32/Z^2 := by
    rw [div_le_div_iff₀ pj (by positivity)]
    linarith only [zj]
  have b3 : 16*(16*C*q*D/V)/(H*J) ≤ 1024*C/Z^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),← mul_div_assoc,div_mul_eq_mul_div,
      div_le_iff₀ hv]
    have hh := mul_le_mul (hu.trans pv) hd (show 0 ≤ D by rw [he]; positivity) hv.le
    linarith only [mul_le_mul_of_nonneg_left hh pc.le]
  have l := log_bound h1 uh
  have m := log_bound j1 uj
  have ln := Real.log_nonneg h1
  have jn := Real.log_nonneg j1
  have l0 : 1 ≤ 2*log (2*U) := by linarith
  have l1 : 0 ≤ 2*log (2*U) := by linarith
  have b4 := mul_le_mul (mul_le_mul b3 l (by linarith only [ln]) (by positivity))
    m (by linarith only [jn]) (by positivity)
  apply bound.trans
  apply (add_le_add (add_le_add b1 b2) b4).trans
  have hpow : C ≤ C^4 := le_self_pow₀ hc (by decide)
  have nl : 1 ≤ (2*log (2*U))^2 := one_le_pow₀ l0
  have nl' := one_le_mul_of_one_le_of_one_le hc nl
  field_simp
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [nl',mul_le_mul_of_nonneg_right hpow (sq_nonneg (log (2*U)))]


theorem fourth (d : Data s Q K U V D) (vd : Differencing) (cf : FirstDerivative C)
    (hc : 1 ≤ C) (harm : Harmonic) (pq : (Q:ℝ) ≤ 4*V)
    (v : V ≤ K^(2/3:ℝ)*(Q:ℝ)^(1/3:ℝ))
    {A B L : ℤ → ℂ} (hA : bounded A) (hB : bounded B) (hL : bounded L) :
    (‖S s Q K A B L‖ / N Q U V)^4 ≤
      (10*C)^4 * log (2*U)^2 / (scale K Q U V)^2 := by
  let Z := scale K Q U V
  have pu : 0 < U := by linarith [d.u]
  have pv := pu.trans_le d.v
  have P : (0:ℝ) < Q := by linarith [d.q]
  have pk : 0 < K := by linarith [d.k]
  have pz : 0 < Z := by unfold Z scale; positivity
  have pc : 0 < C := by linarith
  have he : D = Z^3 := (scale_eq d).symm
  have hu : Q * Z^2 ≤ U := scale_le d v
  by_cases hz : 1 ≤ Z
  · let H := ⌊Z⌋₊
    let J := ⌊Z^2⌋₊
    have z2 : 1 ≤ Z^2 := one_le_pow₀ hz
    have ph : 1 ≤ H := Nat.le_floor (by simpa using hz)
    have pj : 1 ≤ J := Nat.le_floor (by simpa using z2)
    have zh : (H:ℝ) ≤ Z := Nat.floor_le pz.le
    have zj : (J:ℝ) ≤ Z^2 := Nat.floor_le (sq_nonneg _)
    have lj := (mul_le_mul_of_nonneg_left zj P.le).trans hu
    have zu : Z^2 ≤ U := (le_mul_of_one_le_left (sq_nonneg Z) d.q).trans hu
    have lh := zh.trans (show Z ≤ U by nlinarith only [zu,hz])
    have hd : 0 < D := by rw [he]; positivity
    apply optimize (H := H) (J := J) hc d.u d.v d.q hz he hu rfl rfl
    apply combine _ (by positivity) ph pj harm (first d vd pq hA hB hL ph lh)
    intro h hh
    obtain ⟨h1,h2⟩ := mem_Ico.mp hh
    have nh : 0 < (h:ℝ) := by exact_mod_cast h1
    apply second d vd cf pc harm pq hA hB nh pj lj
    have hZ := (show (h:ℝ) ≤ H by exact_mod_cast h2.le).trans zh
    rw [he]
    exact (mul_le_mul hZ zj (by positivity) pz.le).trans_eq (by ring)
  · have hf := first d vd pq hA hB hL (H := 1) le_rfl (by simpa using d.u)
    simp at hf
    rw [show ∀ z : ℝ, z^4 = (z^2)^2 by intro z; ring]
    apply (pow_le_pow_left₀ (sq_nonneg _) hf 2).trans
    apply (le_div_iff₀ (by positivity : 0 < Z^2)).mpr
    have hm := log_bound d.u le_rfl
    have hlog : (1/2:ℝ) ≤ log (2*U) := by linarith [Real.log_nonneg d.u]
    have hs := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10)
        (show 10 ≤ 10*C by linarith) 4)
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hlog 2) (by positivity) (by positivity)
    linarith only [hs,pow_le_pow_left₀ pz.le (le_of_not_ge hz) 2]



theorem harmonic_bound : Harmonic := by
  suffices hh : ∀ n : ℕ, 2 ≤ n → ∑ h ∈ Ico 1 n, 1/(h:ℝ) ≤ 1 + log ((n:ℝ)-1) by
    intro n hn
    by_cases he : n = 1
    · subst n; simp
    have hn' : 2 ≤ n := by omega
    exact (hh n hn').trans (add_le_add le_rfl (Real.log_le_log
      (by have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn'
          linarith) (by linarith)))
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num [show Ico 1 (2:ℕ) = {1} by decide]
  | succ n hn ih =>
    rw [sum_Ico_succ_top (by omega : 1 ≤ n),Nat.cast_succ,add_sub_cancel_right]
    have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    have pn : (0:ℝ) < n := by linarith
    have pm : (0:ℝ) < n-1 := by linarith
    have hl := Real.log_le_sub_one_of_pos (div_pos pm pn)
    rw [Real.log_div pm.ne' pn.ne',sub_div,div_self pn.ne'] at hl
    linarith only [ih,hl]

theorem normalized (d : Data s Q K U V D) (vd : Differencing) (cf : FirstDerivative C)
    (hc : 1 ≤ C) (v : V ≤ K^(2/3:ℝ)*(Q:ℝ)^(1/3:ℝ))
    {A B L : ℤ → ℂ} (hA : bounded A) (hB : bounded B) (hL : bounded L) :
    ‖S s Q K A B L‖ ≤ (10*C * √(log (2*U)) / √(scale K Q U V)) * N Q U V := by
  have pu : 0 < U := by linarith [d.u]
  have pv := pu.trans_le d.v
  have P : (0:ℝ) < Q := by linarith [d.q]
  have pk : 0 < K := by linarith [d.k]
  have pc : 0 < C := by linarith
  have pl : 0 ≤ log (2*U) := Real.log_nonneg (by linarith [d.u])
  have pz : 0 < scale K Q U V := by unfold scale; positivity
  have pn : 0 < N Q U V := by unfold N; positivity
  by_cases he : s = ∅
  · simp only [he,S,sum_empty,norm_zero]
    positivity
  have pq : (Q:ℝ) ≤ 4*V := by
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr he
    obtain ⟨a,b,c,f⟩ := mlim d hp
    have hm := pos_of_mul_pos_right (pu.trans_le c) P.le
    have hm' : 1 ≤ p.2 := by
      have : 0 < p.2 := by exact_mod_cast hm
      omega
    exact (le_div_iff₀ P).mp
      ((show (1:ℝ) ≤ p.2 by exact_mod_cast hm').trans f) |>.trans' (by simp)
  rw [← div_le_iff₀ pn]
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  apply (fourth d vd cf hc harmonic_bound pq v hA hB hL).trans
  rw [div_pow, mul_pow (10*C)]
  simp only [show ∀ x : ℝ, (√x)^4 = ((√x)^2)^2 by intro x;ring,Real.sq_sqrt pl, Real.sq_sqrt pz.le, le_refl]

theorem explicit_scale (d : Data s Q K U V D) :
    (10*C * √(log (2*U)) / √(scale K Q U V)) * N Q U V =
    240*C * K^(1/6:ℝ) * (Q:ℝ)^(-(2/3):ℝ) * (U*V)^(3/4:ℝ) * √(log (2*U)) := by
  have pu : 0 < U := by linarith [d.u]
  have pv := pu.trans_le d.v
  have pq : (0:ℝ) < Q := by linarith [d.q]
  have pk : 0 < K := by linarith [d.k]
  have px := mul_pos pu pv
  rw [Real.sqrt_eq_rpow (scale K Q U V),scale,N]
  rw [Real.div_rpow (by positivity) (by positivity),Real.mul_rpow (show 0 ≤ K^(1/3:ℝ) by positivity) (by positivity),
      ← Real.rpow_mul px.le,← Real.rpow_mul pk.le,← Real.rpow_mul pq.le]
  norm_num [show (1/2:ℝ) * (1/2) = 1/4 by norm_num,show (1/3:ℝ)*(1/2)=1/6 by norm_num,
    show (2/3:ℝ)*(1/2) = 1/3 by norm_num]
  have he : (Q:ℝ)^(1/3:ℝ) = (Q:ℝ)^(-(2/3):ℝ)*Q := by
    rw [← Real.rpow_add_one pq.ne',show (-(2/3):ℝ)+1 = 1/3 by norm_num]
  have hf : (U*V)^(1/4:ℝ)*(U*V)^(3/4:ℝ) = U*V := by
    rw [← Real.rpow_add px,show (1/4:ℝ)+3/4=1 by norm_num,Real.rpow_one]
  rw [he]
  field_simp
  convert (congrArg (fun t => 240*C*K^(1/6:ℝ)*(Q:ℝ)^(-(2/3):ℝ)*Q*√(log (2*U))*t) hf.symm) using 1 <;> ring_nf


theorem unweighted (d : Data s Q K U V D) (vd : Differencing) (cf : FirstDerivative C)
    (hc : 1 ≤ C) (v : V ≤ K^(2/3:ℝ)*(Q:ℝ)^(1/3:ℝ))
    {A B L : ℤ → ℂ} (hA : bounded A) (hB : bounded B) (hL : bounded L) :
    ‖S s Q K A B L‖ ≤
      240*C * K^(1/6:ℝ) * (Q:ℝ)^(-(2/3):ℝ) * (U*V)^(3/4:ℝ) * √(log (2*U)) :=
  (normalized d vd cf hc v hA hB hL).trans_eq (explicit_scale d)

def W (s : Finset Pt) (Q : ℤ) (K : ℝ) (A B L : ℤ → ℂ) :=
  ∑ p ∈ s, (Cw L Q p * plain A B Q K p) /
    ((((p.1:ℝ)*Y Q p)^(1/4:ℝ):ℝ):ℂ)

def damp (X : ℝ) (A : ℤ → ℂ) (x : ℤ) : ℂ :=
  if X ≤ (x:ℝ) then A x * ((X^(1/4:ℝ)/(x:ℝ)^(1/4:ℝ):ℝ):ℂ) else 0

theorem bounded_damp {X : ℝ} (hx : 0 < X) {A : ℤ → ℂ} (hA : bounded A) :
    bounded (damp X A) := by
  intro x
  unfold damp
  split_ifs with h
  · have hxx := hx.trans_le h
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact mul_le_one₀ (hA _) (by positivity)
      ((div_le_one (by positivity)).mpr (Real.rpow_le_rpow hx.le h (by norm_num)))
  · simp


theorem weighted (d : Data s Q K U V D) (vd : Differencing) (cf : FirstDerivative C)
    (hc : 1 ≤ C) (v : V ≤ K^(2/3:ℝ)*(Q:ℝ)^(1/3:ℝ))
    {A B L : ℤ → ℂ} (hA : bounded A) (hB : bounded B) (hL : bounded L) :
    ‖W s Q K A B L‖ ≤
      240*C * K^(1/6:ℝ) * (Q:ℝ)^(-(2/3):ℝ) * (U*V)^(1/2:ℝ) * √(log (2*U)) := by
  have pu : 0 < U := by linarith [d.u]
  have pv := pu.trans_le d.v
  have hw : S s Q K (damp U A) (damp V B) L =
      W s Q K A B L * (((U*V)^(1/4:ℝ):ℝ):ℂ) := by
    rw [W,S,sum_mul]
    apply sum_congr rfl
    intro p hp
    obtain ⟨a,b,c,f⟩ := (d.box p).mp hp
    simp only [plain,damp,if_pos a,if_pos c,
      Real.mul_rpow (pu.le.trans a) (pv.le.trans c), Real.mul_rpow pu.le pv.le,
      Complex.ofReal_mul,Complex.ofReal_div,div_eq_mul_inv,mul_inv_rev, Complex.ofReal_inv]
    ac_rfl
  have hb := unweighted d vd cf hc v (bounded_damp pu hA) (bounded_damp pv hB) hL
  rw [hw,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)] at hb
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (U*V)^(1/4:ℝ))
  apply hb.trans_eq
  rw [show (U*V)^(3/4:ℝ) = (U*V)^(1/2:ℝ)*(U*V)^(1/4:ℝ) by
    rw [← Real.rpow_add (mul_pos pu pv),show (1/2:ℝ)+1/4=3/4 by norm_num]]
  ring


theorem negative_phase (Q : ℤ) (K : ℝ) (p : Pt) :
    e (phaseAt Q (2-K) p) = conj (e (phaseAt Q K p)) := by
  unfold e phaseAt
  rw [← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal]
  push_cast
  congr 1
  ring

theorem bound_conj {A : ℤ → ℂ} (hA : bounded A) : bounded (fun x => conj (A x)) := by
  intro x
  simpa using hA x

/-- Both phase signs in Lemma 3.1. Using M = 2−K makes M−1 = −(K−1). -/
theorem trilinear (d : Data s Q K U V D) (vd : Differencing) (cf : FirstDerivative C)
    (hc : 1 ≤ C) (v : V ≤ K^(2/3:ℝ)*(Q:ℝ)^(1/3:ℝ))
    {A B L : ℤ → ℂ} (hA : bounded A) (hB : bounded B) (hL : bounded L)
    {M : ℝ} (sign : M = K ∨ M = 2-K) :
    ‖S s Q M A B L‖ ≤
      240*C * K^(1/6:ℝ) * (Q:ℝ)^(-(2/3):ℝ) * (U*V)^(3/4:ℝ) * √(log (2*U)) ∧
    ‖W s Q M A B L‖ ≤
      240*C * K^(1/6:ℝ) * (Q:ℝ)^(-(2/3):ℝ) * (U*V)^(1/2:ℝ) * √(log (2*U)) := by
  rcases sign with rfl|rfl
  · exact ⟨unweighted d vd cf hc v hA hB hL,weighted d vd cf hc v hA hB hL⟩
  · have hs := unweighted d vd cf hc v (bound_conj hA) (bound_conj hB) (bound_conj hL)
    have hw := weighted d vd cf hc v (bound_conj hA) (bound_conj hB) (bound_conj hL)
    constructor
    · apply le_trans _ hs
      apply le_of_eq
      conv_rhs => rw [← RCLike.norm_conj]
      simp [S,Cw,plain,negative_phase]
    · apply le_trans _ hw
      apply le_of_eq
      conv_rhs => rw [← RCLike.norm_conj]
      simp [W,Cw,plain,negative_phase]


/-- Every point of the congruence lattice has exactly one m-coordinate. -/
theorem unique_coordinate {x y : ℤ} (hq : 1 ≤ (Q:ℝ)) (h : Q ∣ x+y) :
    ∃! m : ℤ, Y Q (x,m) = y := by
  obtain ⟨m,hm⟩ := h
  refine ⟨m,?_,?_⟩
  · simp only [Y]
    linarith
  · intro n hn
    simp only [Y] at hn
    have nz : Q ≠ 0 := by
      intro eq
      norm_num [eq] at hq
    exact mul_left_cancel₀ nz (by linarith)

/-- The finite box exists for real endpoints. No integrality or rounding
assumptions on U,V are needed. -/
theorem box_exists (q : 1 ≤ (Q:ℝ)) (k : 2 ≤ K) (u : 1 ≤ U) (v : U ≤ V) :
    ∃ t : Finset Pt, Data t Q K U V ((U*V)^(3/2:ℝ)/(K*(Q:ℝ)^2)) := by
  classical
  let t := (Icc (0:ℤ) ⌊2*U⌋ ×ˢ Icc (0:ℤ) ⌊4*V/Q⌋)
  refine ⟨t.filter (InBox Q U V),⟨?_,q,k,u,v,rfl⟩⟩
  intro p
  rw [mem_filter]
  apply and_iff_right_of_imp
  rintro ⟨a,b,c,f⟩
  unfold Y at c f
  push_cast at c f
  have pq : (0:ℝ) < Q := by linarith
  have hm : 0 ≤ (p.2:ℝ) := nonneg_of_mul_nonneg_right (by linarith) pq
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨by exact_mod_cast (show 0 ≤ (p.1:ℝ) by linarith),
    Int.le_floor.mpr b.le⟩,mem_Icc.mpr ⟨by exact_mod_cast hm,
    Int.le_floor.mpr ((le_div_iff₀ pq).mpr (by linarith))⟩⟩

end QuadraticTwists.Lattice

