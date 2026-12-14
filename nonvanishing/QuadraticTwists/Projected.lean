import QuadraticTwists.Density

/-! # From the separate moments of §14 to the actual pair of twists

The prime and semiprime polynomials use (14.6). The two statistics
are the sharp mollifiers of §§10 and 12. All analytic obligations
below are evaluated on these fixed functions.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint
open Filter Topology Real Finset Sieve Projection

def first (R : Pair) : Instance := ⟨R.F,R.D₁,R.X⟩
def second (R : Pair) : Instance := ⟨R.F,R.D₂,R.Y⟩
def time (X : ℝ) (p : ℕ) := log (p:ℝ) / log X
def Region (t u : ℝ) : Prop :=
  (1/2 < t ∧ t < u ∧ u ≤ 1) ∨
  (1/100 ≤ t ∧ t ≤ 1/2 ∧ 1 < u ∧ u ≤ 3/2) ∨
  (1/4 < t ∧ t ≤ 1/2 ∧ 3/4 < u ∧ u ≤ 1)

theorem support {t u : ℝ} (h : Region t u) :
    1/100 ≤ t ∧ t < u ∧ u ≤ 3/2 ∧ t+u ≤ 2 := by
  rcases h with ⟨h1,h2,h3⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩ <;>
    constructor <;> try linarith
  all_goals exact ⟨by linarith,by linarith,by linarith⟩

/-- Any fixed length exponent in the projection argument.
The numerical application in §15 specializes this to Projection.θ. -/
class DetectorLength where
  a : ℝ
  pos : 0 < a
  lt : a < 1/3

instance (priority := low) fixedLength : DetectorLength :=
  ⟨θ, by norm_num [θ], by norm_num [θ]⟩

section
variable [dl : DetectorLength]

def primesPart (J : Instance) (i : Fin J.F.d) :=
  let X := K J ^ dl.a
  ∑ p ∈ primes (X^2), if 1/100 ≤ time X p ∧ time X p ≤ 3/2
    then alpha J.D p * b₁ (time X p) * eigen J.F i p else 0

open scoped Classical in
def semi (J : Instance) (i : Fin J.F.d) :=
  let X := K J ^ dl.a
  ∑ p ∈ primes (X^2), ∑ r ∈ primes (X^2),
    if Region (time X p) (time X r)
    then alpha J.D (p*r) * b₂ (time X p) (time X r) * eigen J.F i (p*r) else 0

def U (J : Instance) (i : Fin J.F.d) := primesPart J i + semi J i

def V (J : Instance) (P : Finset ℕ) := (box J P dl.a).value

def row (R : Pair) (μ : Law R.F.d) (P : Finset ℕ) : Row :=
  ⟨R.F.d,μ,V (first R) P,V (second R) P,
    fun i => 2 + U (first R) i + U (second R) i⟩

variable {n : ℕ} (ν : Law n) (v w x y : Fin n → ℝ)

omit dl in
theorem cross_expand :
    ν.avg (fun i => (2+x i+y i)*(v i+w i)) =
    2*(ν.avg v + ν.avg w) +
    ν.avg (fun i => v i*x i) + ν.avg (fun i => v i*y i) +
    ν.avg (fun i => w i*x i) + ν.avg (fun i => w i*y i) := by
  unfold Law.avg
  simp_rw [mul_add (2:ℝ),mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

omit dl in
theorem square_expand :
    ν.avg (fun i => (2+x i+y i)^2) =
    4 + 4*(ν.avg x + ν.avg y) +
    ν.avg (fun i => x i^2) + ν.avg (fun i => y i^2) +
    2*ν.avg (fun i => x i*y i) := by
  have hh : (4:ℝ) = ∑ i, ν.w i*4 := by rw [← sum_mul,ν.total,one_mul]
  unfold Law.avg
  conv_rhs => lhs; lhs; lhs; lhs; rw [hh]
  simp only [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

variable (R : ℕ → Pair) (μ : Pair.Weights R) (P : Finset ℕ)

def left : ℕ → Instance := fun k => first (R k)
def right : ℕ → Instance := fun k => second (R k)
def Cov (f g : Pair.Stat R) (z : ℝ) : Prop :=
  Tendsto (fun k => (μ k).avg (fun i => f k i * g k i)) atTop (𝓝 z)
def LeftV : Pair.Stat R := fun k => V (first (R k)) P
def RightV : Pair.Stat R := fun k => V (second (R k)) P
def LeftU : Pair.Stat R := fun k => U (first (R k))
def RightU : Pair.Stat R := fun k => U (second (R k))

structure ProjectedEstimates : Prop where
  u : Tendsto (fun k => (μ k).avg (LeftU R k)) atTop (𝓝 0)
  v : Tendsto (fun k => (μ k).avg (RightU R k)) atTop (𝓝 0)
  uu : Cov R μ (LeftU R) (LeftU R) c
  vv : Cov R μ (RightU R) (RightU R) c
  uv : Cov R μ (LeftU R) (RightU R) 0
  xu : Cov R μ (LeftV R P) (LeftU R) c
  xv : Cov R μ (LeftV R P) (RightU R) 0
  yu : Cov R μ (RightV R P) (LeftU R) 0
  yv : Cov R μ (RightV R P) (RightU R) c
  high : ∀ᶠ k in atTop,
    (μ k).moment 4 (primesPart (first (R k))) ≤ 1.26^4 ∧
    (μ k).moment 4 (primesPart (second (R k))) ≤ 1.26^4 ∧
    (μ k).moment 3 (semi (first (R k))) ≤ 2.29^3 ∧
    (μ k).moment 3 (semi (second (R k))) ≤ 2.29^3

theorem components (h : ProjectedEstimates R μ P) :
    ∀ᶠ k in atTop, Components (row (R k) (μ k) P) 1.26 2.29 := by
  filter_upwards [h.high] with k hk
  refine ⟨by norm_num,by norm_num,primesPart (first (R k)),primesPart (second (R k)),
    semi (first (R k)),semi (second (R k)),?_,hk⟩
  intro i
  dsimp [row,U]
  ring

theorem projected_square (h : ProjectedEstimates R μ P) :
    Tendsto (fun k => (μ k).avg (fun i => (2+LeftU R k i+RightU R k i)^2)) atTop
      (𝓝 (4+2*c)) := by
  have a := h.uu
  have b := h.vv
  have d := h.uv
  unfold Cov at a b d
  have g := (((((h.u.add h.v).const_mul 4).const_add 4).add a).add b).add (d.const_mul 2)
  rw [show (4:ℝ)+4*(0+0)+c+c+2*0=4+2*c by ring] at g
  exact g.congr fun k => by rw [square_expand]; simp only [sq]

theorem projected_cross (h : ProjectedEstimates R μ P)
    (a : RawEstimates (left R) μ P dl.a) (b : RawEstimates (right R) μ P dl.a) :
    Tendsto (fun k => (row (R k) (μ k) P).inner) atTop (𝓝 (4+2*c)) := by
  have ha : Tendsto (fun k => (μ k).avg (LeftV R P k)) atTop (𝓝 1) :=
    mean_limit (left R) μ P (by linarith only [dl.pos,dl.lt]) a
  have hb : Tendsto (fun k => (μ k).avg (RightV R P k)) atTop (𝓝 1) :=
    mean_limit (right R) μ P (by linarith only [dl.pos,dl.lt]) b
  have h1 := h.xu
  have h2 := h.xv
  have h3 := h.yu
  have h4 := h.yv
  unfold Cov at h1 h2 h3 h4
  have g := (((((ha.add hb).const_mul 2).add h1).add h2).add h3).add h4
  rw [show (2:ℝ)*(1+1)+c+0+0+c=4+2*c by ring] at g
  exact g.congr fun k => (cross_expand (μ k) (LeftV R P k) (RightV R P k)
    (LeftU R k) (RightU R k)).symm

end

variable (R : ℕ → Pair) (μ : Pair.Weights R) (P : Finset ℕ)

/-- Diagonal traces, the single mixed moment of §12, and estimates
(14.1)–(14.3) with the strict bounds from the end of §14. -/
structure Obligations : Prop where
  l : RawEstimates (left R) μ P θ
  r : RawEstimates (right R) μ P θ
  subl : Tendsto (fun k => log ((R k).D₁.q : ℝ) / log (K (first (R k)))) atTop (𝓝 0)
  subr : Tendsto (fun k => log ((R k).D₂.q : ℝ) / log (K (second (R k)))) atTop (𝓝 0)
  mixed : Cov R μ (LeftV R P) (RightV R P) 1
  projection : ProjectedEstimates R μ P

theorem pair_data (h : Obligations R μ P) :
    PairData (fun k => row (R k) (μ k) P) := by
  have ht : 0 < θ := by norm_num [θ]
  exact ⟨fixed_square (left R) μ P ht h.l h.subl, fixed_square (right R) μ P ht h.r h.subr,
    h.mixed,projected_cross R μ P h.projection h.l h.r,projected_square R μ P h.projection,
    (fun _ => 1.26),(fun _ => 2.29),tendsto_const_nhds,tendsto_const_nhds,
    components R μ P h.projection⟩

theorem hasMoments (h : Obligations R μ P) : Pair.HasMoments R μ :=
  ⟨fun k i => (box (first (R k)) P θ).moll i / (2*(box (first (R k)) P θ).normalizer),
   fun k i => (box (second (R k)) P θ).moll i / (2*(box (second (R k)) P θ).normalizer),
   fun k => (row (R k) (μ k) P).t, pair_data R μ P h⟩

theorem simultaneous (h : Obligations R μ P) :
    1 / 10^16 ≤ liminf (fun k => (μ k).mass (R k).simultaneous) atTop :=
  Pair.weighted (hasMoments R μ P h)

end QuadraticTwists.Arithmetic.Joint
