import QuadraticTwists.WindowLaw

/-! # Polynomial input for the conditional projection estimates of §16 -/
noncomputable section
namespace QuadraticTwists.Gaussian
open Finset Filter Topology

variable {n : ℕ → ℕ} {x y ρ f g : Vector n} {m b s t : ℝ}

def MajorizedRows (x y ρ f : Vector n) (m : ℝ) (d : ℕ) (C : ℝ) : Prop :=
  ∃ (g : Vector n) (b : ℝ), b < C ∧ WickRows x y (prod ρ g) (b*m) ∧
    ∀ᶠ k in atTop, ∀ i, |f k i| ^ d ≤ g k i

namespace WindowData
variable (r : WindowData x y ρ m) (M : MethodOfMoments)
include M

theorem square_limit (h : WickRows x y (prod ρ (square f)) (b*m)) :
    r.Limit (square f) b :=
  r.normalize (h.positive r.fallback M fun k i => mul_nonneg (r.nonneg k i) (sq_nonneg _))

theorem first_limit (h : WickRows x y (prod ρ f) 0)
    (hs : WickRows x y (prod ρ (square f)) s) (hp : WickRows x y ρ m) :
    r.Limit f 0 := by
  apply r.normalize
  rw [zero_mul]
  apply h.signed r.fallback M (hp.add hs)
  · exact fun k i => add_nonneg (r.nonneg k i) (mul_nonneg (r.nonneg k i) (sq_nonneg _))
  intro k i
  simp only [prod,plus,square]
  have he := mul_nonneg (r.nonneg k i)
    (show 0 ≤ f k i + (1 + f k i ^ 2) by nlinarith [sq_nonneg (f k i + 1/2)])
  linarith

theorem product_limit (h : WickRows x y (prod ρ (prod f g)) (b*m))
    (hf : WickRows x y (prod ρ (square f)) s) (hg : WickRows x y (prod ρ (square g)) t) :
    r.Limit (prod f g) b := by
  apply r.normalize
  apply h.signed r.fallback M (hf.add hg)
  · exact fun k i => add_nonneg (mul_nonneg (r.nonneg k i) (sq_nonneg _))
      (mul_nonneg (r.nonneg k i) (sq_nonneg _))
  intro k i
  simp only [prod,plus,square,← mul_add]
  apply mul_nonneg (r.nonneg k i)
  nlinarith [sq_nonneg (f k i + g k i),sq_nonneg (f k i),sq_nonneg (g k i)]

theorem high_limit {d : ℕ} (h : MajorizedRows x y ρ f m d b) :
    ∀ᶠ k in atTop, (r.law k).moment d (f k) ≤ b := by
  obtain ⟨u,a,ha,hu,hf⟩ := h
  let v : Vector n := fun k i => max (u k i) 0
  have hv : WickRows x y (prod ρ v) (a*m) := by
    intro e j
    apply (hu e j).congr'
    filter_upwards [hf] with k hk
    exact sum_congr rfl fun i _ => by
      simp only [prod,v,max_eq_left ((pow_nonneg (abs_nonneg _) d).trans (hk i))]
  have hl := r.normalize (hv.positive r.fallback M fun k i =>
    mul_nonneg (r.nonneg k i) (le_max_right _ _))
  unfold Limit at hl
  filter_upwards [hf,hl.eventually_lt_const ha] with k hk he
  refine le_trans ?_ he.le
  unfold Law.moment Law.avg v
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((hk i).trans (le_max_left _ 0)) ((r.law k).nonneg i)

end WindowData
end QuadraticTwists.Gaussian

namespace QuadraticTwists.Arithmetic.Joint.Intervals
open Gaussian Projection Filter Topology Finset

variable (R : ℕ → Pair) (P : Finset ℕ)
  {x y ρ : Vector (fun k => (R k).F.d)} {m : ℝ}

section
variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

structure DetectorRows (x y ρ : Vector (fun k => (R k).F.d)) (m : ℝ) : Prop where
  u : WickRows x y (prod ρ (LeftU R)) 0
  v : WickRows x y (prod ρ (RightU R)) 0
  uu : WickRows x y (prod ρ (square (LeftU R))) (c*m)
  vv : WickRows x y (prod ρ (square (RightU R))) (c*m)
  uv : WickRows x y (prod ρ (prod (LeftU R) (RightU R))) 0
  xu : WickRows x y (prod ρ (prod (LeftV R P) (LeftU R))) (c*m)
  xv : WickRows x y (prod ρ (prod (LeftV R P) (RightU R))) 0
  yu : WickRows x y (prod ρ (prod (RightV R P) (LeftU R))) 0
  yv : WickRows x y (prod ρ (prod (RightV R P) (RightU R))) (c*m)
  lp : MajorizedRows x y ρ (fun k => primesPart (first (R k))) m 4 (1.26^4)
  rp : MajorizedRows x y ρ (fun k => primesPart (second (R k))) m 4 (1.26^4)
  ls : MajorizedRows x y ρ (fun k => semi (first (R k))) m 3 (2.29^3)
  rs : MajorizedRows x y ρ (fun k => semi (second (R k))) m 3 (2.29^3)

variable (r : WindowData x y ρ m) (M : MethodOfMoments)
  (h : SixLimits x y ρ (LeftV R P) (RightV R P) m ((1+1/dl.a)*m))
  (d : DetectorRows R P x y ρ m)
include M h d

theorem projection : ProjectedEstimates R r.law P := by
  have hu := r.square_limit M d.uu
  have hv := r.square_limit M d.vv
  refine ⟨r.first_limit M d.u d.uu h.plain.rows,r.first_limit M d.v d.vv h.plain.rows,
    ?_,?_,?_,r.product_limit M d.xu h.firstSquare.rows d.uu,?_,?_,
    r.product_limit M d.yv h.secondSquare.rows d.vv,?_⟩
  · simpa only [WindowData.Limit,Law.avg,square,pow_two,Cov] using hu
  · simpa only [WindowData.Limit,Law.avg,square,pow_two,Cov] using hv
  · exact r.product_limit M (b := 0) (by rw [zero_mul]; exact d.uv) d.uu d.vv
  · exact r.product_limit M (b := 0) (by rw [zero_mul]; exact d.xv) h.firstSquare.rows d.vv
  · exact r.product_limit M (b := 0) (by rw [zero_mul]; exact d.yu) h.secondSquare.rows d.uu
  · exact (r.high_limit M d.lp).and ((r.high_limit M d.rp).and
      ((r.high_limit M d.ls).and (r.high_limit M d.rs)))

end

variable (r : WindowData x y ρ m) (M : MethodOfMoments)
  (h : SixLimits x y ρ (LeftV R P) (RightV R P) m ((1+1/θ)*m))
  (d : DetectorRows R P x y ρ m)
include M h d

theorem window_pair : PairData (fun k => row (R k) (r.law k) P) := by
  have e := projection R P r M h d
  obtain ⟨a,b,u,v,w⟩ := r.moments h
  refine ⟨u,v,w,?_,projected_square R r.law P e,fun _ => 1.26,fun _ => 2.29,
    tendsto_const_nhds,tendsto_const_nhds,components R r.law P e⟩
  have h₁ := e.xu
  have h₂ := e.xv
  have h₃ := e.yu
  have h₄ := e.yv
  unfold Cov at h₁ h₂ h₃ h₄
  unfold WindowData.Limit at a b
  have ht := (((((a.add b).const_mul 2).add h₁).add h₂).add h₃).add h₄
  rw [show (2:ℝ)*(1+1)+c+0+0+c=4+2*c by ring] at ht
  exact ht.congr fun k => (cross_expand (r.law k) (LeftV R P k) (RightV R P k)
    (LeftU R k) (RightU R k)).symm

end QuadraticTwists.Arithmetic.Joint.Intervals
