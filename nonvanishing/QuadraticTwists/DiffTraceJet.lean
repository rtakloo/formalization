import QuadraticTwists.DiffTraceResidue

/-! The scaled Laurent coefficients in §21.1. All Taylor coefficients
include the factorial divisor. The normalized incomplete zeta function is
indexed from its pole. Its and the gamma factor's coefficient limits are
inputs here. We calculate the effect of differentiation and convolution. -/
noncomputable section
namespace QuadraticTwists.DiffTrace
open Filter Topology Finset

abbrev JetSeq := ℕ → ℝ
def delta (n : ℕ) : ℝ := if n = 0 then 1 else 0
def convolution (f g : JetSeq) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n+1), f k * g (n-k)

theorem convolution_delta (f : JetSeq) : convolution f delta = f := by
  funext n
  unfold convolution
  rw [sum_eq_single n]
  · simp [delta]
  · intro k hk hne
    have := mem_range.mp hk
    simp [delta,show n-k ≠ 0 by omega]
  · simp

theorem delta_convolution (f : JetSeq) : convolution delta f = f := by
  funext n
  unfold convolution
  simp [delta,ite_mul]

def converges (F : ℕ → JetSeq) (f : JetSeq) := ∀ n, Tendsto (fun r => F r n) atTop (𝓝 (f n))

variable {F G : ℕ → JetSeq} {f g : JetSeq}

theorem converges.mul (hf : converges F f) (hg : converges G g) :
    converges (fun r => convolution (F r) (G r)) (convolution f g) :=
  fun _ => tendsto_finset_sum _ fun k _ => (hf k).mul (hg _)

def wave (T : ℝ) (j n : ℕ) : ℝ :=
  if 2*(n/2) = n then
    (∑ k ∈ range (n/2+1), if 2*k ≤ j then ec (-1) k * ec 1 (n/2-k) else 0) * (T⁻¹)^n
  else 0

theorem principal (j n : ℕ) (T : ℝ) (hn : n ≤ j) : wave T j n = delta n := by
  unfold wave delta
  split
  · rename_i he
    rw [cancellation j _ (by omega)]
    by_cases hz : n = 0
    · simp [hz]
    · simp [hz,show n/2 ≠ 0 by omega]
  · rename_i he
    simp [show n ≠ 0 by omega]

theorem wave_limit {T : ℕ → ℝ} (ht : Tendsto T atTop atTop) (j : ℕ) :
    converges (fun r => wave (T r) j) delta := by
  intro n
  by_cases h : n = 0
  · simp only [principal j n _ (by omega)]
    exact tendsto_const_nhds
  simp only [wave,delta,if_neg h]
  by_cases he : 2*(n/2) = n
  · simp only [if_pos he]
    simpa only [zero_pow h,mul_zero] using
      (ht.inv_tendsto_atTop.pow n).const_mul
        (∑ k ∈ range (n/2+1), if 2*k ≤ j then ec (-1) k * ec 1 (n/2-k) else 0)
  · simp [he]

def residue (j : ℕ) (f : JetSeq) (u : ℝ) := j.factorial * convolution f (ec (-u)) j

theorem drop_wave (j : ℕ) (T : ℝ) (f : JetSeq) (u : ℝ) :
    j.factorial * convolution (wave T j) (convolution f (ec (-u))) j = residue j f u := by
  unfold residue
  conv_rhs => rw [← delta_convolution (convolution f (ec (-u)))]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [principal j k T (Nat.le_of_lt_succ (mem_range.mp hk))]

theorem residue_mono (j : ℕ) (u : ℝ) : residue j (ec 1) u = (1-u)^j := by
  rw [residue,convolution,← ec_add,← sub_eq_add_neg,ec]
  field_simp

theorem residue_limit (hf : converges F (ec 1)) (j : ℕ) (u : ℝ) :
    Tendsto (fun r => residue j (F r) u) atTop (𝓝 ((1-u)^j)) := by
  rw [← residue_mono]
  exact ((hf.mul (G := fun _ => ec (-u)) (g := ec (-u)) (fun _ => tendsto_const_nhds)) j).const_mul _

/-- Coefficients of (-d/dz)^b Z(z), starting at z^(-1-b). -/
def differentiated (b : ℕ) (g : JetSeq) (n : ℕ) : ℝ :=
  g n * ∏ m ∈ range b, ((m:ℝ)+1-n)

theorem differentiated_delta (b : ℕ) (n : ℕ) :
    differentiated b delta n = (b.factorial:ℝ) * delta n := by
  by_cases hn : n = 0
  · subst n
    simp only [differentiated,delta,if_true,Nat.cast_zero,sub_zero,mul_one,one_mul]
    exact_mod_cast Finset.prod_range_add_one_eq_factorial b
  · simp [differentiated,delta,hn]

theorem converges.differentiated (hg : converges G g) (b : ℕ) :
    converges (fun r => DiffTrace.differentiated b (G r)) (DiffTrace.differentiated b g) :=
  fun n => (hg n).mul_const _

def regular (T : ℝ) (j b : ℕ) (f g : JetSeq) :=
  convolution (convolution (wave T j) f) (differentiated b g)

variable {T : ℕ → ℝ}

theorem regular_limit (ht : Tendsto T atTop atTop) (hf : converges F (ec 1))
    (hg : converges G delta) (j b n : ℕ) :
    Tendsto (fun r => regular (T r) j b (F r) (G r) n) atTop
      (𝓝 ((b.factorial:ℝ) * ec 1 n)) := by
  have h := (((wave_limit ht j).mul hf).mul (hg.differentiated b)) n
  rw [delta_convolution] at h
  have he : convolution (ec 1) (differentiated b delta) n = (b.factorial:ℝ)*ec 1 n := by
    conv_rhs => rw [← convolution_delta (ec 1)]
    unfold convolution
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [differentiated_delta]; ring
  rw [he] at h
  exact h

/-- Coefficient of U^m V^n in the b-summand of the double residue,
for m ≤ j+b+1 and n ≤ k-b. -/
def uvCoeff (j k b m n : ℕ) (T : ℝ) (f g : JetSeq) : ℝ :=
  (j.factorial:ℝ) * regular T j b f g (j+b+1-m) * ec (-1) m *
  ((k.factorial:ℝ) * f (k-b-n) * ec (-1) n * ec (-1) b)

theorem coefficient_limit (ht : Tendsto T atTop atTop) (hf : converges F (ec 1))
    (hg : converges G delta) (j k b m n : ℕ) :
    Tendsto (fun r => uvCoeff j k b m n (T r) (F r) (G r)) atTop
      (𝓝 ((j.factorial:ℝ) * (b.factorial * ec 1 (j+b+1-m)) * ec (-1) m *
        ((k.factorial:ℝ) * ec 1 (k-b-n) * ec (-1) n * ec (-1) b))) :=
  (((regular_limit ht hf hg j b _).const_mul _).mul_const _).mul
    ((((hf _).const_mul _).mul_const _).mul_const _)

end QuadraticTwists.DiffTrace
