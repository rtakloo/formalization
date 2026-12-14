import QuadraticTwists.Reduction

/-!
# Isolating the candidate frequencies of §6
At fixed modulus the inner Fourier sum remains on its smooth box.
Only the finitely many candidate terms are evaluated on the whole
quadrant. No absolute sum of the full three-variable spectrum is used.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Exterior
open Finset Filter MeasureTheory Real Poisson DoublePoisson Sieve Transform SaddleSum
open scoped Classical

abbrev Grid := ℤ × ℤ

def exponential (N : ℕ) (z : Grid) (p : ℝ × ℝ) :=
  Complex.exp (-(2 * (π:ℂ) * Complex.I * ((z.1:ℂ)*p.1 + (z.2:ℂ)*p.2) / (N:ℂ)))

theorem unitary (N : ℕ) (z : Grid) (p : ℝ × ℝ) : ‖exponential N z p‖ = 1 := by
  rw [exponential,Complex.norm_exp]
  simp [Complex.div_re,Complex.mul_re,Complex.mul_im]

theorem integrable_phase {f : ℝ × ℝ → ℂ} (h : Integrable f) (N : ℕ) (z : Grid) :
    Integrable (fun p => f p * exponential N z p) := by
  have hc : Continuous (exponential N z) := by unfold exponential; fun_prop
  exact h.norm.mono' (h.aestronglyMeasurable.mul hc.aestronglyMeasurable)
    (Eventually.of_forall fun p => by simp [unitary])

theorem transform_eq {f : ℝ × ℝ → ℂ} (h : Integrable f) (N : ℕ) (z : Grid) :
    transform N f z = ∫ p, f p * exponential N z p := by
  have hi := integrable_phase h N z
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  rfl

variable (J : Instance) {u v : ℕ}

theorem transform_series (H : MellinBounds.Inputs) (hu : 0 < u) (hv : 0 < v)
    (c N : ℕ) (z : Grid) :
    HasSum (fun b => transform N (cut Dyadic.partition (Kernel.F J J u v c) b) z)
      (transform N (Kernel.F J J u v c) z) := by
  let f := Kernel.F J J u v c
  let T := Dyadic.partition
  have h := Kernel.integrable J J hu hv c H
  have hb (b : Grid) : Integrable (cut T f b) := by
    obtain ⟨h₁,h₂,_⟩ := regular T J J hu hv c b
    exact h₁.continuous.integrable_of_hasCompactSupport h₂
  have he (b : Grid) : transform N (cut Dyadic.partition (Kernel.F J J u v c) b) z =
      ∫ p, (T.W b p : ℂ) * (f p * exponential N z p) := by
    rw [transform_eq (hb b)]
    simp only [cut,mul_assoc]
  simp_rw [he,transform_eq h]
  have hs (p : ℝ × ℝ) := unit_sum T (a:=f p * exponential N z p)
    (fun hn => support_kernel J J u v c p (left_ne_zero_of_mul hn))
  refine hasSum_integral_of_dominated_convergence
    (fun b p => ‖(T.W b p : ℂ) * (f p * exponential N z p)‖)
    (fun b => ((Complex.continuous_ofReal.comp (T.smooth b).continuous).aestronglyMeasurable.mul
      (integrable_phase h N z).aestronglyMeasurable))
    (fun _ => Eventually.of_forall (fun _ => le_rfl))
    (Eventually.of_forall fun p => (hs p).2.summable) ?_
    (Eventually.of_forall fun p => (hs p).1)
  exact (integrable_phase h N z).norm.congr
    (Eventually.of_forall fun p => (hs p).2.tsum_eq.symm)


def period := individual (datum J)
def candidatesAt (v : ℕ) := candidates (J.D.q^2*v)

def exterior (u v k : ℕ) (b z : Grid) :=
  if (k+1,z) ∈ candidatesAt J v then 0 else wave Dyadic.partition J u v k b z

def packetValue (u v k : ℕ) (b : Grid) := ∑' z, exterior J u v k b z
def modulusValue (u v k : ℕ) := ∑' b, packetValue J u v k b
def outside (u v : ℕ) := ∑' k, modulusValue J u v k

def cutEntry (u v : ℕ) (t : Triple) (b : Grid) :=
  coefficient (period J) (period J) v t *
  transform (t.1*J.D.q) (cut Dyadic.partition (Kernel.F J J u v t.1) b) t.2

def fullEntry (u v : ℕ) (t : Triple) :=
  coefficient (period J) (period J) v t * Reduction.integral J u v t

theorem single_candidate (u v k : ℕ) (b z : Grid) (h : (k+1,z) ∈ candidatesAt J v) :
    wave Dyadic.partition J u v k b z = cutEntry J u v (k+1,z) b := by
  have hp := (mem_candidates.mp h).2.1
  have hz : z ≠ 0 := by intro he; simp [he] at hp
  rw [wave,packet,if_neg hz,cutEntry,coefficient_eq]
  rfl


theorem packet_split (A : Formula) (hu : 0 < u) (hv : 0 < v) (k : ℕ) (b : Grid) :
    HasSum (exterior J u v k b)
      ((∑' z, wave Dyadic.partition J u v k b z) -
       ∑ t ∈ candidatesAt J v, if k+1 = t.1 then cutEntry J u v t b else 0) := by
  have ha : Summable (wave Dyadic.partition J u v k b) :=
    (packet_sum (c:=k+1) Dyadic.partition J J A (period J) (period J) hu hv b).summable
  let f := fun t : Triple => if k+1 = t.1 then cutEntry J u v t b else 0
  have hf (t : Triple) (_ : t ∈ candidatesAt J v) :
      HasSum (fun z : Grid => if (k+1,z) = t then cutEntry J u v t b else 0) (f t) := by
    apply (hasSum_ite_eq t.2 (f t)).congr_fun
    intro z
    simp only [Prod.ext_iff,f]
    split_ifs <;> simp_all
  apply (ha.hasSum.sub (hasSum_sum hf)).congr_fun
  intro z
  rw [exterior,Finset.sum_ite_eq]
  split
  · rename_i hr; rw [single_candidate J u v k b z hr,sub_self]
  · simp

theorem cut_series (H : MellinBounds.Inputs) (hu : 0 < u) (hv : 0 < v)
    (k : ℕ) (t : Triple) :
    HasSum (fun b => if k+1 = t.1 then cutEntry J u v t b else 0)
      (if k+1 = t.1 then fullEntry J u v t else 0) := by
  by_cases h : k+1 = t.1
  · simp only [h,if_true]
    exact (transform_series J H hu hv t.1 (t.1*J.D.q) t.2).mul_left _
  · simp only [h,if_false]
    exact hasSum_zero


theorem modulus_split (A : Formula) (H : MellinBounds.Inputs)
    (hk : 6 ≤ K J) (hu : 0 < u) (hv : 0 < v) (k : ℕ) :
    HasSum (packetValue J u v k)
      (Transform.term Dyadic.partition J u v k -
       ∑ t ∈ candidatesAt J v, if k+1 = t.1 then fullEntry J u v t else 0) := by
  have ha := (dyadic_absolute J J A H (period J) (period J) (Gauss.nat_value _)
    (Gauss.nat_value _) hk hk hu hv).prod_factor k
  have hf := hasSum_sum (s:=candidatesAt J v) (fun t _ => cut_series J H hu hv k t)
  apply (ha.hasSum.sub hf).congr_fun
  exact fun b => (packet_split J A hu hv k b).tsum_eq

theorem candidate_series (u v : ℕ) (t : Triple) (ht : t ∈ candidatesAt J v) :
    HasSum (fun k : ℕ => if k+1 = t.1 then fullEntry J u v t else 0)
      (fullEntry J u v t) := by
  apply (hasSum_ite_eq (t.1-1) (fullEntry J u v t)).congr_fun
  intro k
  have ht' := (mem_candidates.mp ht).1
  exact if_congr (by omega) rfl rfl


/-- A genuine convergent series for the error from frequencies outside
the stationary range, with all candidate terms evaluated independently. -/
theorem outside_sum (A : Formula) (H : MellinBounds.Inputs)
    (hk : 6 ≤ K J) (hu : 0 < u) (hv : 0 < v) :
    HasSum (modulusValue J u v)
      (Hyperbola.raw J u v - SaddleSum.sum (period J) (period J) v (candidatesAt J v)
        (Reduction.integral J u v)) := by
  have ha := (Transform.unweighted Dyadic.partition J A H hk hu hv).summable
  apply (ha.hasSum.sub (hasSum_sum (candidate_series J u v))).congr_fun
  exact fun k => (modulus_split J A H hk hu hv k).tsum_eq

theorem support {u v k : ℕ} {b z : Grid} (h : exterior J u v k b z ≠ 0) :
    z ≠ 0 ∧ (z.1 * z.2 ≤ 0 ∨ ((J.D.q^2*v : ℕ) : ℤ) ≤ z.1*z.2) := by
  have hn : (k+1,z) ∉ candidatesAt J v := fun h' => h (if_pos h')
  rw [exterior,if_neg hn,wave,packet] at h
  have hz : z ≠ 0 := fun h' => h (if_pos h')
  rw [if_neg hz] at h
  have hc : coefficient (period J) (period J) v (k+1,z) ≠ 0 := by
    rw [coefficient_eq]
    exact left_ne_zero_of_mul h
  refine ⟨hz,or_iff_not_imp_left.mpr ?_⟩
  intro hp
  exact le_of_not_gt fun ht => hn (forced_candidate (period J) (period J)
    (t:=(k+1,z)) (Nat.succ_pos _) hc (lt_of_not_ge hp) ht)


theorem reduction (A : Formula) (H : MellinBounds.Inputs)
    (hk : 6 ≤ K J) (hu : 0 < u) (hv : 0 < v) :
    Hyperbola.raw J u v = outside J u v +
      SaddleSum.sum (period J) (period J) v (candidatesAt J v) (Reduction.integral J u v) := by
  exact (sub_eq_iff_eq_add.mp (outside_sum J A H hk hu hv).tsum_eq.symm)

/-- No omitted-candidate assumption is needed. Bound only the
series outside the stationary range and give the indicated local data. -/
theorem expansion (A : Formula) (H : MellinBounds.Inputs) (hk : 6 ≤ K J)
    (hu : 0 < u) (hv : 0 < v) {B R : ℝ}
    (ho : ‖outside J u v‖ ≤ R*K J ^ (-(2:ℝ)))
    (hc : ∀ t ∈ candidatesAt J v, coefficient (period J) (period J) v t ≠ 0 →
      Nonempty (Boxes B R (K J) (K J-1) J.D.q (J.D.q^2*v) t (Reduction.integral J u v t)
        (weights J J (K J-1) u J.D.q (J.D.q^2*v) t))) :
    SaddleSum.Expansion J J B R (K J) (period J) (period J) u v
      (Reduction.integral J u v) (Hyperbola.raw J u v) := by
  refine ⟨?_,fun t ht hp => hc t (mem_candidates.mpr ht) hp⟩
  exact (congrArg norm (outside_sum J A H hk hu hv).tsum_eq).symm.le.trans ho

end QuadraticTwists.Arithmetic.Exterior
