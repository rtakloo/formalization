import QuadraticTwists.DoublePoisson
import QuadraticTwists.Original
import QuadraticTwists.Partition

/-!
# Reassembling the compact pieces in §§5 and 9

Only the original series and the zero-frequency integrals are
reassembled directly. The remaining frequencies are summed separately
on each compact piece, in the order used in the article.
-/

noncomputable section
namespace QuadraticTwists.DoublePoisson
open Arithmetic Poisson Filter MeasureTheory Finset
open scoped ContDiff
variable {ι : Type} (T : Partition ι) {D E : Primitive} {Q c : ℕ}
  (J L : Instance) {u v : ℕ}

def cut (T : Partition ι) (F : ℝ × ℝ → ℂ) (b : ι) (p : ℝ × ℝ) :=
  (T.W b p : ℂ) * F p

theorem support_kernel (J L : Instance) (u v c : ℕ) (p : ℝ × ℝ)
    (hp : Kernel.F J L u v c p ≠ 0) : 0 < p.1 ∧ 0 < p.2 := by
  by_contra h
  exact hp (if_neg h)

theorem unit_sum (T : Partition ι) {p : ℝ × ℝ} {a : ℂ}
    (h : a ≠ 0 → 0 < p.1 ∧ 0 < p.2) :
    HasSum (fun b => (T.W b p:ℂ) * a) a ∧ HasSum (fun b => ‖(T.W b p:ℂ) * a‖) ‖a‖ := by
  by_cases hz : a = 0
  · simp only [hz,mul_zero,norm_zero]; exact ⟨hasSum_zero,hasSum_zero⟩
  obtain ⟨hx,hy⟩ := h hz
  have hs := T.unity p hx hy
  constructor
  · simpa using ((Complex.ofRealCLM.hasSum hs).mul_right a)
  · simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (T.nonneg _ _),one_mul]
      using (hs.mul_right ‖a‖)

/-- Summability for the discrete side, with a general lattice index
so the modulus can itself be included in the reindexing. -/
theorem discrete {α : Type} (T : Partition ι) (p : α → ℝ × ℝ) (f : α → ℂ)
    (hf : Summable f) (h : ∀ a, f a ≠ 0 → 0 < (p a).1 ∧ 0 < (p a).2) :
    Summable (fun r : α × ι => (T.W r.2 (p r.1):ℂ) * f r.1) ∧
    HasSum (fun b => ∑' a, (T.W b (p a):ℂ) * f a) (∑' a, f a) := by
  let g := fun r : α × ι => (T.W r.2 (p r.1):ℂ) * f r.1
  have hg : Summable g := by
    rw [← summable_norm_iff,summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    exact ⟨fun a => (unit_sum T (h a)).2.summable,
      hf.norm.congr (fun a => (unit_sum T (h a)).2.tsum_eq.symm)⟩
  refine ⟨hg,?_⟩
  have he : (∑' p, g p) = ∑' a, f a :=
    (hg.hasSum.prod_fiberwise (fun a => (unit_sum T (h a)).1)).tsum_eq.symm
  rw [← he,← (Equiv.prodComm ι α).tsum_eq g]
  exact hg.prod_symm.tsum_prod.symm ▸ hg.prod_symm.prod.hasSum


theorem regular (T : Partition ι) (J L : Instance) (hu : 0 < u) (hv : 0 < v) (c : ℕ)
    (b : ι) :
    ContDiff ℝ ∞ (cut T (Kernel.F J L u v c) b) ∧
      HasCompactSupport (cut T (Kernel.F J L u v c) b) ∧
      ∀ p, cut T (Kernel.F J L u v c) b p ≠ 0 → 0 < p.1 ∧ 0 < p.2 := by
  have hs : ContDiff ℝ ∞ (fun p => (T.W b p:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (T.smooth b)
  have ht : tsupport (fun p => (T.W b p:ℂ)) ⊆ tsupport (T.W b) := by
    apply closure_mono
    exact fun p hp h => hp (by simp [h])
  exact Kernel.smooth_cut J L hu hv c _ hs ((T.compact b).of_isClosed_subset
    (isClosed_tsupport _) ht) (ht.trans (T.quadrant b))

variable [Countable ι]

theorem integral_sum (hu : 0 < u) (hv : 0 < v) (c : ℕ) (H : MellinBounds.Inputs) :
    HasSum (fun b => ∫ p, cut T (Kernel.F J L u v c) b p)
      (∫ p, Kernel.F J L u v c p) := by
  let f := Kernel.F J L u v c
  have hs (p : ℝ × ℝ) := unit_sum T (support_kernel J L u v c p)
  refine hasSum_integral_of_dominated_convergence (fun b p => ‖cut T f b p‖)
    (fun b => (regular T J L hu hv c b).1.continuous.aestronglyMeasurable)
    (fun _ => Eventually.of_forall (fun _ => le_rfl))
    (Eventually.of_forall fun p => (hs p).2.summable) ?_
    (Eventually.of_forall fun p => (hs p).1)
  exact (Kernel.integrable J L hu hv c H).norm.congr
    (Eventually.of_forall fun p => (hs p).2.tsum_eq.symm)

theorem zero_value (F : ℝ × ℝ → ℂ) (h : Integrable F) (N : ℕ) :
    transform N F 0 = ∫ p, F p := by
  rw [transform_zero,Measure.volume_eq_prod,integral_prod F (by rwa [← Measure.volume_eq_prod])]

theorem zero_sum (hu : 0 < u) (hv : 0 < v) (c N : ℕ) (H : MellinBounds.Inputs) :
    HasSum (fun b => transform N (cut T (Kernel.F J L u v c) b) 0)
      (transform N (Kernel.F J L u v c) 0) := by
  rw [zero_value _ (Kernel.integrable J L hu hv c H)]
  apply (integral_sum T J L hu hv c H).congr_fun
  intro b
  obtain ⟨hd,hc,_⟩ := regular T J L hu hv c b
  exact zero_value _ (hd.continuous.integrable_of_hasCompactSupport hc) _


omit [Countable ι] in
theorem original_sum (T : Partition ι) (J L : Instance) (D E : Primitive)
    (u v c : ℕ) (ha : Summable (original D E v c (Kernel.F J L u v c))) :
    HasSum (fun b => ∑' p, original D E v c (cut T (Kernel.F J L u v c) b) p)
      (∑' p, original D E v c (Kernel.F J L u v c) p) := by
  have hd := discrete T (fun p : ℕ × ℕ => ((p.1:ℝ),(p.2:ℝ))) _ ha
    (fun p h => support_kernel J L u v c _ (right_ne_zero_of_mul h))
  apply hd.2.congr_fun
  intro b
  exact tsum_congr fun p => by dsimp only [original,cut]; ring

/-- The inner Fourier series is evaluated before adding the boxes. -/
def packet (T : Partition ι) (J L : Instance) (i : Period Q D) (j : Period Q E)
    (u v c : ℕ) [NeZero c] (b : ι) (z : ℤ × ℤ) :=
  if z = 0 then (0:ℂ) else
    P c i j v z.1 z.2 * transform (c*Q) (cut T (Kernel.F J L u v c) b) z

variable [NeZero c]

omit [Countable ι] in
theorem packet_sum (A : Formula) (i : Period Q D) (j : Period Q E)
    (hu : 0 < u) (hv : 0 < v) (b : ι) :
    HasSum (packet T J L i j u v c b)
      ((∑' p, original D E v c (cut T (Kernel.F J L u v c) b) p) -
       P c i j v 0 0 * transform (c*Q) (cut T (Kernel.F J L u v c) b) 0) := by
  obtain ⟨ha,hb,hc⟩ := regular T J L hu hv c b
  exact nonzero A i j v _ ha hb hc

theorem boxes (A : Formula) (H : MellinBounds.Inputs)
    (i : Period Q D) (j : Period Q E) (hu : 0 < u) (hv : 0 < v)
    (ha : Summable (original D E v c (Kernel.F J L u v c))) :
    HasSum (fun b => ∑' z, packet T J L i j u v c b z)
      ((∑' p, original D E v c (Kernel.F J L u v c) p) -
       P c i j v 0 0 * transform (c*Q) (Kernel.F J L u v c) 0) := by
  apply ((original_sum T J L D E u v c ha).sub
    ((zero_sum T J L hu hv c (c*Q) H).mul_left (P c i j v 0 0))).congr_fun
  exact fun b => (packet_sum T J L A i j hu hv b).tsum_eq


theorem reassemble (A : Formula) (H : MellinBounds.Inputs)
    (i : Period Q D) (j : Period Q E)
    (hχ : ∀ n : ℕ, D.χ n = J.D.value n) (hψ : ∀ n : ℕ, E.χ n = L.D.value n)
    (hk : 6 ≤ Sieve.K J) (hl : 6 ≤ Sieve.K L) (hu : 0 < u) (hv : 0 < v) :
    HasSum (fun b => ∑' z, packet T J L i j u v c b z)
      ((∑' p, original D E v c (Kernel.F J L u v c) p) -
       P c i j v 0 0 * transform (c*Q) (Kernel.F J L u v c) 0) := by
  apply boxes T J L A H i j hu hv
  have hs := OffSeries.mixed_absolute J L D E hχ hψ H hk hl hu hv
  have hin : Function.Injective (fun p : ℕ × ℕ => (c-1,p)) :=
    fun _ _ he => congrArg Prod.snd he
  have hc : c-1+1 = c := Nat.sub_add_cancel (NeZero.pos c)
  exact (hs.comp_injective hin).congr fun p => by dsimp; rw [hc]

/-- For unequal conductors no full-quadrant Fourier integral remains. -/
theorem mixed_boxes (A : Formula) (H : MellinBounds.Inputs)
    (i : Period Q D) (j : Period Q E)
    (hχ : ∀ n : ℕ, D.χ n = J.D.value n) (hψ : ∀ n : ℕ, E.χ n = L.D.value n)
    (hk : 6 ≤ Sieve.K J) (hl : 6 ≤ Sieve.K L) (hu : 0 < u) (hv : 0 < v)
    (hlt : E.q < D.q) :
    HasSum (fun b => ∑' z, packet T J L i j u v c b z)
      (∑' p, original D E v c (Kernel.F J L u v c) p) := by
  have h := reassemble (c:=c) T J L A H i j hχ hψ hk hl hu hv
  rwa [mixed_zero additive i j v hlt,zero_mul,sub_zero] at h

theorem square_integral (J : Instance) (N u v : ℕ) :
    transform N (Kernel.F J J u v J.D.q) 0 = (Complement.I₀ J u v:ℂ) := by
  rw [transform_zero,Kernel.zero]

/-- One modulus in the square, retaining the full zero term exactly
at the unique modulus q. -/
theorem square_boxes (A : Formula) (H : MellinBounds.Inputs)
    (i : Period Q D) (hχ : ∀ n : ℕ, D.χ n = J.D.value n) (hq : D.q = J.D.q)
    (hk : 6 ≤ Sieve.K J) (hu : 0 < u) (hv : 0 < v) :
    HasSum (fun b => ∑' z, packet T J J i i u v c b z)
      ((∑' p, original D D v c (Kernel.F J J u v c) p) -
       P c i i v 0 0 * (Complement.I₀ J u v:ℂ)) := by
  have h := reassemble (c:=c) T J J A H i i hχ hχ hk hk hu hv
  by_cases he : c = D.q
  · have eq : transform (c*Q) (Kernel.F J J u v c) 0 = (Complement.I₀ J u v:ℂ) := by
      rw [he,hq,square_integral]
    rwa [eq] at h
  · rw [other_moduli i i v he,zero_mul] at h ⊢
    exact h

end QuadraticTwists.DoublePoisson
