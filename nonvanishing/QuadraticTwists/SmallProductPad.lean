import QuadraticTwists.SmallProductMarks
import QuadraticTwists.CrossCommon

/-! # Theorem 20.3. Padding two distinct mollifiers under a Hecke walk

An ambient box only supplies the indexing set. The two original
mollifiers keep their own forbidden sets and normalizers. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve.SmallProduct
open Finset Real Squarefree Joint Joint.Cross HarmonicBox SharpDiagonal
open scoped Classical

structure Fits (R : Pair) (A L G : Box) : Prop where
  left : L.support ⊆ A.support
  right : G.support ⊆ A.support
  lengthL : L.X = A.X
  lengthG : G.X = A.X
  twistL : L.J.D = R.D₁
  twistG : G.J.D = R.D₂

theorem restricted_eq (A L : Box) (h : L.support ⊆ A.support) (hx : L.X = A.X) :
    restricted L.support A.support A.X = CrossPad.extend L h (Squarefree.cut L.p L.X) := by
  funext m
  by_cases hm : m ∈ Set.range (CrossPad.pad L h)
  · obtain ⟨n,rfl⟩ := hm
    have hg : (∏ i : A.Place, mask L.support i.val (CrossPad.pad L h n i)) = 1 := by
      refine prod_eq_one fun i _ => ?_
      by_cases hi : i.val ∈ L.support <;> simp [mask,CrossPad.pad,hi]
    have he : index (pr A.support) (CrossPad.pad L h n) = index L.p n := by
      rw [← ix_cast,← CrossPad.num_pad L h n,CrossPad.num,Nat.cast_prod]
      exact prod_congr rfl fun i _ => by simp [pr]
    rw [restricted,hg,one_mul,CrossPad.extend_pad,Squarefree.cut,Squarefree.cut,he,hx]
  obtain ⟨j,hj,he⟩ := CrossPad.off L h hm
  rw [CrossPad.extend_off L h _ hm,restricted,prod_eq_zero (mem_univ j)
    (show mask L.support j.val (m j) = 0 from if_pos ⟨he,hj⟩),zero_mul]

def masked (A L G : Box) (M : A.Place → Block) (i : A.Place) : Block :=
  fun a b => mask L.support i.val a * mask G.support i.val b * M i a b

theorem mask_form (A L G : Box) (M : A.Place → Block) :
    form (masked A L G M) (cut A.p A.X) (cut A.p A.X) =
      form M (restricted L.support A.support A.X) (restricted G.support A.support A.X) := by
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  rw [show A.p = pr A.support from rfl]
  simp only [tensor,masked,restricted,prod_mul_distrib,pr,Box.p]
  ring

variable {R : Pair} {A L G : Box}

theorem pad_walk (h : Fits R A L G) {f : ℕ → ℝ} {c : ℝ} {g : A.Place → ℕ → ℝ}
    (hf : Offset.Factors A univ f c g) :
    MixedTransport.paired L G (WalkTrace.contract f 1) =
      c * form (masked A L G (changed R A g)) (cut A.p A.X) (cut A.p A.X) := by
  rw [mask_form,restricted_eq A L h.left h.lengthL,restricted_eq A G h.right h.lengthG]
  let w := cut L.p L.X
  let v := cut G.p G.X
  have he := congruence (blocks R A g) (fun i => inv (A.p i))
    (CrossPad.extend L h.left w) (CrossPad.extend G h.right v)
  rw [← show _ = form (changed R A g) _ _ from he]
  change _ = c * form (blocks R A g)
    (Squarefree.coeff CrossPad.prime (CrossPad.extend L h.left w))
    (Squarefree.coeff CrossPad.prime (CrossPad.extend G h.right v))
  unfold form
  simp only [mul_sum]
  refine Fintype.sum_of_injective _ (CrossPad.pad_inj L h.left) _ _ ?_ ?_
  · intro m hm
    simp [CrossPad.coeff_off L h.left w hm]
  intro m
  refine Fintype.sum_of_injective _ (CrossPad.pad_inj G h.right) _ _ ?_ ?_
  · intro n hn
    simp [CrossPad.coeff_off G h.right v hn]
  intro n
  have hh := entries R (CrossPad.pad L h.left m) (CrossPad.pad G h.right n) hf
  change entry R.D₁ R.D₂ f (CrossPad.num (CrossPad.pad L h.left m))
    (CrossPad.num (CrossPad.pad G h.right n)) = _ at hh
  rw [CrossPad.num_pad,CrossPad.num_pad] at hh
  rw [CrossPad.pad_coeff,CrossPad.pad_coeff,h.twistL,h.twistG]
  rw [mul_left_comm c, tensor,← hh]
  simp only [entry,WalkTrace.contract,one_mul]
  rfl

theorem masked_initial (h : Fits R A L G) (i : A.Place) :
    masked A L G (changed R A (start R A)) i = plain R L.support G.support i.val := by
  have he : blocks R A (start R A) i =
      MixedKernel.block (alpha R.D₁ i.val) (alpha R.D₂ i.val) := by
    have hp := in_support A _ i.property
    funext a b
    cases a <;> cases b <;> simp [blocks,block,start,crossCoeff_one,crossCoeff_prime _ _ hp,
      crossCoeff_square _ _ hp,MixedKernel.block,add_comm]
  funext a b
  rw [masked,plain,changed,he]
  by_cases ha : a = true ∧ i.val ∉ L.support
  · simp [mask,ha]
  by_cases hb : b = true ∧ i.val ∉ G.support
  · simp [mask,hb]
  congr 1
  rw [← show A.p i = (i.val:ℝ) from rfl,← cross_local (A.prime_gt i),
    ← mixed_local_sign R A]
  refine sum_congr rfl fun m _ => ?_
  by_cases hma : m = true ∧ a = false
  · simp [transpose,hma.1,hma.2,inv]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  by_cases hnb : n = true ∧ b = false
  · simp [hnb.1,hnb.2,inv]
  congr 1
  apply CrossPad.restricted (A.prime_gt i)
  · intro hm
    have ha' : a = true := by cases a <;> simp [hm] at hma ⊢
    have hi : i.val ∈ L.support := by by_contra hn; exact ha ⟨ha',hn⟩
    rw [← h.twistL]
    exact alpha_support L ⟨i.val,hi⟩
  intro hn
  have hb' : b = true := by cases b <;> simp [hn] at hnb ⊢
  have hi : i.val ∈ G.support := by by_contra hv; exact hb ⟨hb',hv⟩
  rw [← h.twistG]
  exact alpha_support G ⟨i.val,hi⟩

end QuadraticTwists.Arithmetic.Sieve.SmallProduct
