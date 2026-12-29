import HilbertCanonicalHaar
import HilbertWWIndexSupport

/-! §24. Every ideal prime to S in the manuscript's norm range
is represented by its actual exponents on Places S K. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain Finset
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
  {S : Set (Ideal (𝓞 F))} {K : ℝ}
local notation "P" => FinitePlace F

def heckeExponents (I : Ideal (𝓞 F)) (q : Places S K) : ℕ := localExponent I (goodPlace q)

theorem full_index {I : Ideal (𝓞 F)}
    (hl : 1 ≤ (Ideal.absNorm I:ℝ)) (hu : (Ideal.absNorm I:ℝ) ≤ K)
    (hc : ∀ w : P, w.maximalIdeal.asIdeal ∈ S → ¬ w.maximalIdeal.asIdeal ∣ I) :
    idealIndex (heckeExponents (S:=S) (K:=K) I) = I := by
  have hn : 0 < Ideal.absNorm I := by exact_mod_cast (zero_lt_one.trans_le hl)
  have hi : I ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mpr hn.ne'
  let G := univ.image (goodPlace (S:=S) (K:=K))
  have hs (w : P) (hw : w ∉ G) : localExponent I w = 0 := by
    by_contra hh
    have hd := (Associates.count_ne_zero_iff_dvd hi w.maximalIdeal.irreducible).mp hh
    have hle : Ideal.absNorm w.maximalIdeal.asIdeal ≤ Ideal.absNorm I :=
      Nat.le_of_dvd hn (map_dvd Ideal.absNorm hd)
    let q : Places S K := ⟨w.maximalIdeal.asIdeal,w.maximalIdeal.ne_bot,w.maximalIdeal.isPrime,
      fun h => hc w h hd,le_trans (by exact_mod_cast hle : (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) ≤
        (Ideal.absNorm I:ℝ)) hu⟩
    exact hw (mem_image.mpr ⟨q,mem_univ _,FinitePlace.mk_maximalIdeal w⟩)
  obtain ⟨E,he,hp⟩ := ideal_places hi
  let f := fun w : P => w.maximalIdeal.asIdeal ^ localExponent I w
  calc
    idealIndex (heckeExponents (S:=S) (K:=K) I) = ∏ w ∈ G, f w := by
      unfold G
      rw [prod_image good_inj.injOn]
      apply prod_congr rfl
      intro q _
      unfold f
      rw [show (goodPlace q).maximalIdeal.asIdeal = q.val from
        congrArg HeightOneSpectrum.asIdeal (FinitePlace.maximalIdeal_mk (goodPrime q))]
      rfl
    _ = ∏ w ∈ G ∪ E, f w := prod_subset subset_union_left
      (fun w _ hw => by simp [f,hs w hw])
    _ = ∏ w ∈ E, f w := (prod_subset subset_union_right
      (fun w _ hw => by simp [f,he w hw])).symm
    _ = I := hp

theorem good_disjoint (E : Finset P) (h : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S) (K : ℝ) :
    Disjoint E (univ.image (goodPlace (S:=S) (K:=K))) := by
  rw [Finset.disjoint_left]
  intro w hw hg
  obtain ⟨q,_,rfl⟩ := mem_image.mp hg
  have hs := h _ hw
  unfold goodPlace at hs
  rw [FinitePlace.maximalIdeal_mk] at hs
  exact q.property.2.2.1 hs

end QuadraticTwists.Hilbert.Hecke
