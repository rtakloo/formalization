import HilbertNormalization
import Mathlib.NumberTheory.NumberField.Embeddings
import Mathlib.NumberTheory.NumberField.Norm

/-! §27. A common denominator gives uniform product separation for
a fractional lattice in a totally real field. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Oscillation
open NumberField InfinitePlace Finset
variable {F : Type} [Field F] [NumberField F]

def arch (hr : ∀ w : InfinitePlace F, IsReal w) (x : F) (w : InfinitePlace F) :=
  embedding_of_isReal (hr w) x

theorem arch_norm (hr : ∀ w : InfinitePlace F, IsReal w) (x : F) :
    (∏ w, |arch hr x w|) = (↑|Algebra.norm ℚ x| : ℝ) := by
  rw [← prod_eq_abs_norm]
  refine prod_congr rfl fun w _ => ?_
  rw [mult,if_pos (hr w),pow_one,arch,← Real.norm_eq_abs,norm_embedding_of_isReal]

theorem arch_integral (hr : ∀ w : InfinitePlace F, IsReal w) (x : 𝓞 F) (hx : (x:F) ≠ 0) :
    1 ≤ ∏ w, |arch hr x w| := by
  rw [arch_norm,← Algebra.coe_norm_int]
  have h : x ≠ 0 := by intro he; apply hx; simp [he]
  exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr h : Algebra.norm ℤ x ≠ 0)

def clearance (d : F) : ℝ := 1 / (↑|Algebra.norm ℚ d| : ℝ)

theorem clearance_pos {d : F} (hd : d ≠ 0) : 0 < clearance d := by
  have hn : Algebra.norm ℚ d ≠ 0 := Algebra.norm_ne_zero_iff.mpr hd
  unfold clearance
  positivity

theorem arch_min (hr : ∀ w : InfinitePlace F, IsReal w) {d x : F}
    (hd : d ≠ 0) (hx : x ≠ 0) (hi : ∃ a : 𝓞 F, (a:F) = d*x) :
    clearance d ≤ ∏ w, |arch hr x w| := by
  obtain ⟨a,ha⟩ := hi
  have hp := arch_integral hr a (by rw [ha]; exact mul_ne_zero hd hx)
  rw [ha,arch_norm,map_mul,abs_mul,Rat.cast_mul] at hp
  rw [arch_norm,clearance]
  have hn : Algebra.norm ℚ d ≠ 0 := Algebra.norm_ne_zero_iff.mpr hd
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact hp

theorem arch_sep (hr : ∀ w : InfinitePlace F, IsReal w) (L : AddSubgroup F)
    {d : F} (hd : d ≠ 0) (hi : ∀ x ∈ L, ∃ a : 𝓞 F, (a:F) = d*x)
    {x y : L} (hxy : x ≠ y) :
    clearance d ≤ ∏ w, |arch hr x w - arch hr y w| := by
  simpa only [arch,map_sub] using arch_min hr hd
    (sub_ne_zero.mpr (fun h : (x:F) = y => hxy (Subtype.ext h)))
    (hi _ (L.sub_mem x.property y.property))

end QuadraticTwists.Hilbert.Oscillation
