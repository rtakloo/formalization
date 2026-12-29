import HilbertLatticeCS

/-! §27. Both directions in (qcs) on the additive group of the lattice. -/
namespace QuadraticTwists.Hilbert.Boxes
open Finset Real
variable {L : Type} [AddCommGroup L]

def skewShift : L →+ L × L where
  toFun a := (a,-a)
  map_zero' := by simp
  map_add' a b := by simp [neg_add,add_comm]

def firstShift : L →+ L × L where
  toFun a := (a,0)
  map_zero' := rfl
  map_add' a b := by simp

theorem skew_cs (B T : Finset (L × L)) (S R : Finset L)
    (f : L × L → ℂ) (A : L → ℂ)
    (h : ∀ b ∈ S, ∀ z ∈ T, z-(b,-b) ∈ B) (hs : ∀ z, z ∉ T → f z = 0)
    (ha : ∀ z, ‖A z‖ ≤ 1) (hr : ∀ a ∈ S, ∀ b ∈ S, a-b ∈ R) :
    ((S.card:ℝ) * ‖∑ z ∈ T, A (z.1+z.2) * f z‖)^2 ≤
      B.card * (S.card * ∑ j ∈ R, ‖corr T f (fun _ => 1) (j,-j)‖) := by
  have H := lattice_cs B T S R skewShift f (fun z => A (z.1+z.2))
    (fun _ => 1) (fun _ => 1) h hs (fun _ _ _ => rfl)
    (fun b _ z => congrArg A (show (z.1+b)+(z.2+ -b) = z.1+z.2 by abel))
    (fun _ _ => zero_le_one) (fun z _ => by simpa using ha (z.1+z.2)) hr
  simpa [skewShift] using H

theorem horizontal_cs (B T : Finset (L × L)) (S R : Finset L)
    (f : L × L → ℂ) (A : L → ℂ) (Ω : L → ℝ)
    (h : ∀ b ∈ S, ∀ z ∈ T, z-(b,0) ∈ B) (hs : ∀ z, z ∉ T → f z = 0)
    (hw : ∀ y, 0 ≤ Ω y) (ha : ∀ y, A y ≠ 0 → 1 ≤ Ω y)
    (hr : ∀ a ∈ S, ∀ b ∈ S, a-b ∈ R) :
    ((S.card:ℝ) * ‖∑ z ∈ T, A z.2 * f z‖)^2 ≤
      (∑ z ∈ B, (‖A z.2‖ / √(Ω z.2))^2) *
        (S.card * ∑ j ∈ R, ‖corr T f (fun z => Ω z.2) (j,0)‖) := by
  refine lattice_cs B T S R firstShift f (fun z => A z.2)
    (fun z => Ω z.2) (fun z => ‖A z.2‖ / √(Ω z.2)) h hs
    (by simp [firstShift]) (by simp [firstShift]) (fun z _ => hw z.2) ?_ hr
  intro z _
  by_cases hz : A z.2 = 0
  · simp [hz]
  rw [div_mul_cancel₀ _ (sqrt_pos.mpr (zero_lt_one.trans_le (ha z.2 hz))).ne']

end QuadraticTwists.Hilbert.Boxes
