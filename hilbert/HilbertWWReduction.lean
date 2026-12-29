import HilbertWW
import HilbertWWCell

/-! §§24–25 to §28. Reduce WW at epsilon 1/4 to the unfolded cell
identity and pointwise local majorants. The shell sum is proved here. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Real Finset NumberField Boxes
open scoped Classical

theorem ww_from_cells {F V α ι : Type} [Field F] [NumberField F] [Fintype V]
    [DecidableEq V] (v₀ : V) (S : Set (Ideal (𝓞 F))) (s : Finset ι)
    (v : ι → ℝ) (a : ι → Ideal (𝓞 F) → ℝ) {B C b K : ℝ}
    (hb : 0 < b) (hc : 0 ≤ C) (hk : 1 ≤ K)
    (cells : ∀ m : Ideal (𝓞 F), 1 ≤ (Ideal.absNorm m:ℝ) → (Ideal.absNorm m:ℝ) ≤ K →
      (∀ q ∈ S, ¬ q ∣ m) →
      let N := (Ideal.absNorm m:ℝ)
      let M := b*N/K^2
      ∃ (T : (V → ℤ) → Finset α) (X : α → V → ℝ) (f : α → ℂ),
        ((↑((∑ i ∈ s, v i * a i m) - B * (if m = ⊤ then 1 else 0)) : ℂ) =
          ∑' z, ∑ x ∈ T z, f x) ∧
        (∀ z x, x ∈ T z → ∀ j, |X x j| ≤ side (z j)) ∧
        (∀ x y, x ≠ y → 1/M ≤ ∏ j, |X x j-X y j|) ∧
        (∀ x, 1/M ≤ ∏ j, |X x j|) ∧
        (∀ z x, x ∈ T z → ‖f x‖ ≤ C*N^(1/8:ℝ) * ∏ j, min 1 (side (z j)^(-3/2:ℝ)))) :
    ∃ D : ℝ, 0 ≤ D ∧ WW S K B D s v a := by
  let H := (∑' n, profile (1/8) n)^Fintype.card V
  have hH : 0 ≤ H := pow_nonneg (tsum_nonneg fun n => profile_nonneg _ n) _
  let D := (2^Fintype.card V+1)*C*b^(3/2-1/8:ℝ)*H
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨D,hd,?_⟩
  intro m h1 h2 hs
  let N := (Ideal.absNorm m:ℝ)
  have hn : 0 < N := zero_lt_one.trans_le h1
  have kp := zero_lt_one.trans_le hk
  obtain ⟨T,X,f,eq,box,sep,hx,hf⟩ := cells m h1 h2 hs
  have h := (open_sum (fun z => ∑ x ∈ T z, f x)
    (by positivity : 0 ≤ (2^Fintype.card V+1)*(C*N^(1/8:ℝ))*(b*N/K^2)^(3/2-1/8:ℝ))
    (by norm_num : (0:ℝ) < 1/8) (by norm_num)
    (fun z => cell_bound v₀ (T z) X z f (by positivity) (by positivity) (by norm_num)
      (box z) (fun x _ y _ => sep x y) (fun x _ => hx x) (hf z))).2
  rw [← eq,Complex.norm_real,Real.norm_eq_abs] at h
  apply h.trans
  calc
    _ = D*K^(-3+1/4:ℝ)*N^(3/2:ℝ) := by
      change _ * H = _
      unfold D
      have he := ww_scale (e:=1/8) hb hn kp
      rw [show (-3+2*(1/8):ℝ) = -3+1/4 by norm_num] at he
      linear_combination (2^Fintype.card V+1)*C*H * he
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le h1 (by norm_num : (3/2:ℝ) ≤ 3/2+1/4)) (by positivity)

end QuadraticTwists.Hilbert.Hecke
