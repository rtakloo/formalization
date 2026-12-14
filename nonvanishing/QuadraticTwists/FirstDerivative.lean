import QuadraticTwists.Lattice
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # The first derivative test in radians -/
noncomputable section
namespace QuadraticTwists.Lattice
open Finset

/-- The complex exponential has a uniformly linear chord on [0,1/8]. -/
theorem chord {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/8) :
    x/2 ≤ ‖e x - 1‖ ∧ ‖e x - 1‖ ≤ 2*x := by
  have h : ‖(x:ℂ) * Complex.I‖ = x := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]
  have h' : ‖(x:ℂ) * Complex.I‖ ≤ 1 := h.trans_le (by linarith)
  have hl := Complex.norm_exp_sub_one_sub_id_le h'
  have hh := Complex.norm_exp_sub_one_le h'
  have hb := norm_sub_norm_le ((x:ℂ)*Complex.I) (Complex.exp ((x:ℂ)*Complex.I) - 1)
  rw [norm_sub_rev ((x:ℂ)*Complex.I) (Complex.exp ((x:ℂ)*Complex.I) - 1)] at hb
  rw [h] at hl hh hb
  unfold e
  exact ⟨by nlinarith,hh⟩

def reciprocal (x : ℝ) := (e x-1)⁻¹

theorem reciprocal_bound {x : ℝ} (hx : 0 < x) (hu : x ≤ 1/8) :
    ‖reciprocal x‖ ≤ 2/x := by
  rw [reciprocal,norm_inv]
  have h := inv_anti₀ (show 0 < x/2 by positivity) (chord hx.le hu).1
  exact h.trans_eq (by ring)

/-- The variation estimate telescopes without computing any argument
of a complex number or choosing a branch of its logarithm. -/
theorem reciprocal_diff {x y : ℝ} (hx : 0 < x) (hle : x ≤ y) (hy : y ≤ 1/8) :
    ‖reciprocal y - reciprocal x‖ ≤ 8/x - 8/y := by
  have hp := hx.trans_le hle
  have h₁ := (chord hx.le (hle.trans hy)).1
  have h₂ := (chord hp.le hy).1
  have hn : e x - 1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h₁)
  have hn' : e y - 1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h₂)
  have he : e x * (e (y-x)-1) = e y - e x := by
    rw [mul_sub,mul_one,e,e,e,← Complex.exp_add,← add_mul,← Complex.ofReal_add,add_sub_cancel]
  have hu : ‖e x - e y‖ ≤ 2*(y-x) := by
    rw [norm_sub_rev,← he,norm_mul,e_norm,one_mul]
    exact (chord (by linarith : 0 ≤ y-x) (by linarith)).2
  rw [show reciprocal y - reciprocal x =
      (e x - e y)/((e y - 1)*(e x - 1)) by unfold reciprocal; field_simp,
    norm_div,norm_mul]
  calc
    _ ≤ (2*(y-x))/(y/2*(x/2)) := by
      exact div_le_div₀ (by linarith) hu (by positivity) (by gcongr)
    _ = _ := by field_simp; ring

/-- A synthetic final increment δ(b) lets the estimate include
the one-point case with no separate argument. -/
theorem step_sum {a b : ℤ} {f : ℤ → ℂ} {δ : ℤ → ℝ} (hab : a ≤ b)
    (hf : ∀ m, ‖f m‖ = 1) (hδ : ∀ m, a ≤ m → m ≤ b → 0 < δ m ∧ δ m ≤ 1/8)
    (hdec : ∀ m, a ≤ m → m < b → δ (m+1) ≤ δ m)
    (he : ∀ m, a ≤ m → m < b → f (m+1) = f m * e (δ m)) :
    ‖∑ m ∈ Icc a b, f m‖ ≤ 11 / δ b := by
  have haux (m : ℤ) (ha : a ≤ m) : m ≤ b →
      ‖(∑ j ∈ Ico a m, f j) - reciprocal (δ m) * f m‖ ≤ 8 / δ m := by
    refine Int.le_induction (P := fun m => m ≤ b →
      ‖(∑ j ∈ Ico a m, f j) - reciprocal (δ m) * f m‖ ≤ 8 / δ m) ?_ ?_ m ha
    ·
      intro h
      rw [Ico_self,sum_empty,zero_sub,norm_neg,norm_mul,hf,mul_one]
      obtain ⟨hp,hu⟩ := hδ a le_rfl h
      exact (reciprocal_bound hp hu).trans (by gcongr; norm_num)
    · intro m hm ih
      intro h
      obtain ⟨hp,hu⟩ := hδ m hm (by omega)
      have hn : e (δ m) - 1 ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (chord hp.le hu).1)
      have hid : reciprocal (δ m) * (f (m+1) - f m) = f m := by
        rw [he m hm (by omega),reciprocal]
        field_simp
        ring
      have hi : Ico a (m+1) = insert m (Ico a m) := by
        ext
        simp only [mem_insert,mem_Ico]
        omega
      rw [hi,sum_insert (by simp),
        show f m + ∑ j ∈ Ico a m, f j - reciprocal (δ (m+1)) * f (m+1) =
            ((∑ j ∈ Ico a m, f j) - reciprocal (δ m) * f m) +
              (reciprocal (δ m) - reciprocal (δ (m+1))) * f (m+1) by
          linear_combination -hid]
      apply (norm_add_le _ _).trans
      rw [norm_mul,hf,mul_one]
      exact (add_le_add (ih (by omega))
        (reciprocal_diff (hδ (m+1) (by omega) h).1 (hdec m hm (by omega)) hu)).trans_eq (by ring)
  have hi : Icc a b = insert b (Ico a b) := by
    ext
    simp only [mem_insert,mem_Ico,mem_Icc]
    omega
  obtain ⟨hp,hu⟩ := hδ b hab le_rfl
  rw [hi,sum_insert (by simp),
    show f b + ∑ j ∈ Ico a b, f j = ((∑ j ∈ Ico a b, f j) - reciprocal (δ b) * f b) +
      (reciprocal (δ b) * f b + f b) by ring]
  apply (norm_add_le _ _).trans
  apply (add_le_add (haux b hab le_rfl) (norm_add_le _ _)).trans
  rw [norm_mul,hf,mul_one]
  have hrec := reciprocal_bound hp hu
  have hi : 1 ≤ 1/δ b := (le_div_iff₀ hp).mpr (by linarith)
  exact (add_le_add le_rfl (add_le_add hrec hi)).trans_eq (by ring)

/-- A universal first derivative bound with the endpoint cost included. -/
theorem firstDerivative : ∃ C : ℝ, 1 ≤ C ∧ FirstDerivative C := by
  refine ⟨11, by norm_num, ?_⟩
  intro s g l hl h₀ hinterval hdiff hmono
  by_cases hs : s.Nonempty
  · let a := s.min' hs
    let b := s.max' hs
    have ha : a ∈ s := min'_mem _ _
    have hb : b ∈ s := max'_mem _ _
    have hab : a ≤ b := le_max' _ _ ha
    have heq : s = Icc a b := by
      ext m
      exact ⟨fun hm => mem_Icc.mpr ⟨min'_le _ _ hm,le_max' _ _ hm⟩,
        fun hm => hinterval _ ha _ hb m (mem_Icc.mp hm).1 (mem_Icc.mp hm).2⟩
    let δ := fun m : ℤ => if m < b then g (↑(m+1:ℤ)) - g m else l
    have hδ (m : ℤ) (hm : a ≤ m) (hm' : m < b) :
        ∃ ξ : ℝ, m ≤ ξ ∧ ξ ≤ (↑(m+1:ℤ):ℝ) ∧
          deriv g ξ = δ m ∧ l ≤ δ m ∧ δ m ≤ 1/8 := by
      have hx : (a:ℝ) ≤ m := by exact_mod_cast hm
      have hy : (↑(m+1:ℤ):ℝ) ≤ b := by exact_mod_cast (show m+1 ≤ b by omega)
      have ht : (m:ℝ) < (↑(m+1:ℤ):ℝ) := by exact_mod_cast (show m < m+1 by omega)
      have hd (x : ℝ) (h : x ∈ Set.Icc (m:ℝ) (↑(m+1:ℤ):ℝ)) :=
        (hdiff _ ha _ hb x (hx.trans h.1) (h.2.trans hy)).1
      obtain ⟨ξ,hξ,hξ'⟩ := exists_deriv_eq_slope g ht
        (fun x h => (hd x h).continuousAt.continuousWithinAt)
        (fun x h => (hd x ⟨h.1.le,h.2.le⟩).differentiableWithinAt)
      have hde : deriv g ξ = δ m := by
        rw [hξ',show (↑(m+1:ℤ):ℝ)-(m:ℝ) = 1 by push_cast; ring,div_one]
        exact (if_pos hm').symm
      refine ⟨ξ,hξ.1.le,hξ.2.le,hde,?_⟩
      rw [← hde]
      exact (hdiff _ ha _ hb ξ (hx.trans hξ.1.le) (hξ.2.le.trans hy)).2
    have hlast : δ b = l := if_neg (lt_irrefl _)
    have hbounds (m : ℤ) (hm : a ≤ m) (hm' : m ≤ b) : l ≤ δ m ∧ δ m ≤ 1/8 := by
      rcases hm'.eq_or_lt with ht | ht
      · rw [ht,hlast]
        exact ⟨le_rfl,h₀⟩
      · obtain ⟨_,_,_,_,h₁,h₂⟩ := hδ m hm ht
        exact ⟨h₁,h₂⟩
    rw [heq]
    refine le_trans (step_sum (f := fun m => e (g m)) (δ := δ) hab
      (fun _ => e_norm _)
      (fun m hm hm' => ⟨hl.trans_le (hbounds m hm hm').1,(hbounds m hm hm').2⟩)
      ?_ ?_) (by rw [hlast])
    · intro m hm hm'
      by_cases hh : m+1 < b
      · obtain ⟨ξ,hξ,hξ',hde,_⟩ := hδ m hm hm'
        obtain ⟨ζ,hζ,hζ',hde',_⟩ := hδ (m+1) (by omega) hh
        rw [← hde',← hde]
        exact hmono _ ha _ hb ξ ζ ((show (a:ℝ) ≤ m by exact_mod_cast hm).trans hξ)
          (hξ'.trans hζ) (hζ'.trans (by exact_mod_cast (show m+1+1 ≤ b by omega)))
      · rw [show m+1 = b by omega,hlast]
        exact (hbounds m hm hm'.le).1
    · intro m _ hm
      dsimp only [δ,e]
      rw [if_pos hm,← Complex.exp_add,← add_mul,← Complex.ofReal_add,add_sub_cancel]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs,sum_empty,norm_zero]
    positivity

end QuadraticTwists.Lattice
