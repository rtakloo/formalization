import HilbertPairing

/-! §27. Fix the lattice first. The separation constant works for
every packet and all choices of anisotropic lengths. -/
namespace QuadraticTwists.Hilbert.Oscillation
open NumberField InfinitePlace Finset
open scoped nonZeroDivisors Classical
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F

theorem ideal_poisson (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {L C : V → ℝ} {b : ℕ} (_v : V) (a : ∀ j, LocalAxis (L j) (C j) b)
      (W : V → ℝ) {K τ B : ℝ},
    1 ≤ K → (∀ j, 0 ≤ C j) → (∀ j, 0 < W j) → (∀ j, 1 ≤ L j) →
    Fintype.card V+1 ≤ b → K^τ * (∏ j, L j) ≤ ∏ j, W j →
    1 < c*K^(τ/2:ℝ) → B ≤ τ/(2*Fintype.card V) * b →
    let e := arch (F := F) IsTotallyReal.isReal
    let total := ∑' x : groupOf I.val, packet a W (e x.val)
    HasSum (fun x : groupOf (FractionalIdeal.dual ℤ ℚ I.val) =>
      transform (packet a W) (e x.val)/(idealCov I:ℂ)) total →
    let R := (∏ j, W j)/idealCov I
    ‖total‖ ≤ R*(∏ j, C j)/(∏ j, L j) +
      2 * ((4:ℝ)^Fintype.card V+1) * (R*(∏ j, C j)*K^(-B)) := by
  obtain ⟨d,hd,hi⟩ := clear_group (FractionalIdeal.dual ℤ ℚ I.val)
  refine ⟨clearance d,clearance_pos hd,?_⟩
  intro L C b v a W K τ B hk hC hw hl hb cap small order e total h
  exact lattice_sum IsTotallyReal.isReal (groupOf I.val) _ hd hi v a W
    (idealCov_pos I) hk hC hw hl hb cap small order h

end QuadraticTwists.Hilbert.Oscillation
