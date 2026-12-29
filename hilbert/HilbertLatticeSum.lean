import HilbertPoissonIdentity

/-! §27. The classical Poisson formula at the packet is the external input. -/
namespace QuadraticTwists.Hilbert.Oscillation
open NumberField InfinitePlace Finset
variable {F : Type} [Field F] [NumberField F] [DecidableEq (InfinitePlace F)]
local notation "V" => InfinitePlace F

theorem lattice_sum (hr : ∀ w : V, IsReal w) (Λ dual : AddSubgroup F)
    {d : F} (hd : d ≠ 0) (hi : ∀ x ∈ dual, ∃ a : 𝓞 F, (a:F) = d*x)
    {L C : V → ℝ} {b : ℕ} (v : V) (a : ∀ j, LocalAxis (L j) (C j) b)
    (W : V → ℝ) {cov K τ B : ℝ}
    (hc : 0 < cov) (hk : 1 ≤ K) (hC : ∀ j, 0 ≤ C j)
    (hw : ∀ j, 0 < W j) (hl : ∀ j, 1 ≤ L j) (hb : Fintype.card V+1 ≤ b)
    (cap : K^τ * (∏ j, L j) ≤ ∏ j, W j)
    (small : 1 < clearance d*K^(τ/2:ℝ)) (order : B ≤ τ/(2*Fintype.card V) * b)
    (h : HasSum (fun x : dual => transform (packet a W) (arch hr x.val)/(cov:ℂ))
      (∑' x : Λ, packet a W (arch hr x.val))) :
    let R := (∏ j, W j)/cov
    ‖∑' x : Λ, packet a W (arch hr x.val)‖ ≤ R*(∏ j, C j)/(∏ j, L j) +
      2 * ((4:ℝ)^Fintype.card V+1) * (R*(∏ j, C j)*K^(-B)) := by
  have he := split_poisson a W (fun x : dual => arch hr x.val)
    (by funext w; simp [arch]) cov _ h
  refine normalized_poisson v a W (fun x : {x : dual // x ≠ 0} => arch hr x.val.val)
    _ hc hk (clearance_pos hd) hC hw hl hb cap small order ?_ ?_ he
  · intro x y hxy
    exact arch_sep hr dual hd hi (x := x.val) (y := y.val) (fun e => hxy (Subtype.ext e))
  · intro x
    exact arch_min hr hd (show (x.val.val : F) ≠ 0 from fun e => x.property (Subtype.ext e))
      (hi _ x.val.property)

end QuadraticTwists.Hilbert.Oscillation
