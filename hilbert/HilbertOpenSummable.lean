import HilbertUpperSummable
import HilbertWWLocalTrace

/-! §25. Summability of the open rational terms directly from absolute
local packets. The signed trace and the kernel identity are not used. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Oscillation
open scoped Classical nonZeroDivisors
variable {F G U : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
  [AddGroup G] [MeasurableSpace G] [Countable G] [AddAction G U]
  [MeasurableSpace U] [MeasurableVAdd G U] {μ : Measure U}
  [VAddInvariantMeasure G U μ] {s : Set U}
local notation "V" => InfinitePlace F
local notation "P" => FinitePlace F
variable {S : Set (Ideal (𝓞 F))} {K : ℝ}

theorem open_summable (h : IsAddFundamentalDomain G s μ)
    (v : V) (n : V → ℕ) (hn : ∀ j, 3 ≤ n j) (r : Places S K → ℕ)
    (L : Ideal (𝓞 F)) (hb : 0 < (Ideal.absNorm L:ℝ))
    (Y : P → Type) [∀ w, MeasureSpace (Y w)] [∀ w, SigmaFinite (volume : Measure (Y w))]
    (E : Finset P) (d : P → ℝ) (u : Fˣ → U → ℂ)
    (pres : ∀ x, ¬ (u x =ᵐ[μ] fun _ => 0) → (∀ j, 0 < coords x j) ∧
      detSupport L r x ∧ localPacket Y μ n r E d x (u x)) :
    ∀ᵐ z ∂μ.restrict s, Summable fun p : Fˣ × G => u p.1 (p.2 +ᵥ z) := by
  letI : Countable Fˣ := Function.Injective.countable (f:=fun x : Fˣ => (x:F)) Units.ext
  let C := ∏ w ∈ E, max 1 (d w)
  have hc : 0 ≤ C := prod_nonneg fun _ _ => zero_le_one.trans (le_max_left _ _)
  have hL : L ≠ ⊥ := by intro e; simp [e] at hb
  have hI : idealIndex r ≠ 0 := prod_ne_zero_iff.mpr fun q _ => pow_ne_zero _ q.property.1
  have hm : 0 < (Ideal.absNorm (idealIndex r):ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)
  let H := (C*divisorCost F 1)*(Ideal.absNorm (idealIndex r):ℝ)^(1:ℝ)
  have hh : 0 ≤ H := by unfold H divisorCost lossBase; positivity
  let M := fun x => ∫ z, ‖u x z‖ ∂μ
  have hmass (x) (hx : M x ≠ 0) : ¬ (u x =ᵐ[μ] fun _ => 0) := by
    intro e
    apply hx
    unfold M
    have en : (fun z => ‖u x z‖) =ᵐ[μ] fun _ => (0:ℝ) := by
      filter_upwards [e] with z ez
      simp [ez]
    rw [integral_congr_ae en]
    simp
  have data (x) : Integrable (u x) μ ∧
      (M x ≠ 0 → M x ≤ absCost n H * ∏ j, min 1 (coords x j^(-3/2:ℝ))) := by
    by_cases e : u x =ᵐ[μ] fun _ => 0
    · exact ⟨(integrable_zero _ _ _).congr e.symm,fun hx => (hmass x hx e).elim⟩
    obtain ⟨ht,_,hp⟩ := pres x e
    obtain ⟨hi,hu,_⟩ := cylinder_bound Y n hn r goodPlace good_inj hc zero_lt_one x ht _
      (present_local Y hp)
    exact ⟨hi,fun _ => hu⟩
  have hcost : 0 ≤ absCost n H :=
    mul_nonneg hh (prod_nonneg fun j _ => by unfold archLoss; positivity)
  have hmem (x) (hx : M x ≠ 0) := index_support L r hL x (pres x (hmass x hx)).2.1
  refine unfold_summable_ae h u (fun x => (data x).1)
    (open_absolute v h u (fun x => (data x).1) coords (mul_pos hb hm) hcost
      (fun x hx => (pres x (hmass x hx)).1) ?_ ?_ (fun x => (data x).2)).1
  · intro x hx y hy hxy
    exact inverse_sep IsTotallyReal.isReal L (idealIndex r) hb hm
      (hmem x hx) (hmem y hy) (fun e => hxy (Units.ext (inv_injective e)))
  intro x hx
  have hp : 0 < (Ideal.absNorm (L * idealIndex r):ℝ) := by
    rw [map_mul,Nat.cast_mul]
    exact mul_pos hb hm
  simpa only [map_mul,Nat.cast_mul,coords] using inverse_min IsTotallyReal.isReal _
    hp (inv_ne_zero x.ne_zero) (hmem x hx)

end QuadraticTwists.Hilbert.Hecke
