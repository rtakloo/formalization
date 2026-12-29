import HilbertTTStrataCount

/-! §27, v1 lines 6142–6165. Choose the same valuation and residue
coloring for either coordinate, before imposing the cutoff on the sum.
Only occupied fibers with a nonzero coefficient need an amplitude bound. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Oscillation
open scoped Classical nonZeroDivisors
attribute [local instance] localMeas localBorel localProper
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
variable (I : FractionalIdeal (𝓞 F)⁰ F) (E : Finset (FinitePlace F))
variable (f : LocalTests F) (ν : ∀ w : E, Measure (fieldAt w.val)ˣ)

def ttStrataPoint (C : ℝ) (B : ℕ) (x : F) : Prop :=
  x ∈ groupOf I ∧ x ≠ 0 ∧ C * (∏ v, |arch IsTotallyReal.isReal x v|) ≤ B

def ttStrataValue (z y : F) : ℂ :=
  if hr : -z/y ≠ 1 then
    ∏ w : E, ∫ x, ttRegularValue w.val (f.test w.val) (ttEmb w.val (-z/y))
      (fun he => hr ((ttEmb w.val).injective (he.trans (map_one _).symm))) x
      ∂(ν w).prod (ν w)
  else 0

theorem tt_strata_table (hf : ∀ w : E, IsLocallyConstant (f.test w.val))
    [∀ w : E, (ν w).IsHaarMeasure] (mass : ∀ w : E, ν w (Units.val ⁻¹' unitShell w.val) = 1) :
    ∃ (C : ℝ) (n : E → ℕ), 0 < C ∧ (∀ w, 0 < n w) ∧ Finite (ttLabels E n) ∧
      ∀ B : ℕ, ∃ c : F → ttColors E B n, ∀ h : E → ℝ,
        ∃ T : ttColors E B n → ttColors E B n → ℂ, ∀ z y : F,
          ttStrataPoint I C B z → ttStrataPoint I C B y → -z/y ≠ 1 →
          (∀ w : E, ‖ttEmb w.val (z+y)‖ = h w) →
          ttStrataValue E f ν z y = T (c z) (c y) := by
  obtain ⟨C,hC,hscale⟩ := tt_lattice_scales E I
  obtain ⟨n,hn,hfin,ht⟩ := tt_residue_family E f ν hf mass
  refine ⟨C,n,hC,hn,hfin,?_⟩
  intro B
  obtain ⟨d,hd,hu⟩ := hscale B
  have hex (x : F) : ∃ j : ttOrders E B, ttStrataPoint I C B x →
      ∀ w : E, ‖ttEmb w.val x / d j w‖ = 1 := by
    by_cases hx : ttStrataPoint I C B x
    · obtain ⟨j,hj⟩ := hu x hx.1 hx.2.1 hx.2.2
      exact ⟨j,fun _ => hj⟩
    exact ⟨fun _ => ⟨0,Nat.succ_pos _⟩,fun h => (hx h).elim⟩
  choose j hj using hex
  refine ⟨fun x => (j x,ttLabel E n (d (j x)) x),?_⟩
  intro h
  choose T hT using fun a b => ht (d a) (d b) h (hd a) (hd b)
  refine ⟨fun a b => T a.1 b.1 (a.2,b.2),?_⟩
  intro z y hz hy hr hs
  rw [ttStrataValue,dif_pos hr]
  exact hT (j z) (j y) ⟨z,y,hj z hz,hj y hy,hs,hr⟩

theorem tt_strata_transfer (hf : ∀ w : E, IsLocallyConstant (f.test w.val))
    [∀ w : E, (ν w).IsHaarMeasure] (mass : ∀ w : E, ν w (Units.val ⁻¹' unitShell w.val) = 1) :
    ∃ (C : ℝ) (n : E → ℕ), 0 < C ∧ (∀ w, 0 < n w) ∧ Finite (ttLabels E n) ∧
    ∀ B : ℕ, ∃ c : F → ttColors E B n,
    ∀ (h : E → ℝ) (s : Finset (F × F)) (A : F → ℂ) (g : F × F → ℂ) (L M : ℝ),
      0 ≤ L → 0 ≤ M →
      (∀ p ∈ s, A (p.1+p.2) ≠ 0 →
        ttStrataPoint I C B p.1 ∧ ttStrataPoint I C B p.2 ∧ -p.1/p.2 ≠ 1 ∧
        (∀ w : E, ‖ttEmb w.val (p.1+p.2)‖ = h w) ∧
        ‖ttStrataValue E f ν p.1 p.2‖ ≤ L) →
      (∀ a b : ttColors E B n,
        ‖∑ p ∈ s.filter (fun p => c p.1 = a ∧ c p.2 = b), A (p.1+p.2) * g p‖ ≤ M) →
      ‖∑ p ∈ s, A (p.1+p.2) * (ttStrataValue E f ν p.1 p.2 * g p)‖ ≤
        ((((Nat.log 2 B + 1)^E.card * ∏ w : E,
          (Ideal.absNorm w.val.maximalIdeal.asIdeal)^(n w))^2 : ℕ) : ℝ) * (L*M) := by
  obtain ⟨C,n,hC,hn,hfin,hc⟩ := tt_strata_table I E f ν hf mass
  refine ⟨C,n,hC,hn,hfin,?_⟩
  intro B
  obtain ⟨c,ht⟩ := hc B
  refine ⟨c,?_⟩
  intro h s A g L M hL hM hs hb
  obtain ⟨T,hT⟩ := ht h
  letI := hfin
  apply tt_shift_loss E B n s c A (fun p => ttStrataValue E f ν p.1 p.2 * g p)
  intro a b
  let U := s.filter (fun p => c p.1 = a ∧ c p.2 = b)
  have he (p : F × F) (hp : p ∈ U) (ha : A (p.1+p.2) ≠ 0) :
      ttStrataValue E f ν p.1 p.2 = T a b ∧ ‖T a b‖ ≤ L := by
    obtain ⟨hm,ha',hb'⟩ := mem_filter.mp hp
    obtain ⟨hz,hy,hr,hh,hl⟩ := hs p hm ha
    have eq := hT _ _ hz hy hr hh
    rw [ha',hb'] at eq
    exact ⟨eq,eq ▸ hl⟩
  by_cases H : ∃ p ∈ U, A (p.1+p.2) ≠ 0
  · obtain ⟨p,hp,ha⟩ := H
    refine le_trans ?_ (mul_le_mul (he p hp ha).2 (hb a b) (norm_nonneg _) hL)
    rw [← norm_mul,mul_sum]
    apply le_of_eq
    congr 1
    apply sum_congr rfl
    intro r hr
    by_cases hz : A (r.1+r.2) = 0
    · simp [hz]
    rw [(he r hr hz).1,mul_left_comm]
  · push_neg at H
    rw [sum_eq_zero (fun p hp => by rw [H p hp,zero_mul]),norm_zero]
    exact mul_nonneg hL hM

end QuadraticTwists.Hilbert.Hecke
