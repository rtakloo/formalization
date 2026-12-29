import HilbertAdjointTwistMass
import HilbertAdjointPatternUnion
import HilbertHarmonicFamilyUnion

/-! §30, lines 7022–7046, 7056–7060. Count on the original finite
family, using the pattern of the original form and the full central
value of its twist. The active sign can change at every weight. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter Topology MeasureTheory
open scoped Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

def patternPrimes (N : ℕ) (D : ℤ) : Finset ℕ :=
  N.primeFactors.filter fun p => ¬ (p : ℤ) ∣ D

theorem pattern_coordinate {N : ℕ} {D : ℤ}
    (h : 1 < ∏ p ∈ patternPrimes N D, p) :
    ∃ p : patternPrimes N D, p.val.Prime ∧ p.val ∣ N ∧ ¬ (p.val : ℤ) ∣ D := by
  have hn : (patternPrimes N D).Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,prod_empty] at h
    exact lt_irrefl _ h
  obtain ⟨p,hp⟩ := hn
  obtain ⟨hp',hd⟩ := mem_filter.mp hp
  have hm := Nat.mem_primeFactors.mp hp'
  exact ⟨⟨p,hp⟩,hm.1,hm.2.1,hd⟩

section Counts
variable {ι S : Type} [Fintype S]
    (Ω : ℕ → Finset ι) (label : ℕ → ι → S → ℤˣ)
    (K h : ℕ → ℝ) (Z : ℕ → ι → ℂ)

def patternRow (η : S → ℤˣ) (n : ℕ) := (Ω n).filter fun x => label n x = η

theorem pattern_count_sum (n : ℕ) :
    (∑ η, ((patternRow Ω label η n).card : ℝ)) = (Ω n).card := by
  rw [← Nat.cast_sum]
  exact congrArg Nat.cast (card_eq_sum_card_fiberwise
    (s := Ω n) (t := univ) (f := label n) (fun _ _ => mem_univ _)).symm

theorem pattern_event_sum (n : ℕ) :
    (∑ η, ((harmonicFullEvent K h (patternRow Ω label η) Z n).card : ℝ)) =
      (harmonicFullEvent K h Ω Z n).card := by
  rw [← pattern_count_sum (harmonicFullEvent K h Ω Z) label n]
  apply sum_congr rfl
  intro η _
  simp only [patternRow,harmonicFullEvent,filter_filter,and_comm]

variable (s : ℕ → ℤˣ) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (b : (S → ℤˣ) → ℝ) (hb : ∀ η, 0 < b η)
    (count : ∀ η, Tendsto (fun n => r n * (patternRow Ω label η n).card) atTop (𝓝 (b η)))
    (p₀ : S) (flip : ∀ η, b (Function.update η p₀ (-η p₀)) = b η)

include count hb hr flip in
theorem pattern_positive_half :
    Tendsto (fun n => (((Ω n).filter fun x => s n * ∏ p, label n x p = 1).card : ℝ) /
      (Ω n).card) atTop (𝓝 (1/2)) := by
  let A := fun (u : ℤˣ) (η : S → ℤˣ) => u * ∏ p, η p = 1
  let B := ∑ η, b η
  have hB : 0 < B := sum_pos (fun η _ => hb η) univ_nonempty
  have total : Tendsto (fun n => r n * (Ω n).card) atTop (𝓝 B) := by
    simp_rw [← pattern_count_sum Ω label, mul_sum]
    exact tendsto_finset_sum univ fun η _ => count η
  have pos (u : ℤˣ) : Tendsto
      (fun n => r n * ((Ω n).filter fun x => A u (label n x)).card) atTop (𝓝 (B/2)) := by
    have he (n) : ((Ω n).filter fun x => A u (label n x)).card =
        ∑ η ∈ univ.filter (A u), (patternRow Ω label η n).card := by
      rw [card_eq_sum_card_fiberwise (t := univ.filter (A u)) (f := label n)
        (s := (Ω n).filter fun x => A u (label n x))
        (fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩)]
      apply sum_congr rfl
      intro η hη
      congr 1
      ext x
      simp only [patternRow,mem_filter]
      constructor
      · exact fun h => ⟨h.1.1,h.2⟩
      rintro ⟨hx,eq⟩
      exact ⟨⟨hx,eq.symm ▸ (mem_filter.mp hη).2⟩,eq⟩
    have e : B/2 = ∑ η ∈ univ.filter (A u), b η := (pattern_half_mass p₀ u b flip).symm
    simp_rw [e,he,Nat.cast_sum,mul_sum]
    exact tendsto_finset_sum _ fun η _ => count η
  have varying : Tendsto
      (fun n => r n * ((Ω n).filter fun x => A (s n) (label n x)).card) atTop (𝓝 (B/2)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [eventually_all.mpr (fun u => Metric.tendsto_nhds.mp (pos u) ε hε)]
      with n hn
    exact hn (s n)
  have hdiv := varying.div total hB.ne'
  rw [show B/2/B = 1/2 by field_simp; ring] at hdiv
  refine hdiv.congr' (Eventually.of_forall fun n => ?_)
  exact mul_div_mul_left _ _ (hr n).ne'

include count hb hr flip in
theorem pattern_family_eighth
    (part : ∀ η : S → ℤˣ, ∀ φ : ℕ → ℕ, StrictMono φ →
      (∀ m, s (φ m) * ∏ p, η p = 1) →
      1/4 ≤ liminf (fun m => ((harmonicFullEvent K h (patternRow Ω label η) Z (φ m)).card : ℝ) /
        (patternRow Ω label η (φ m)).card) atTop) :
    1/8 ≤ liminf (fun n => ((harmonicFullEvent K h Ω Z n).card : ℝ) / (Ω n).card) atTop := by
  let T := fun η => harmonicFullEvent K h (patternRow Ω label η) Z
  have sub (η n) : T η n ⊆ patternRow Ω label η n := filter_subset _ _
  have qtr (η) (q : ℝ) (hq : q < b η / 4) : ∀ᶠ n in atTop,
      s n * ∏ p, η p = 1 → q < r n * (T η n).card := by
    obtain ⟨p,hp,hp'⟩ := exists_between
      (show q / b η < 1/4 by rw [div_lt_iff₀ (hb η)]; linarith)
    have hev : ∀ᶠ n in atTop, s n * ∏ j, η j = 1 →
        p * (patternRow Ω label η n).card ≤ (T η n).card := by
      apply eventually_imp_of_subsequences
      intro φ hφ ha
      exact quarter_part_eventually (fun m => patternRow Ω label η (φ m))
        (fun m => T η (φ m)) (fun m => sub η (φ m)) (part η φ hφ ha) p hp'
    filter_upwards [hev,((count η).const_mul p).eventually_const_lt
      ((div_lt_iff₀ (hb η)).mp hp)] with n hn hn' hs
    rw [mul_left_comm] at hn'
    exact hn'.trans_le (mul_le_mul_of_nonneg_left (hn hs) (hr n).le)
  have e := allpatterns_eighth p₀ s
    (fun η n => (patternRow Ω label η n).card) (fun η n => (T η n).card)
    (fun _ _ => Nat.cast_nonneg _) (fun η n => Nat.cast_le.mpr (card_le_card (sub η n)))
    r hr b hb count flip qtr
  simpa only [T,pattern_count_sum,pattern_event_sum] using e

end Counts

/-- All even weights, starting with weight two. The argument χ is
the fixed value χ_D(-N₀), a unit since N₀ is prime to D. -/
def patternWeight (n : ℕ) : ℝ := 2 * ((n : ℝ) + 1)
def patternRoot (χ : ℤˣ) (n : ℕ) := (-1 : ℤˣ)^(n+1) * χ

theorem pattern_coordinate_mass {S : Type} [Fintype S] (p₀ : S)
    (C : ℝ) (M : S → ℤˣ → ℝ)
    (w : FinitePlace ℚ) {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)
    (D : MixedFamily w L) (hc : BallConductor (F:=ℚ) w τ d)
    (unused : ∀ σ, (D.label σ).1 ≠ 0 → D.x σ = 0)
    (act : ℤˣ → L.D.Ω → L.D.Ω) (St : L.D.Ω)
    (one : ∀ σ, act 1 σ = σ)
    (mul : ∀ a b σ, act a (act b σ) = act (a*b) σ)
    (stein : ∀ η σ, twistSignLabel η (D.label σ) ↔ σ = act (-η) St)
    (a : ℤˣ)
    (U : ∀ σ, L.D.X σ ≃ₗᵢ[ℂ] L.D.X (act (-1) σ))
    (inter : ∀ σ (m : InvertibleAt w) v,
      L.D.ρ (act (-1) σ) (L.H.e (projAt w m)) (U σ v) =
        twistUnramified w m.val.det • U σ (L.D.ρ σ (L.H.e (projAt w m)) v))
    (mass : ∀ e, M p₀ e = L.pl.real (twistSignSet w L D act a e)) :
    ∀ η : S → ℤˣ, C * (∏ p, M p (Function.update η p₀ (-η p₀) p)) =
      C * ∏ p, M p (η p) := by
  have he (η : S → ℤˣ) :
      C * ∏ p, M p (η p) = twistPatternMass w L D act p₀ a C M η := by
    unfold twistPatternMass
    congr 1
    apply prod_congr rfl
    intro p _
    split
    · subst p
      exact mass _
    rfl
  intro η
  rw [he,he]
  exact twist_pattern_flip w L D hc unused act St one mul stein p₀ a C M U inter η

section Rational
variable {N : ℕ} {D : ℤ}
local notation "S" => patternPrimes N D

/-- The finite rows are the original forms. At each pattern prime
supply its local place and the model identifying its mass. The only
global asymptotic inputs are the count limit in either sign and the
quarter estimate along subsequences of positive sign. -/
theorem pattern_rational_counts {ι : Type}
    (hN : 1 < ∏ p ∈ patternPrimes N D, p)
    (Ω : ℕ → Finset ι) (label : ℕ → ι → S → ℤˣ)
    (χ : ℤˣ) (h : ℕ → ℝ) (Z : ℕ → ι → ℂ)
    (c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (w : S → FinitePlace ℚ)
    {τ : ∀ p, fieldAt (w p) → ℂ} {d : S → ℕ}
    (L : ∀ p, TracePlace (w p) (τ p) (d p))
    (F : ∀ p, MixedFamily (w p) (L p)) (hn : ∀ p, BallConductor (F:=ℚ) (w p) (τ p) (d p))
    (unused : ∀ p σ, ((F p).label σ).1 ≠ 0 → (F p).x σ = 0)
    (act : ∀ p, ℤˣ → (L p).D.Ω → (L p).D.Ω) (St : ∀ p, (L p).D.Ω)
    (one : ∀ p σ, act p 1 σ = σ)
    (mul : ∀ p a b σ, act p a (act p b σ) = act p (a*b) σ)
    (stein : ∀ p η σ, twistSignLabel η ((F p).label σ) ↔ σ = act p (-η) (St p))
    (a : S → ℤˣ)
    (U : ∀ p σ, (L p).D.X σ ≃ₗᵢ[ℂ] (L p).D.X (act p (-1) σ))
    (inter : ∀ p σ (m : InvertibleAt (w p)) v,
      (L p).D.ρ (act p (-1) σ) ((L p).H.e (projAt (w p) m)) (U p σ v) =
        twistUnramified (w p) m.val.det • U p σ ((L p).D.ρ σ ((L p).H.e (projAt (w p) m)) v))
    (pos : ∀ p e, 0 < (L p).pl.real (twistSignSet (w p) (L p) (F p) (act p) (a p) e))
    (count : ∀ η : S → ℤˣ, Tendsto (fun n =>
      c / (patternWeight n - 1) * (patternRow Ω label η n).card) atTop
      (𝓝 (C * ∏ p, (L p).pl.real (twistSignSet (w p) (L p) (F p) (act p) (a p) (η p)))))
    (part : ∀ η : S → ℤˣ, ∀ φ : ℕ → ℕ, StrictMono φ →
      (∀ m, patternRoot χ (φ m) * ∏ p, η p = 1) →
      1/4 ≤ liminf (fun m =>
        ((harmonicFullEvent patternWeight h (patternRow Ω label η) Z (φ m)).card : ℝ) /
        (patternRow Ω label η (φ m)).card) atTop) :
    Tendsto (fun n =>
      (((Ω n).filter fun x => patternRoot χ n * ∏ p, label n x p = 1).card : ℝ) /
      (Ω n).card) atTop (𝓝 (1/2)) ∧
    1/8 ≤ liminf (fun n => ((harmonicFullEvent patternWeight h Ω Z n).card : ℝ) /
      (Ω n).card) atTop := by
  obtain ⟨p,_,_,_⟩ := pattern_coordinate hN
  let M := fun p e => (L p).pl.real (twistSignSet (w p) (L p) (F p) (act p) (a p) e)
  let b := fun η : S → ℤˣ => C * ∏ p, M p (η p)
  have hb (η) : 0 < b η := mul_pos hC (prod_pos fun p _ => pos p (η p))
  let r := fun n => c / (patternWeight n - 1)
  have hr (n) : 0 < r n := div_pos hc (by unfold patternWeight; linarith [Nat.cast_nonneg (α:=ℝ) n])
  have flip := pattern_coordinate_mass p C M (w p) (L p) (F p) (hn p) (unused p)
    (act p) (St p) (one p) (mul p) (stein p) (a p) (U p) (inter p) (fun _ => rfl)
  exact ⟨pattern_positive_half Ω label (patternRoot χ) r hr b hb count p flip,
    pattern_family_eighth Ω label patternWeight h Z (patternRoot χ) r hr b hb count p flip part⟩

end Rational
end QuadraticTwists.Hilbert.Hecke
