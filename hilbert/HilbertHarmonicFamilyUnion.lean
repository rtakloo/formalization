import HilbertHarmonicOrdinaryQuarter

/-! §22, lines 5072–5088, after the main theorem.
A finite union of disjoint compatible families. At each weight only
the parts of positive global sign are present. The main theorem is
applied to each part along the weights where that part is present.
The bounds are summed over the finitely many parts, with the same full
central values and the same threshold. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter Topology QuadraticTwists.Moments
open scoped Classical
set_option maxHeartbeats 700000

theorem eventually_imp_of_subsequences {A P : ℕ → Prop}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → (∀ m, A (φ m)) → ∀ᶠ m in atTop, P (φ m)) :
    ∀ᶠ n in atTop, A n → P n := by
  by_contra hn
  rw [not_eventually] at hn
  have hf : ∃ᶠ n in atTop, A n ∧ ¬ P n := hn.mono fun n hx => by
    push_neg at hx
    exact hx
  obtain ⟨φ,hφ,hp⟩ := extraction_of_frequently_atTop hf
  obtain ⟨m,hm⟩ := (h φ hφ fun m => (hp m).1).exists
  exact (hp m).2 hm

theorem quarter_part_eventually {ι : Type} (ρ U : ℕ → Finset ι) (sub : ∀ n, U n ⊆ ρ n)
    {q : ℝ} (h : q ≤ liminf (fun n => ((U n).card : ℝ) / (ρ n).card) atTop)
    (p : ℝ) (hp : p < q) :
    ∀ᶠ n in atTop, p * (ρ n).card ≤ (U n).card := by
  have hb : IsBoundedUnder (· ≥ ·) atTop (fun n => ((U n).card : ℝ) / (ρ n).card) :=
    isBoundedUnder_of ⟨0,fun n => by positivity⟩
  filter_upwards [eventually_lt_of_lt_liminf (hp.trans_le h) hb] with n hn
  rcases Nat.eq_zero_or_pos (ρ n).card with h0 | h0
  · have hu : (U n).card = 0 := Nat.le_zero.mp (h0 ▸ card_le_card (sub n))
    simp [h0,hu]
  · have h0' : (0:ℝ) < (ρ n).card := by exact_mod_cast h0
    exact ((lt_div_iff₀ h0').mp hn).le

theorem harmonic_union_quarter {ι J : Type} [Finite J] (K h : ℕ → ℝ) (W : ℕ → ι → ℂ)
    (a : ℕ → Finset J) (ρ : J → ℕ → Finset ι)
    (disj : ∀ n, ∀ i ∈ a n, ∀ j ∈ a n, i ≠ j → Disjoint (ρ i n) (ρ j n))
    {q : ℝ}
    (part : ∀ j, ∀ φ : ℕ → ℕ, StrictMono φ → (∀ m, j ∈ a (φ m)) →
      q ≤ liminf (fun m => ((harmonicFullEvent K h (ρ j) W (φ m)).card : ℝ) /
        (ρ j (φ m)).card) atTop) :
    let Φ := fun n => (a n).biUnion (fun j => ρ j n)
    (∀ p < q, ∀ᶠ n in atTop, p * (Φ n).card ≤ (harmonicFullEvent K h Φ W n).card) ∧
    ((∀ᶠ n in atTop, (Φ n).Nonempty) →
      q ≤ liminf (fun n => ((harmonicFullEvent K h Φ W n).card : ℝ) / (Φ n).card) atTop) := by
  intro Φ
  have ev : ∀ p < q, ∀ᶠ n in atTop,
      p * (Φ n).card ≤ (harmonicFullEvent K h Φ W n).card := by
    intro p hp
    have each : ∀ j, ∀ᶠ n in atTop, j ∈ a n →
        p * (ρ j n).card ≤ (harmonicFullEvent K h (ρ j) W n).card := by
      intro j
      apply eventually_imp_of_subsequences
      intro φ hφ hA
      exact quarter_part_eventually (fun m => ρ j (φ m))
        (fun m => harmonicFullEvent K h (ρ j) W (φ m)) (fun m => filter_subset _ _)
        (part j φ hφ hA) p hp
    filter_upwards [eventually_all.mpr each] with n hn
    have e1 : harmonicFullEvent K h Φ W n =
        (a n).biUnion (fun j => harmonicFullEvent K h (ρ j) W n) := by
      simp only [harmonicFullEvent,Φ]
      exact filter_biUnion _ _ _
    have c1 : ((a n).biUnion (fun j => harmonicFullEvent K h (ρ j) W n)).card =
        ∑ j ∈ a n, (harmonicFullEvent K h (ρ j) W n).card :=
      card_biUnion (fun i hi j hj hij => Disjoint.mono (filter_subset _ _) (filter_subset _ _)
        (disj n i (mem_coe.mp hi) j (mem_coe.mp hj) hij))
    have c2 : (Φ n).card = ∑ j ∈ a n, (ρ j n).card :=
      card_biUnion (fun i hi j hj hij => disj n i (mem_coe.mp hi) j (mem_coe.mp hj) hij)
    rw [e1,c1,c2,Nat.cast_sum,Nat.cast_sum,mul_sum]
    exact sum_le_sum fun j hj => hn j hj
  refine ⟨ev,fun hne => ?_⟩
  refine le_of_not_lt fun hlt => ?_
  obtain ⟨p,hp1,hp2⟩ := exists_between hlt
  have hc : IsCoboundedUnder (· ≥ ·) atTop
      (fun n => ((harmonicFullEvent K h Φ W n).card : ℝ) / (Φ n).card) :=
    (isBoundedUnder_of ⟨1,fun n => div_le_one_of_le₀
      (by exact_mod_cast card_le_card (filter_subset _ _)) (Nat.cast_nonneg _)⟩ :
      IsBoundedUnder (· ≤ ·) atTop
        fun n => ((harmonicFullEvent K h Φ W n).card : ℝ) / (Φ n).card).isCoboundedUnder_ge
  have hle := le_liminf_of_le hc (by
    filter_upwards [ev p hp2,hne] with n hn hn'
    have h0 : (0:ℝ) < (Φ n).card := by exact_mod_cast card_pos.mpr hn'
    exact (le_div_iff₀ h0).mpr hn)
  linarith

end QuadraticTwists.Hilbert.Hecke
