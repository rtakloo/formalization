import HilbertTTSharpRow
import HilbertTTPairedTruncation

/-!
# §26, TeX 5910–5951 and 5970–5988. Radial limits of the actual products

The regularized zeta factor Z already includes s. The indices of the
radial profiles and bad local quotients are (Weyl, lower). Pairing takes
place separately in each cell, with the same spectral division. No
hypothesis concerns the value of a paired limit or of either residue.
-/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter Topology
open scoped Classical
set_option maxHeartbeats 650000
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "I" => Ideal (𝓞 F)
local notation "𝔇" => differentIdeal ℤ (𝓞 F)

variable (E : Finset (FinitePlace F)) (U : Bool → Bool → E → ℂ → ℂ)
    (Z : ℂ → ℂ) (n l : InfinitePlace F → ℕ) (X : ℝ) (m : Ideal (𝓞 F))

def ttCellNumerator (i : Bool) (s : ℂ) : ℂ :=
  Z s * ttGammaMellin n l (if i then archPhase n else 1) s *
    ttDivisorMellin (mixedPrimeSet E) X m s *
    (ttBadMellin E U i false s + ttBadMellin E U i true s)

/-- Only the individual products are needed on the positive real axis. -/
def ttRadialFactorization (J : Bool → Bool → ℝ → ℂ) : Prop :=
  ∀ i j : Bool, ∀ᶠ x : ℝ in 𝓝[>] 0,
    mellin (J i j) x = Z x / x * ttGammaMellin n l (if i then archPhase n else 1) x *
      ttDivisorMellin (mixedPrimeSet E) X m x * ttBadMellin E U i j x

theorem tt_cell_numerator_diff (hd : ∀ i j w, DifferentiableAt ℂ (U i j w) 0)
    (hZ : DifferentiableAt ℂ Z 0) (hl : ∀ v, 0 < l v)
    (hm : m ∈ awayIdeals (mixedPrimeSet E) X) (i : Bool) :
    DifferentiableAt ℂ (ttCellNumerator E U Z n l X m i) 0 := by
  have hu (j) : DifferentiableAt ℂ (ttBadMellin E U i j) 0 :=
    DifferentiableAt.finset_prod (u := univ) (f := U i j) fun w _ => hd i j w
  exact ((hZ.mul (tt_gamma_mellin_deriv n l hl
    (if i then archPhase n else 1)).differentiableAt).mul
      (tt_divisor_mellin_deriv hm).differentiableAt).mul ((hu false).add (hu true))

theorem tt_cell_numerator_ray (J : Bool → Bool → ℝ → ℂ)
    (hJ : ttRadialFactorization E U Z n l X m J) (i : Bool) :
    ∀ᶠ x : ℝ in 𝓝[>] 0,
      ttCellNumerator E U Z n l X m i x / x = mellin (J i false) x + mellin (J i true) x := by
  filter_upwards [hJ i false, hJ i true] with x hf ht
  rw [hf, ht, ttCellNumerator]
  ring

def ttRadialBoth (J : Bool → Bool → ℝ → ℂ) (c : Bool → ℂ) (T : ℝ) : ℂ :=
  let A := ((spectralDen E n * spectralGamma l ^ 2 : ℝ) : ℂ)
  (ttRadialCut (J false false) T + ttRadialCut (J false true) T -
    2 * c false * Real.log T) / A +
  (ttRadialCut (J true false) T + ttRadialCut (J true true) T -
    2 * c true * Real.log T) / A

/-- The two forms of the limit agree, and the two residue identities
hold individually. The constants for the two cells may be different. -/
theorem tt_actual_cell_limits (hd : ∀ i j w, DifferentiableAt ℂ (U i j w) 0)
    (hZ : DifferentiableAt ℂ Z 0) (hn : ∀ v, 3 ≤ n v) (hl : ∀ v, 0 < l v)
    (hm : m ∈ awayIdeals (mixedPrimeSet E) X)
    (J : Bool → Bool → ℝ → ℂ) (c : Bool → ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : ∀ i j, ttRadialTails (J i j) (c i) a b)
    (hJ : ttRadialFactorization E U Z n l X m J) :
    (∀ i, ttCellNumerator E U Z n l X m i 0 = 2 * c i) ∧
    ∃ D : ℂ, Tendsto (ttPairedCells E U Z n l X m) (𝓝[≠] 0) (𝓝 D) ∧
      Tendsto (ttRadialBoth E n l J c) atTop (𝓝 D) := by
  have hA := Complex.ofReal_ne_zero.mpr (mul_pos (spectralDen_pos E n hn)
    (pow_pos (spectralGamma_pos l hl) 2)).ne'
  have hdif := tt_cell_numerator_diff E U Z n l X m hd hZ hl hm
  have hr (i : Bool) := tt_paired_numerator ha hb (ht i false) (ht i true)
    hA (hdif i) (tt_cell_numerator_ray E U Z n l X m J hJ i)
  refine ⟨fun i => (hr i).1, _, ?_, (hr false).2.add (hr true).2⟩
  have hs (i : Bool) := (hasDerivAt_iff_tendsto_slope.mp (hdif i).hasDerivAt).div_const
    ((spectralDen E n * spectralGamma l ^ 2 : ℝ) : ℂ)
  refine ((hs false).add (hs true)).congr' (Eventually.of_forall fun s => ?_)
  simp only [slope_def_field, sub_zero, sub_div, ttPairedCells, ttLaurentPair,
    ttCellNumerator, Bool.false_eq_true, if_false, if_true]

/-- Supply the paired-limit input of the sharp row from a decomposition
at finite truncation and separate convergence of the regular contribution.
Neither a Laurent expansion nor a bound on an orbit sum is assumed here. -/
theorem tt_radial_sharp_transfer (hd : ∀ i j w, DifferentiableAt ℂ (U i j w) 0)
    (hZ : DifferentiableAt ℂ Z 0) (hn : ∀ v, 3 ≤ n v) (hl : ∀ v, 0 < l v)
    (hm : m ∈ awayIdeals (mixedPrimeSet E) X)
    (J : Bool → Bool → ℝ → ℂ) (c : Bool → ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : ∀ i j, ttRadialTails (J i j) (c i) a b)
    (hJ : ttRadialFactorization E U Z n l X m J)
    (Y R : ℝ → ℂ) {y r : ℂ} (hY : Tendsto Y atTop (𝓝 y)) (hR : Tendsto R atTop (𝓝 r))
    (he : ∀ᶠ T in atTop, Y T = ttRadialBoth E n l J c T + R T) :
    Tendsto (fun s => ttPairedCells E U Z n l X m s + r) (𝓝[≠] 0) (𝓝 y) := by
  obtain ⟨_, D, hp, hq⟩ := tt_actual_cell_limits E U Z n l X m hd hZ hn hl hm J c ha hb ht hJ
  have hy : y = D + r := tendsto_nhds_unique (hY.congr' he) (hq.add hR)
  rw [hy]
  exact hp.add_const r

/-- Uniform bound before the weights, and a single coefficient before
the choice of cutoff, ideal, radial models, or decay exponents.
Convergence in T is asserted for each fixed model. -/
theorem tt_radial_uniform (ψ : ∀ w : P, fieldAt w → ℂ)
    (L : ∀ w ∈ E, TracePlace w (ψ w) (localExponent 𝔇 w))
    (h : ∀ w ∉ E, localExponent 𝔇 w = 0)
    (hd : ∀ i j w, DifferentiableAt ℂ (U i j w) 0)
    (hu : ∀ i j w, U i j w 0 = ttBadAtZero E ψ L i w)
    (κ : ℝ) (hk : 0 < κ) (hz : Z 0 = κ) (hZ : DifferentiableAt ℂ Z 0) :
    ∃ M : ℝ, ∀ n l : V → ℕ, (∀ v, 3 ≤ n v) → (∀ v, n v + 1 = l v + l v) →
      ∃ C : ℂ, ‖C‖ ≤ M ∧ ∀ X : ℝ, ∀ m ∈ awayIdeals (mixedPrimeSet E) X,
        ∀ (J : Bool → Bool → ℝ → ℂ) (c : Bool → ℂ) (a b : ℝ), 0 < a → 0 < b →
        (∀ i j, ttRadialTails (J i j) (c i) a b) →
        ttRadialFactorization E U Z n l X m J →
        let t := (tau (heckeExponents (S := mixedPrimeSet E) (K := X) m) : ℂ)
        let K := ∏ v, 2 * (l v : ℝ)
        let B := mixedBProduct E ψ L false + archPhase n * mixedBProduct E ψ L true
        (∀ i, ttCellNumerator E U Z n l X m i 0 = 2 * c i) ∧
        Tendsto (ttRadialBoth E n l J c) atTop
          (𝓝 (2 * (excludedResidue (removedPrimeIdeals E) κ : ℂ) *
            (t / Real.sqrt (Ideal.absNorm m)) *
            (B * ((Real.log K : ℂ) - (Real.log (Ideal.absNorm m) : ℂ) / 2) + C))) := by
  obtain ⟨M, bound⟩ := tt_uniform_laurent E ψ L h U hd hu Z κ hk hz hZ
  refine ⟨M, ?_⟩
  intro n l hn he
  obtain ⟨C, hC, lim⟩ := bound n l hn he
  refine ⟨C, hC, ?_⟩
  intro X m hm J c a b ha hb ht hJ
  have hl : ∀ v, 0 < l v := fun v => by have := he v; omega
  obtain ⟨hres, D, hp, hq⟩ := tt_actual_cell_limits E U Z n l X m hd hZ hn hl hm J c ha hb ht hJ
  rw [tendsto_nhds_unique hp (lim X m hm)] at hq
  exact ⟨hres, hq⟩

end QuadraticTwists.Hilbert.Hecke
