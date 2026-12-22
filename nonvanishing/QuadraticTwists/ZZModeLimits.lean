import QuadraticTwists.ZPolynomialMoments

/-! # Finite residue pairings and continuous profiles

The mode limits require only continuity on the closed interval. Keep
their values as finite linear combinations of the test coefficients so
that coefficientwise approximation suffices to identify the limits. -/

noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve TraceError Filter Topology Finset Real Typical HarmonicBox DiffTrace
open scoped ContDiff

def firstValue (a : ℝ) (g : ℝ → ℝ) (j : ℕ) :=
  DiffTrace.single j (ec 1) (sourceTest a g)

def mixedValue (a : ℝ) (g f : ℝ → ℝ) (j i : ℕ) :=
  pairing j i (limitCoeff j i) (coeffTest a g f)

theorem firstValue_limit {a : ℝ} {g : ℝ → ℝ} {G : ℕ → ℝ → ℝ}
    (h : ∀ m, Tendsto (fun l => sourceTest a (G l) m) atTop (𝓝 (sourceTest a g m)))
    (j : ℕ) :
    Tendsto (fun l => firstValue a (G l) j) atTop (𝓝 (firstValue a g j)) := by
  exact tendsto_finset_sum (range (j+1)) fun m _ =>
    (h m).const_mul ((j.factorial : ℝ) * ec 1 (j-m) * ec (-1) m)

theorem mixedValue_limit {a : ℝ} {g f : ℝ → ℝ} {G F : ℕ → ℝ → ℝ}
    (h : ∀ m n, Tendsto (fun l => coeffTest a (G l) (F l) m n) atTop (𝓝 (coeffTest a g f m n)))
    (j i : ℕ) :
    Tendsto (fun l => mixedValue a (G l) (F l) j i) atTop (𝓝 (mixedValue a g f j i)) := by
  exact tendsto_finset_sum (range (i+1)) fun b _ =>
    tendsto_finset_sum (range (j+b+2)) fun m _ =>
      tendsto_finset_sum (range (i-b+1)) fun n _ => (h m n).const_mul (limitCoeff j i b m n)

theorem firstValue_eq {a : ℝ} {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (j : ℕ) :
    firstValue a g j = ∫ x in (0:ℝ)..a, g x + j * Rank.J a g x :=
  single_limit_eq j a hg

theorem mixedValue_eq {a : ℝ} {g f : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hf : ContDiff ℝ ∞ f) (j i : ℕ) :
    mixedValue a g f j i = Residue.action a j i g f := by
  rw [mixedValue, show coeffTest a g f = fun m n =>
    ∫ x in (0:ℝ)..a, (rankB a g f x).pair (power m n) from rfl,
    interchange j i _ a _ (test_cont a hg hf)]
  simp_rw [limit_action]
  rfl

/-- The rescaled test on [0,1] samples only the given interval [0,a]. -/
theorem extension_continuousOn {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 a)) :
    ContinuousOn (extension a g) (Set.Icc 0 1) := by
  have hmap : Set.MapsTo (fun t => a*t) (Set.Icc 0 1) (Set.Icc 0 a) :=
    fun t ht => ⟨mul_nonneg ha.le ht.1, mul_le_of_le_one_right ha.le ht.2⟩
  exact (hg.comp (continuous_const.mul continuous_id).continuousOn hmap).congr
    (fun x hx => extension_eq a g hx.1)

theorem first_mode_continuous (J : ℕ → Instance) (P : Finset ℕ)
    (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    {δ m a : ℝ} (hd : 0 ≤ δ) (hm : 0 < m)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ m*K (J k)^δ)
    (ha : 0 < a) (ha' : a < Residue.length δ)
    (H : SecondStart.Hecke) (st : StirlingRatio)
    (j : ℕ) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 a))
    (hE : FirstBound J (fun k r => traceSingle (J k) (derivativeStat J j k) r -
      firstDiagonal (J k) j r))
    (hW : converges (fun k => singleMoment (boxAt (J k) P a) (extension a g)) (sourceTest a g)) :
    Modes J P (Y J P a j g) (firstValue a g j) := by
  let c := firstValue a g j
  apply first_modes J P E hp hd hm hw hq ha ha' H (derivativeStat J j) (extension a g)
    (extension_continuousOn ha hg) (fun k => firstDiagonal (J k) j)
    hE (tendsto_const_nhds (x := c))
  intro s hs
  obtain ⟨_,hF,_⟩ := factors_limit (T := fun k => T (J k)) (q := fun k => (J k).D.q) st hw
    (Eventually.of_forall fun k => ⟨(J k).D.positive,rfl⟩)
  have htr := trans_limit (coordLog_limit J hw s) hW
  have hlim : Tendsto (fun k => DiffTrace.single j
      (jet (arch (K (J k)) (J k).D.q (T (J k))))
      (transMoment (coordLog (J k) s) (singleMoment (boxAt (J k) P a) (extension a g))))
      atTop (𝓝 c) :=
    tendsto_finset_sum _ fun r _ => (((hF _).const_mul _).mul_const _).mul (htr r)
  have hx := hlim.sub_const c
  change Tendsto _ _ (𝓝 (c-c)) at hx
  rw [sub_self] at hx
  apply (bounded_mul_zero (Eventually.of_forall fun k => FirstMoment.character (J k).D s) hx).congr
  intro k
  rw [diagonal_first _ _ _ _ hs.1,mul_sub]

variable (J : ℕ → Instance) (P : Finset ℕ) {a : ℝ} (hw : Tendsto (fun k => K (J k)) atTop atTop)
variable (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    {δ m : ℝ} (hd : 0 ≤ δ) (hm : 0 < m)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ m*K (J k)^δ)
    (ha : 0 < a) (ha' : a < Residue.length δ)
    (H : SecondStart.Hecke) (st : StirlingRatio)

include hw E hp hd hm hq ha ha' H st

theorem mixed_mode_continuous (j i : ℕ) {g f : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 a)) (hf : ContinuousOn f (Set.Icc 0 a))
    (hE : TraceBound J (fun k r => tracePair (J k) (derivativeStat J j k) (derivativeStat J i k) r -
      mixedDiagonal (J k) j i r))
    (hW : ∀ m n, Tendsto (fun k =>
      pairFunctional (boxAt (J k) P a) (extension a g) (extension a f) (power m n))
        atTop (𝓝 (coeffTest a g f m n))) :
    Modes J P (fun k l => Y J P a j g k l * Y J P a i f k l) (mixedValue a g f j i) := by
  let c := mixedValue a g f j i
  let L := fun k => pairFunctional (boxAt (J k) P a) (extension a g) (extension a f)
  let D := fun k => DiffTrace.eval j i (actual (K (J k)) (T (J k)) (J k).D.q j i) power
  apply mixed_modes J P E hp hd hm hw hq H ha ha' (derivativeStat J j) (derivativeStat J i)
    (extension a g) (extension a f) (extension_continuousOn ha hg)
    (extension_continuousOn ha hf) (fun k => mixedDiagonal (J k) j i)
    hE (tendsto_const_nhds (x := c))
  intro s hs
  have ht (u : ℕ × ℕ) :
      Tendsto (fun k => L k (translate (J k) u (D k))) atTop (𝓝 c) := by
    obtain ⟨ht,hF,hG⟩ := factors_limit (T := fun k => T (J k)) (q := fun k => (J k).D.q) st hw
      (Eventually.of_forall fun k => ⟨(J k).D.positive,rfl⟩)
    have h := pairing_limit ht hF hG j i
      (W := fun k m n => L k (translate (J k) u (power m n))) (translate_limit J hw u L hW)
    exact h.congr fun k => (translate_eval (J k) u (L k) j i _).symm
  have hl := tendsto_finset_sum s.divisorsAntidiagonal fun u _ => ht u
  simp only [sum_const,nsmul_eq_mul] at hl
  have hu := hl.sub_const (tau s * c)
  change Tendsto _ _ (𝓝 (tau s * c - tau s * c)) at hu
  rw [sub_self] at hu
  have hb : ∀ᶠ k in atTop, |cq (J k).D * alpha (J k).D s / factor (J k) P| ≤ 2^P.card := by
    filter_upwards [denominator J P E hp hd hm hw hq] with k hk
    have hc : 0 ≤ cq (J k).D := by unfold cq; positivity
    rw [abs_div,abs_mul,abs_of_nonneg hc,abs_of_pos hk.1,div_le_iff₀ hk.1]
    exact (mul_le_of_le_one_right hc (FirstMoment.character _ _)).trans (factor_ratio _ P hp)
  apply (bounded_mul_zero hb hu).congr
  intro k
  rw [diagonal_pair _ _ _ _ _ hs]
  unfold L D
  ring

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
