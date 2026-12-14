import QuadraticTwists.ProjectedPair
import QuadraticTwists.DetectorMean
import QuadraticTwists.DetectorHigh
import QuadraticTwists.DetectorBound
import QuadraticTwists.DetectorTransfer

/-! # From harmonic Hecke tests to the projection hypotheses -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint
open Sieve Transfer TraceError Real Filter Topology Projection

def Tested (R : ℕ → Pair) (P : Finset ℕ) (Y Z : Pair.Stat R) (t : ℝ) : Prop :=
  ∀ s : ℕ, LocalIndex P s → Tendsto (fun k => mean (R k).F
    (fun i => eigen (R k).F i s * (Y k i * Z k i))) atTop (𝓝 (if s=1 then t else 0))

variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

structure DetectorProducts (R : ℕ → Pair) (P : Finset ℕ) : Prop where
  uu : Tested R P (LeftU R) (LeftU R) c
  vv : Tested R P (RightU R) (RightU R) c
  uv : Tested R P (LeftU R) (RightU R) 0

structure DetectorCorrelations (R : ℕ → Pair) (P : Finset ℕ) : Prop where
  xu : Tested R P (LeftV R P) (LeftU R) c
  xv : Tested R P (LeftV R P) (RightU R) 0
  yu : Tested R P (RightV R P) (LeftU R) 0
  yv : Tested R P (RightV R P) (RightU R) c

structure DetectorPowers (J : ℕ → Instance) (P : Finset ℕ) : Prop where
  fourth : ∃ A : ℝ, 0 ≤ A ∧ A < 1.26^4 ∧
    HighOn J P (fun k i => |primesPart (J k) i| ^ 4) A
  third : ∃ B : ℝ, 0 ≤ B ∧ B < 2.29^3 ∧
    HighOn J P (fun k i => |semi (J k) i| ^ 3) B

omit dl in
theorem detected_square (R : ℕ → Pair) (P : Finset ℕ) (Y : Pair.Stat R)
    (h : Tested R P Y Y c) :
    BoundedRow (left R) (fun k i => Y k i ^ 2) := by
  apply square_bounded (left R) Y (c := c)
  have hi : LocalIndex P 1 := ⟨one_pos,fun p hp h => (hp.not_dvd_one h).elim⟩
  simpa only [eigen_one,one_mul,if_pos rfl,pow_two] using h 1 hi

theorem detected_powers (J : ℕ → Instance)
    (T : Inputs (fun k => (J k).F)) (H : SecondStart.Hecke) (D : Ramanujan)
    {j : ℕ} (hj : 0 < j) (P : Finset ℕ) (hs : places j ⊆ P)
    (h : DetectorPowers J P) :
    ∀ᶠ k in atTop,
      (tilted (J k).F j (T.pos k)).moment 4 (primesPart (J k)) ≤ 1.26^4 ∧
      (tilted (J k).F j (T.pos k)).moment 3 (semi (J k)) ≤ 2.29^3 := by
  obtain ⟨_,hu,hv,hw⟩ := h.fourth
  obtain ⟨_,ha,hb,hc⟩ := h.third
  exact (high_transfer J hj P hs T H D _ (fun k i => by positivity) hu hv hw).and
    (high_transfer J hj P hs T H D _ (fun k i => by positivity) ha hb hc)

/-- For each fixed clipping parameter, it suffices to establish the
remaining projection estimates against harmonic Hecke tests. -/
theorem project_harmonic (R : ℕ → Pair) (E : PrimeEstimates)
    (H : SquareTrace.External) (F : Active.Fourier)
    (T : Inputs (fun k => (R k).F)) (D : Ramanujan)
    (hw : Tendsto (fun k => K (left R k)) atTop atTop)
    (h₁ : ∀ k, (R k).D₁ = (R 0).D₁) (h₂ : ∀ k, (R k).D₂ = (R 0).D₂)
    {j : ℕ} (hj : 0 < j) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hs : places j ⊆ P)
    (ha : DetectorProducts R P) (hb : DetectorCorrelations R P)
    (hl : DetectorPowers (left R) P) (hr : DetectorPowers (right R) P) :
    ProjectedEstimates R (fun k => tilted (R k).F j (T.pos k)) P := by
  have ht := test_limit (left R) H.first.petersson hw T H.hecke D hj P hp hs
  have hu := detected_square R P (LeftU R) ha.uu
  have hv := detected_square R P (RightU R) ha.vv
  have hx := v_bounded (left R) P E H F D T.pos hp hw
    (Eventually.of_forall fun k => (R k).admissible₁) (fixed_subpower _ hw h₁)
  have hy := v_bounded (right R) P E H F D T.pos hp hw
    (Eventually.of_forall fun k => (R k).admissible₂) (fixed_subpower _ hw h₂)
  have hc (Y Z : Pair.Stat R) (t : ℝ) (h : Tested R P Y Z t)
      (hY : BoundedRow (left R) (fun k i => (Y k i)^2))
      (hZ : BoundedRow (left R) (fun k i => (Z k i)^2)) :
      Cov R (fun k => tilted (R k).F j (T.pos k)) Y Z t :=
    ht _ t (product_bounded (left R) Y Z T.pos hY hZ) h
  refine ⟨?_,?_,hc _ _ _ ha.uu hu hu,hc _ _ _ ha.vv hv hv,hc _ _ _ ha.uv hu hv,
    hc _ _ _ hb.xu hx hu,hc _ _ _ hb.xv hx hv,hc _ _ _ hb.yu hy hu,hc _ _ _ hb.yv hy hv,?_⟩
  · refine ht (LeftU R) 0 (first_bounded _ _ T.pos H.first.petersson hw hu) ?_
    intro s h
    simpa only [ite_self] using detector_mean (left R) H.first.petersson hw s h.1
  · refine ht (RightU R) 0 (first_bounded _ _ T.pos H.first.petersson hw hv) ?_
    intro s h
    simpa only [ite_self] using detector_mean (right R) H.first.petersson hw s h.1
  · filter_upwards [detected_powers _ T H.hecke D hj P hs hl,
      detected_powers _ T H.hecke D hj P hs hr] with k hu hv
    exact ⟨hu.1,hv.1,hu.2,hv.2⟩

end QuadraticTwists.Arithmetic.Joint
