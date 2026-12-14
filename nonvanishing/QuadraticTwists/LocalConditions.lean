import QuadraticTwists.LocalDensity
import QuadraticTwists.LocalEvent
import QuadraticTwists.CubeAtom
import QuadraticTwists.VerticalLaws

/-! # Corollary 1.5 for both measures

The projections of each LocalResult give the full-family continuous
limit, the threshold-event bound and the box assertions, including
the conditional proportion when each interval has nonempty interior. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Real Finset Filter Topology TraceError Instance Transfer

attribute [local instance] satoTate_probability satoTate_openPos satoTate_noAtoms

variable (J : ℕ → Instance) {δ M ε : ℝ}

/-- Corollary 1.5, with a common event and both explicit local laws. -/
theorem local_conditions (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (T : Transfer.Inputs (fun k => (J k).F)) (D : Transfer.Ramanujan)
    (hd : 0 ≤ δ) (hd' : δ < 1/2) (hm : 0 < M) (he : 0 < ε)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) :
    let x := fun k => coords P hp D (J k).F
    let s := fun k => thresholdSet (J k) (log (K (J k)) ^ (-(1/2:ℝ)-ε))
    let ρ := (1-2*δ)/(4+δ)
    LocalResult satoTate P (fun _ => 1) x (fun k => weight (J k).F) s ρ ∧
    LocalResult satoTate P (cubeDensity P) x (fun k _ => 1 / ((J k).F.d:ℝ)) s ρ := by
  intro x s ρ
  have hr : 0 ≤ ρ := div_nonneg (by linarith) (by positivity)
  have ht := continuous_surplus J P hp E H F T D hd hd' hm he hw hs hq
  constructor
  · exact local_result satoTate P _ continuous_const (fun _ => zero_lt_one)
      x _ (fun k i => (T.pos k i).le) s hr
      (harmonic_vertical J P hp D H.hecke H.first.petersson hw T.pos satoTate satoTate_ortho)
      (fun G hg hn => (ht G hg hn).1)
  · exact local_result satoTate P _ (density_continuous P hp) (density_pos P hp)
      x _ (fun k _ => by positivity) s hr
      (ordinary_vertical J P hp D H.hecke H.first.petersson hw T satoTate satoTate_ortho)
      (fun G hg hn => (ht G hg hn).2)

/-- The relative assumptions displayed at the level of trace and
symmetric-square formulas, with no local equidistribution input. -/
theorem local_from_formulas (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (D : Transfer.Ramanujan)
    (hω : ∀ k i, 0 < weight (J k).F i)
    {L : ∀ k, Fin (J k).F.d → ℝ} {A : ℤ → ℝ}
    (heich : Transfer.EichlerSelberg (fun k => (J k).F) A)
    (hsym : Transfer.SymmetricSquare (fun k => (J k).F) L)
    (hd : 0 ≤ δ) (hd' : δ < 1/2) (hm : 0 < M) (he : 0 < ε)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) :
    let x := fun k => coords P hp D (J k).F
    let s := fun k => thresholdSet (J k) (log (K (J k)) ^ (-(1/2:ℝ)-ε))
    let ρ := (1-2*δ)/(4+δ)
    LocalResult satoTate P (fun _ => 1) x (fun k => weight (J k).F) s ρ ∧
    LocalResult satoTate P (cubeDensity P) x (fun k _ => 1 / ((J k).F.d:ℝ)) s ρ :=
  local_conditions J P hp E H F (from_formulas J H.first.petersson hw hω heich hsym)
    D hd hd' hm he hw hs hq

end QuadraticTwists.Arithmetic.Sieve
