import HilbertHarmonicHyperbolicArea
import HilbertHarmonicSquarefreeDomain
import HilbertHarmonicStripSquare

/-! §22, lines 5094–5097. Extend slash estimates to whole strips and
supply both degeneracy integrals on the same hyperbolic measure. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Set
open scoped Classical
attribute [local instance] harmonicGammaMeas harmonic_gamma_countable harmonic_gamma_singleton
  harmonic_gamma_action
local notation "Forms" => ({z : ℂ // 0 < Complex.im z} → ℂ)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℤ
local notation "extU" => harmonicUpperExtension
local notation "μ" => harmonicHyperbolicArea
set_option maxHeartbeats 3000000

theorem harmonic_high_to_strip (a b : ℝ) (ha : 0 < a) (L n : ℕ) (f : Forms)
    (hf : f ∈ harmonicCuspSubspace L n) (A : Mat) (det : A.det = 1)
    (high : ∃ t C Y : ℝ, 0 < t ∧ ∀ z : ℂ, Y ≤ z.im →
      ‖extU f (harmonicMobius A z) / ((A 1 0:ℂ)*z+A 1 1)^(2*(n+2))‖ ≤
        C * Real.exp (-(t*z.im))) :
    harmonicStripDecay a b n f A := by
  obtain ⟨t,C,Y,ht,hC⟩ := high
  let F := fun z : ℂ => extU f (harmonicMobius A z) / ((A 1 0:ℂ)*z+A 1 1)^(2*(n+2))
  let pair := fun p : ℝ × ℝ => (p.1:ℂ) + (p.2:ℂ)*Complex.I
  let R := pair '' (Icc (-b) b ×ˢ Icc a Y)
  have comp : IsCompact R :=
    (isCompact_Icc.prod isCompact_Icc).image (show Continuous pair by unfold pair; fun_prop)
  have pos (z : ℂ) (hz : z ∈ R) : 0 < z.im := by
    obtain ⟨p,hp,rfl⟩ := hz
    simpa [pair] using ha.trans_le (show a ≤ p.2 from hp.2.1)
  have mob : ContinuousOn (harmonicMobius A) R := fun z hz =>
    (harmonic_mobius_derivative A (by rw [det]; exact one_pos) z
      (pos z hz)).continuousAt.continuousWithinAt
  have hol : DifferentiableOn ℂ (extU f) {z : ℂ | 0 < z.im} := hf.1
  have cont : ContinuousOn F R := by
    refine (hol.continuousOn.comp mob (fun z hz => (harmonic_gamma_upper A det z (pos z hz)).2)).div
      (by fun_prop) ?_
    intro z hz
    exact pow_ne_zero _ (harmonic_gamma_upper A det z (pos z hz)).1
  have weighted : ContinuousOn (fun z : ℂ => ‖F z‖ * Real.exp (t*z.im)) R :=
    cont.norm.mul (by fun_prop)
  obtain ⟨B,hB⟩ := comp.exists_bound_of_continuousOn weighted
  refine ⟨t,max B C,ht,?_⟩
  intro z hz
  by_cases hy : Y ≤ z.im
  · exact (hC z hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  have inside : z ∈ R := by
    change z.re ∈ Icc (-b) b ∧ a < z.im at hz
    exact ⟨(z.re,z.im),⟨hz.1,hz.2.le,le_of_not_ge hy⟩,Complex.re_add_im z⟩
  change ‖F z‖ ≤ _
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  exact (le_abs_self _).trans ((hB z inside).trans (le_max_left _ _))

theorem harmonic_area_tests (N : ℕ) (hN : Squarefree N)
    (a b : ℝ) (ha : 0 < a) (S : Set ℂ) (hs : IsFundamentalDomain (harmonicGamma 1) S μ)
    (strip : S ⊆ harmonicHeightStrip a b)
    (decay : ∀ L n : ℕ, 0 < L → ∀ f : Forms, f ∈ harmonicCuspSubspace L n →
      ∀ A : Mat, A.det = 1 → ∃ t C Y : ℝ, 0 < t ∧ ∀ z : ℂ, Y ≤ z.im →
        ‖extU f (harmonicMobius A z) / ((A 1 0:ℂ)*z+A 1 1)^(2*(n+2))‖ ≤
          C * Real.exp (-(t*z.im))) :
    harmonicEffectiveLevel (harmonicGamma N) N ∧
    (∃ T, IsFundamentalDomain (harmonicGamma N) T μ) ∧
    (∀ p : ℕ, p.Prime → p ∣ N → harmonicPrimeTiling (harmonicGamma N) μ p (N/p)) ∧
    (∀ L : ℕ, L ∣ N → ∀ n f, f ∈ harmonicCuspSubspace L n → harmonicOwnSquare μ L n f) ∧
    ∀ T, IsFundamentalDomain (harmonicGamma N) T μ →
      ∀ n f a, harmonicNormalizedCusp N (2*(n+2)) f a →
      ∀ p : ℕ, p.Prime → p ∣ N → ∀ g : harmonicCuspSubspace (N/p) n,
        IntegrableOn (harmonicPetersson (n+1) (extU f) (extU g.val)) T μ ∧
        IntegrableOn (harmonicPetersson (n+1) (extU f) (fun z => extU g.val (p*z))) T μ := by
  letI inv : ∀ L, SMulInvariantMeasure (harmonicGamma L) ℂ μ := harmonic_area_invariant
  obtain ⟨domains,tiles⟩ := harmonic_squarefree_domains_tiles μ harmonic_area_positive
    harmonic_area_preserving S hs N hN
  have covers (L : ℕ) (hd : L ∣ N) (n) (f) (hf : f ∈ harmonicCuspSubspace L n) :
      harmonicStripCover μ L n f := by
    obtain ⟨T,ht,R,det,eq⟩ := domains L hd
    refine ⟨a,b,T,R,ha,ht,?_,?_⟩
    · rw [eq]
      exact iUnion_mono fun A => iUnion_mono fun _ => image_mono strip
    intro A hA
    have hL := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hN.ne_zero)
    exact ⟨det A hA,harmonic_high_to_strip a b ha L n f hf A (det A hA)
      (decay L n hL f hf A (det A hA))⟩
  obtain ⟨T,ht,_⟩ := domains N (dvd_refl _)
  refine ⟨harmonic_effective_gamma N,⟨T,ht⟩,tiles,?_,?_⟩
  · exact fun L hd n f hf => harmonic_strip_own_square μ rfl L n f hf (covers L hd n f hf)
  exact fun T ht => harmonic_strip_mixed N μ (fun _ _ _ => inv _) rfl tiles T ht covers

end QuadraticTwists.Hilbert.Hecke
