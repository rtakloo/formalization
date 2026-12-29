import HilbertHarmonicModularDomain
import HilbertHarmonicDomainBoundary
import HilbertHarmonicSlashDecay
import HilbertHarmonicAreaTests

/-! §22, lines 5090–5091. Petersson newness for squarefree trace eigenforms. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Set
open scoped Classical
attribute [local instance] harmonicGammaMeas harmonic_gamma_countable harmonic_gamma_singleton
  harmonic_gamma_action harmonic_area_invariant
local notation "Forms" => ({z : ℂ // 0 < Complex.im z} → ℂ)
local notation "extU" => harmonicUpperExtension
local notation "μ" => harmonicHyperbolicArea
set_option maxHeartbeats 600000

theorem harmonic_squarefree_geometry (N : ℕ) (hN : Squarefree N) :
    (∃ T, IsFundamentalDomain (harmonicGamma N) T μ) ∧
    (∀ p : ℕ, p.Prime → p ∣ N → harmonicPrimeTiling (harmonicGamma N) μ p (N/p)) ∧
    (∀ L : ℕ, L ∣ N → ∀ n f, f ∈ harmonicCuspSubspace L n → harmonicOwnSquare μ L n f) := by
  obtain ⟨_,domains,tiles,square,_⟩ :=
    harmonic_area_tests N hN (1/2) 1 (by norm_num) harmonicModularDomain
      (harmonic_closed_domain harmonic_modular_cover) harmonic_modular_strip harmonic_transform_decay
  exact ⟨domains,tiles,square⟩

def harmonicLevelDomain (N : ℕ) (hN : Squarefree N) : Set ℂ :=
  (harmonic_squarefree_geometry N hN).1.choose

theorem harmonic_level_domain (N : ℕ) (hN : Squarefree N) :
    IsFundamentalDomain (harmonicGamma N) (harmonicLevelDomain N hN) μ :=
  (harmonic_squarefree_geometry N hN).1.choose_spec

def harmonicCanonicalNew (N : ℕ) (hN : Squarefree N) (n : ℕ) : Submodule ℂ Forms :=
  harmonicPeterssonNew N n (harmonicHyperbolicArea.restrict (harmonicLevelDomain N hN))

theorem harmonic_canonical_new_domain (N : ℕ) (hN : Squarefree N) (n : ℕ)
    (T : Set ℂ) (ht : IsFundamentalDomain (harmonicGamma N) T μ) :
    harmonicCanonicalNew N hN n = harmonicPeterssonNew N n (harmonicHyperbolicArea.restrict T) :=
  harmonic_petersson_new_domain (harmonicGamma N) μ N n (harmonic_effective_gamma N)
    (harmonicLevelDomain N hN) T (harmonic_level_domain N hN) ht

theorem harmonic_trace_canonical_new (N : ℕ) (hN : Squarefree N) (n : ℕ)
    (f : Forms) (a l : ℕ → ℂ) (ε : ℕ → ℤˣ)
    (eigen : harmonicTraceEigenform N n f a l ε) :
    harmonicClassicalNew N n (harmonicCanonicalNew N hN n) f a := by
  obtain ⟨_,tiles,square⟩ := harmonic_squarefree_geometry N hN
  unfold harmonicCanonicalNew
  exact harmonic_trace_new_own_level N n μ (fun _ _ _ => harmonic_area_invariant _)
    harmonic_area_positive tiles (harmonicLevelDomain N hN) (harmonic_level_domain N hN) f a l ε eigen
    (square N (dvd_refl N) n f (harmonic_normalized_subspace eigen.1))
    (fun p _ hd g => square (N/p) (Nat.div_dvd_of_dvd hd) n g.val g.property)

end QuadraticTwists.Hilbert.Hecke
