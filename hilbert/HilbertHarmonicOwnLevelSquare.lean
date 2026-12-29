import HilbertHarmonicGammaDomain
import HilbertHarmonicPeterssonScale

/-! §22, 5093–5097. Square norms on one domain at each form's own level. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Filter Finset
open scoped Classical ComplexConjugate
attribute [local instance] harmonicGammaMeas harmonic_gamma_countable harmonic_gamma_singleton
  harmonic_gamma_action
set_option maxHeartbeats 2500000
local notation "Forms" => ({z : ℂ // 0 < Complex.im z} → ℂ)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℤ
local notation "extU" => harmonicUpperExtension

theorem harmonic_square_invariant (m n : ℕ) (g : Forms)
    (hg : g ∈ harmonicCuspSubspace m n) (A : Mat) (det : A.det = 1)
    (dvd : (m:ℤ) ∣ A 1 0) (z : ℂ) (hz : 0 < z.im) :
    harmonicPetersson (n+1) (extU g) (extU g) (harmonicMobius A z) =
      harmonicPetersson (n+1) (extU g) (extU g) z := by
  have law := hg.2.1 A det dvd z hz
  rw [harmonic_petersson_change (n+1) A det z _ _ law,law,
    mul_div_cancel_left₀ _ (pow_ne_zero _ (harmonic_gamma_upper A det z hz).1)]
  rfl

theorem harmonic_square_domains (N m n : ℕ) (dv : m ∣ N) (g : Forms)
    (hg : g ∈ harmonicCuspSubspace m n)
    (μ : Measure ℂ) [SMulInvariantMeasure (harmonicGamma N) ℂ μ]
    (S T : Set ℂ) (hs : IsFundamentalDomain (harmonicGamma N) S μ)
    (ht : IsFundamentalDomain (harmonicGamma N) T μ) :
    let F := harmonicPetersson (n+1) (extU g) (extU g)
    (IntegrableOn F S μ ↔ IntegrableOn F T μ) ∧
      (∫ z in S, F z ∂μ) = ∫ z in T, F z ∂μ := by
  intro F
  have inv (γ : harmonicGamma N) (z : ℂ) : F (γ • z) = F z := by
    obtain ⟨A,det,level,act⟩ := (harmonic_effective_gamma N).2.1 γ
    rw [act]
    split
    case isFalse => rfl
    case isTrue hz =>
      exact harmonic_square_invariant m n g hg A det (dvd_trans (by exact_mod_cast dv) level) z hz
  exact ⟨hs.integrableOn_iff ht inv,hs.setIntegral_eq ht inv⟩

theorem harmonic_square_index (p m n : ℕ) (hp : p.Prime) (b d : ℤ)
    (bez : (p:ℤ)*d-(m:ℤ)*b = 1) (μ : Measure ℂ)
    [SMulInvariantMeasure (harmonicGamma m) ℂ μ]
    [SMulInvariantMeasure (harmonicGamma (p*m)) ℂ μ]
    (pos : ∀ᵐ z ∂μ, 0 < z.im)
    (S T : Set ℂ) (hs : IsFundamentalDomain (harmonicGamma m) S μ)
    (ht : IsFundamentalDomain (harmonicGamma (p*m)) T μ)
    (g : Forms) (hg : g ∈ harmonicCuspSubspace m n)
    (sq : IntegrableOn (harmonicPetersson (n+1) (extU g) (extU g)) S μ) :
    let F := harmonicPetersson (n+1) (extU g) (extU g)
    IntegrableOn F T μ ∧
      (∫ z in T, F z ∂μ) = ((p:ℂ)+1) * ∫ z in S, F z ∂μ := by
  intro F
  let R := fun i => harmonicMobius (harmonicTraceRep p m b d i)
  let U := ⋃ i, harmonicGammaMap (harmonicTraceRep p m b d i) '' S
  obtain ⟨hu,low,_,tiles⟩ := harmonic_gamma_domain p m hp b d bez μ pos S hs
  have meas (i) : Measurable (R i) := by unfold R harmonicMobius; fun_prop
  have mf : Measurable F := by
    have mg := harmonic_cusp_measurable hg
    exact (((Complex.continuous_ofReal.comp Complex.continuous_im).pow _).measurable.mul mg).mul
      (Complex.continuous_conj.measurable.comp mg)
  have eq (i) : (F ∘ R i) =ᵐ[μ.restrict S] F := by
    obtain ⟨det,dv⟩ := harmonic_trace_level p m b d bez i
    exact low.mono fun z hz => harmonic_square_invariant m n g hg _ det dv z hz
  have term (i) : Integrable F ((μ.restrict S).map (R i)) :=
    (integrable_map_measure mf.aestronglyMeasurable (meas i).aemeasurable).mpr
      (Integrable.congr sq (eq i).symm)
  have each (i) : (∫ z, F z ∂((μ.restrict S).map (R i))) = ∫ z in S, F z ∂μ := by
    rw [integral_map (meas i).aemeasurable mf.aestronglyMeasurable]
    exact integral_congr_ae (eq i)
  obtain ⟨int,change⟩ := harmonic_square_domains (p*m) m n (dvd_mul_left _ _) g hg μ U T hu ht
  rw [← int,← change]
  have tile : μ.restrict U = Measure.sum (fun i => (μ.restrict S).map (R i)) := tiles
  have sum : Integrable F (Measure.sum (fun i => (μ.restrict S).map (R i))) := by
    rw [Measure.sum_fintype,integrable_finset_sum_measure]
    exact fun i _ => term i
  unfold IntegrableOn
  rw [tile,integral_sum_measure sum,tsum_fintype]
  refine ⟨sum,?_⟩
  simp_rw [each]
  simp [nsmul_eq_mul]

/-- The domains witnessing square integrability can depend on the individual forms.
Neither one needs to be the domain used for the two mixed integrals. -/
def harmonicOwnSquare (μ : Measure ℂ) (N n : ℕ) (f : Forms) : Prop :=
  ∃ S, IsFundamentalDomain (harmonicGamma N) S μ ∧
    IntegrableOn (harmonicPetersson (n+1) (extU f) (extU f)) S μ

theorem harmonic_own_level_integrable (p m n : ℕ) (hp : p.Prime) (μ : Measure ℂ)
    [SMulInvariantMeasure (harmonicGamma m) ℂ μ]
    [SMulInvariantMeasure (harmonicGamma (p*m)) ℂ μ]
    (pos : ∀ᵐ z ∂μ, 0 < z.im)
    (tiles : harmonicPrimeTiling (harmonicGamma (p*m)) μ p m)
    (S : Set ℂ) (hs : IsFundamentalDomain (harmonicGamma (p*m)) S μ)
    (f g : Forms) (hf : f ∈ harmonicCuspSubspace (p*m) n) (hg : g ∈ harmonicCuspSubspace m n)
    (sf : harmonicOwnSquare μ (p*m) n f) (sg : harmonicOwnSquare μ m n g) :
    IntegrableOn (harmonicPetersson (n+1) (extU f) (extU g)) S μ ∧
    IntegrableOn (harmonicPetersson (n+1) (extU f) (fun z => extU g (p*z))) S μ := by
  apply harmonic_petersson_integrable (harmonicGamma (p*m)) μ p m n hp
    (harmonic_effective_gamma _) tiles S hs f g hf hg
  intro U hu
  obtain ⟨T,ht,high⟩ := sf
  obtain ⟨L,hl,low⟩ := sg
  obtain ⟨b,d,_,_,_,bez,_⟩ := tiles
  exact ⟨(harmonic_square_domains (p*m) (p*m) n (dvd_refl _) f hf μ T U ht hu).1.mp high,
    (harmonic_square_index p m n hp b d bez μ pos L U hl hu g hg low).1⟩

theorem harmonic_trace_new_own_level (N n : ℕ) (μ : Measure ℂ)
    [SMulInvariantMeasure (harmonicGamma N) ℂ μ]
    (inv : ∀ p : ℕ, p.Prime → p ∣ N → SMulInvariantMeasure (harmonicGamma (N/p)) ℂ μ)
    (pos : ∀ᵐ z ∂μ, 0 < z.im)
    (tiles : ∀ p : ℕ, p.Prime → p ∣ N → harmonicPrimeTiling (harmonicGamma N) μ p (N/p))
    (S : Set ℂ) (hs : IsFundamentalDomain (harmonicGamma N) S μ)
    (f : Forms) (a l : ℕ → ℂ) (ε : ℕ → ℤˣ)
    (eigen : harmonicTraceEigenform N n f a l ε)
    (high : harmonicOwnSquare μ N n f)
    (low : ∀ p : ℕ, p.Prime → p ∣ N → ∀ g : harmonicCuspSubspace (N/p) n,
      harmonicOwnSquare μ (N/p) n g.val) :
    harmonicClassicalNew N n (harmonicPeterssonNew N n (μ.restrict S)) f a := by
  apply harmonic_trace_classical_new (harmonicGamma N) μ N n (harmonic_effective_gamma N)
    S hs tiles f a l ε eigen
  intro p hp dv g
  let m := N/p
  have prod : p*m = N := Nat.mul_div_cancel' dv
  letI : SMulInvariantMeasure (harmonicGamma m) ℂ μ := inv p hp dv
  letI : SMulInvariantMeasure (harmonicGamma (p*m)) ℂ μ := by rw [prod]; infer_instance
  refine harmonic_own_level_integrable p m n hp μ pos ?_ S ?_ f g.val ?_ g.property ?_ (low p hp dv g)
  · rw [prod]; exact tiles p hp dv
  · rw [prod]; exact hs
  · rw [prod]; exact harmonic_normalized_subspace eigen.1
  · rw [prod]; exact high

end QuadraticTwists.Hilbert.Hecke
