import HilbertHarmonicLocalQuarter

/-! §28, lines 6687–6705, and §29, lines 6978–6982.
The mass limit uses formula (ww) at the unit ideal only, for the
approximating tests and for the fixed conductor majorant. Neither the
root number, the sign condition nor a moment estimate enters. The
count of the full family then follows for either sign. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F ι : Type} [Field F] [NumberField F]
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 200000

variable {τ : ∀ v : FinitePlace F, fieldAt v → ℂ} {d : FinitePlace F → ℕ}
    (L : ∀ v, TracePlace v (τ v) (d v)) (D : ∀ v, MixedFamily v (L v))
    (component : ∀ v, ℕ → ι → (L v).D.Ω)

/-- Nonnegative harmonic weights on the ambient family and formula (ww)
for every product of admissible spectral tests at the cutoff R. No sign,
first moment or second moment is part of these rows. -/
def harmonicMassRows (R : Finset (FinitePlace F)) (K : ℕ → ℝ)
    (s : ℕ → Finset ι) (mass : ℕ → ι → ℝ) : Prop :=
  (∀ k, ∀ i ∈ s k, 0 ≤ mass k i) ∧
  ∃ a : ℕ → ι → FinitePlace F → ℂˣ,
  ∀ B : ∀ v ∈ R, SpectralTest (L v).D (L v).h,
  let A := fun k i v => if hv : v ∈ R then (B v hv).A (component v k i) else 1
  let w := fun k i => mass k i * ∏ v ∈ R, A k i v
  let m := fun v => if hv : v ∈ R then ∫ x, (B v hv).A x ∂(L v).pl else 1
  let f := fun k i => harmonicTraceCoeff R (a k i)
  ∃ H : ℝ, ∀ᶠ k in atTop, WW (mixedPrimeSet R) (K k) (∏ v ∈ R, m v) H (s k) (w k) (f k)

variable (E : Finset (FinitePlace F)) (twist : ∀ v, (L v).D.Ω → (L v).D.Ω)
    (Q : FinitePlace F → JointLabel → Prop) (r c₀ : FinitePlace F → ℕ) (η : ℕ → ℝ)
    (adm : ℕ → ι → Prop)
    (hc₀ : ∀ v, BallConductor (F:=F) v (τ v) (d v))
    (he : ∀ n, 0 ≤ η n) (ht : Tendsto η atTop (𝓝 0))
    (tests : ∀ v n, localTestConclusion (L v).D (D v).label (L v).h
      (twist v) (r v) (c₀ v) (Q v) (η n))
    (norm : ∀ v ∉ E, (L v).D.μ ((D v).family.levels 0) = 1)
    (sph : ∀ v ∉ E, ∀ x, Q v (twistPair (D v).label (twist v) x) ↔ ((D v).label x).1 = 0)
include hc₀ he ht tests norm sph

theorem harmonic_either_sign_mass {R : Finset (FinitePlace F)} (hR : E ⊆ R)
    {K : ℕ → ℝ} (hK : Tendsto K atTop atTop)
    {s Ω : ℕ → Finset ι} {mass : ℕ → ι → ℝ}
    (ambient : ∀ k i, i ∈ s k ↔ adm k i ∧ ∀ v ∉ R, ((D v).label (component v k i)).1 = 0)
    (packet : ∀ k i, i ∈ Ω k ↔ adm k i ∧ ∀ v,
      Q v (twistPair (D v).label (twist v) (component v k i)))
    (rows : harmonicMassRows L component R K s mass) :
    Tendsto (fun k => ∑ i ∈ Ω k, mass k i) atTop
      (𝓝 (∏ v ∈ E, (L v).pl.real {x | Q v (twistPair (D v).label (twist v) x)})) := by
  let S := fun v => {x | Q v (twistPair (D v).label (twist v) x)}
  let μ := fun v => (L v).pl.real (S v)
  obtain ⟨_,hp,_⟩ := harmonic_spherical_enlarge E L D norm S sph
  have hΩ : (fun k => (s k).filter (fun i => ∀ v, ∀ _ : v ∈ R, component v k i ∈ S v)) = Ω := by
    funext k
    exact harmonic_local_packet_eq E R hR (fun v i => component v k i ∈ S v)
      (fun v i => ((D v).label (component v k i)).1 = 0) (s k) (Ω k) (adm k)
      (fun v hv i => sph v hv _) (ambient k) (packet k)
  obtain ⟨B,C,sub,sel,_,approx,lim,_,_⟩ := harmonic_packet_tests R (τ:=τ) (d:=d)
    (fun v _ => L v) (fun v _ => D v) (fun v _ => hc₀ v) (fun v _ => twist v)
    r c₀ Q η he ht (fun v _ => tests v) s (fun v _ => component v)
  obtain ⟨pos,a,tr⟩ := rows
  let J := fun k i v => if _ : v ∈ R then (if component v k i ∈ S v then (1:ℝ) else 0) else 1
  let U := fun k i v => if hv : v ∈ R then (C v hv).A (component v k i) else 1
  let A := fun n k i v => if hv : v ∈ R then (B v hv n).A (component v k i) else 1
  let m := fun n v => if hv : v ∈ R then ∫ x, (B v hv n).A x ∂(L v).pl else 1
  have unit (k : ℕ) : ∀ i ∈ s k, harmonicTraceCoeff R (a k i) 1 = 1 := fun i _ => by
    simp only [harmonicTraceCoeff,wwEulerCoeff_one,Complex.one_re]
  have hm : ∀ v ∈ R, Tendsto (fun n => m n v) atTop (𝓝 (μ v)) := by
    intro v hv
    simpa only [dif_pos hv,m] using lim v hv
  have sub' : ∀ k, Ω k ⊆ s k := by rw [← hΩ]; exact sub
  have sel' : ∀ k, ∀ i ∈ s k, (∏ v ∈ R, J k i v) = if i ∈ Ω k then 1 else 0 := by
    rw [← hΩ]; exact sel
  have major : ∃ B₀ H : ℝ, ∀ᶠ k in atTop, ∃ f : ι → Ideal (𝓞 F) → ℝ, (∀ i ∈ s k, f i 1 = 1) ∧
      WW (mixedPrimeSet R) (K k) B₀ H (s k) (fun i => mass k i * ∏ v ∈ R, U k i v) f := by
    obtain ⟨H,hH⟩ := tr C
    exact ⟨_,H,hH.mono fun k hk => ⟨_,unit k,hk⟩⟩
  have ww : ∀ n, ∃ H : ℝ, ∀ᶠ k in atTop, ∃ f : ι → Ideal (𝓞 F) → ℝ, (∀ i ∈ s k, f i 1 = 1) ∧
      WW (mixedPrimeSet R) (K k) (∏ v ∈ R, m n v) H (s k)
        (fun i => mass k i * ∏ v ∈ R, A n k i v) f := by
    intro n
    obtain ⟨H,hH⟩ := tr (fun v hv => B v hv n)
    exact ⟨H,hH.mono fun k hk => ⟨_,unit k,hk⟩⟩
  have h := (harmonic_approximation
    (fun p hp => (adjoint_base_primes R p hp).2.ne_top) hK R mass pos Ω sub' J U A sel'
    η he ht approx μ m hm (fun _ _ => True) major ww).1
  rw [hp R hR] at h
  exact h

theorem harmonic_either_sign_count (c H J C A₀ M B₀ G : ℝ) (d₀ : ℕ)
    (hA : 0 ≤ A₀) (hm : 0 ≤ M) (hB : 0 ≤ B₀) (hG : 0 < G)
    (hc : 0 ≤ c) (hC : 0 ≤ C)
    {κ A δ : ℝ} (hκ : 0 < κ) (hd : 0 < δ) (hd' : δ ≤ 1) (ha : 0 ≤ A)
    (count : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ A * Y ^ (1 - δ))
    (K : ℕ → ℝ) (hK : Tendsto K atTop atTop)
    (k : ℕ → InfinitePlace F → ℕ) (Ω ρ : ℕ → Finset ι)
    (b : ℕ → ι → Finset (FinitePlace F) → ℝ) (D₀ : ℕ → ℝ)
    (pos : ∀ v ∈ E, 0 < (L v).pl.real {x | Q v (twistPair (D v).label (twist v) x)})
    (localPacket : ∀ n i, i ∈ Ω n ↔ adm n i ∧ ∀ v,
      Q v (twistPair (D v).label (twist v) (component v n i)))
    (tw : ℕ → ι → ι) (htw : ∀ n, Function.Involutive (tw n))
    (packet : ∀ n i, i ∈ ρ n ↔ tw n i ∈ Ω n)
    (rows : ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      adjointAnalyticRow E c C H J A₀ M B₀ G R (K n) d₀ (k n) (Ω n) (b n) (D₀ n))
    (traces : ∀ᶠ R in atTop, ∃ s : ℕ → Finset ι,
      (∀ n i, i ∈ s n ↔ adm n i ∧ ∀ v ∉ adjointCutoff E R, ((D v).label (component v n i)).1 = 0) ∧
      harmonicMassRows L component (adjointCutoff E R) K s
        (fun n i => adjointMass (b n i) (D₀ n) (adjointCutoff E R))) :
    let μ := fun v => (L v).pl.real {x | Q v (twistPair (D v).label (twist v) x)}
    let m := fun R n i => adjointMass (b n i) (D₀ n) (adjointCutoff E R)
    let r := fun n => c / (∏ v, ((k n v:ℝ)-1))
    let bΩ := ∏ v ∈ E, μ v
    0 < bΩ ∧
    (∀ᶠ R in atTop, Tendsto (fun n => ∑ i ∈ Ω n, m R n i) atTop (𝓝 bΩ)) ∧
    Tendsto (fun n => r n * (Ω n).card) atTop (𝓝 bΩ) ∧
    Tendsto (fun n => r n * (ρ n).card) atTop (𝓝 bΩ) := by
  intro μ m _ bΩ
  have hb : 0 < bΩ := prod_pos pos
  have harm : ∀ᶠ R in atTop, Tendsto (fun n => ∑ i ∈ Ω n, m R n i) atTop (𝓝 bΩ) := by
    filter_upwards [traces] with R hR
    obtain ⟨s,ambient,tr⟩ := hR
    exact harmonic_either_sign_mass L D component E twist Q r c₀ η adm hc₀ he ht tests
      norm sph subset_union_left hK ambient localPacket tr
  obtain ⟨N,hp⟩ := ideal_mertens_of_count hκ hd hd' ha count
  obtain ⟨q,hq,primes⟩ := adjoint_sieve_primes_of_prefix E hp
  have linearCount : ∀ Y : ℝ, 1 ≤ Y →
      ((awayIdeals (F:=F) ∅ Y).card : ℝ) ≤ (κ+A) * Y := by
    intro Y hY
    have hu := (le_abs_self _).trans (count Y hY)
    have hpow := Real.rpow_le_rpow_of_exponent_le hY (by linarith : 1-δ ≤ 1)
    rw [Real.rpow_one] at hpow
    linarith [mul_le_mul_of_nonneg_left hpow ha]
  have total := (adjoint_analytic_quarter E c H J C (κ+A) q A₀ M B₀ G d₀
    hA hm hB hG hc hC hq primes linearCount K hK k Ω Ω (fun _ => Subset.rfl) b D₀ hb rows
    harm (harm.mono fun R h p hp => h.eventually_const_lt (hp.trans (by linarith)))).1
  refine ⟨hb,harm,total,?_⟩
  have cards (n : ℕ) : (ρ n).card = (Ω n).card :=
    card_bijective (tw n) (htw n).bijective (packet n)
  simp_rw [cards]
  exact total

end QuadraticTwists.Hilbert.Hecke
