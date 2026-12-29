import HilbertHarmonicSignedQuarter
import HilbertHarmonicPatternDistribution
import HilbertAdjointPatternCounts

/-! §30, lines 7043–7058. The unsigned count uses only the WW test
at each fixed enlargement. Central values enter only in the separate
positive-pattern quarter hypothesis in the last theorem. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open QuadraticTwists.Hilbert.Density
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel
variable {F ι : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000

variable (L : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (D : ∀ w, MixedFamily w (L w)) (component : ∀ w, ℕ → ι → (L w).D.Ω)

def harmonicUnsignedTests (R : Finset P) (K : ℕ → ℝ)
    (s : ℕ → Finset ι) (d : ℕ → ι → ℝ) : Prop :=
  (∀ k, ∀ i ∈ s k, 0 ≤ d k i) ∧
  ∀ B : ∀ v, SpectralTest (L v).D (L v).h,
  (∀ v ∈ R, ∀ x, 0 ≤ (B v).A x ∧ (B v).A x ≤ 1) →
  let w := fun k i => d k i * ∏ v ∈ R, (B v).A (component v k i)
  let m := ∏ v ∈ R, ∫ x, (B v).A x ∂(L v).pl
  ∃ H : ℝ, ∀ᶠ k in atTop, ∃ a : ι → Ideal (𝓞 F) → ℝ,
    (∀ i ∈ s k, a i 1 = 1) ∧ WW (mixedPrimeSet R) (K k) m H (s k) (w k) a

theorem harmonic_unsigned_masses
    (E : Finset P) (t : ∀ v, (L v).D.Ω → (L v).D.Ω)
    (Q : P → JointLabel → Prop) (r c : P → ℕ)
    (data : ∀ v, harmonicRelativeInput v (L v) (D v) (t v) (r v))
    (fixed : ∀ v p, Q v p → p.1.1 = c v ∨ p.2.1 = c v)
    (compatible : ∀ v ∈ E, ∃ x, Q v (twistPair (D v).label (t v) x))
    (norm : ∀ v ∉ E, (L v).D.μ ((D v).family.levels 0) = 1)
    (sph : ∀ v ∉ E, ∀ x, Q v (twistPair (D v).label (t v) x) ↔ ((D v).label x).1 = 0)
    (K : ℕ → ℝ) (hK : Tendsto K atTop atTop) (Ω : ℕ → Finset ι)
    (adm : ℕ → ι → Prop) (m : ℕ → ι → Finset P → ℝ)
    (packet : ∀ k i, i ∈ Ω k ↔ adm k i ∧ ∀ v,
      Q v (twistPair (D v).label (t v) (component v k i)))
    (products : ∀ᶠ R in atTop, ∃ s : ℕ → Finset ι,
      (∀ k i, i ∈ s k ↔ adm k i ∧
        ∀ v ∉ adjointCutoff E R, ((D v).label (component v k i)).1 = 0) ∧
      harmonicUnsignedTests L component (adjointCutoff E R) K s
        (fun k i => m k i (adjointCutoff E R))) :
    let b := ∏ v ∈ E, (L v).pl.real {x | Q v (twistPair (D v).label (t v) x)}
    0 < b ∧ ∀ᶠ R in atTop,
      Tendsto (fun k => ∑ i ∈ Ω k, m k i (adjointCutoff E R)) atTop (𝓝 b) := by
  intro b
  let S := fun v => {x | Q v (twistPair (D v).label (t v) x)}
  choose B C pos sub cap approx lim _ using fun v =>
    harmonic_relative_sequence v (L v) (D v) (t v) (r v) (c v) (Q v) (data v) (fixed v)
  refine ⟨prod_pos fun v hv => pos v (compatible v hv),?_⟩
  obtain ⟨_,hp,_⟩ := harmonic_spherical_enlarge E L D norm S sph
  filter_upwards [products] with R hR
  obtain ⟨s,ambient,hd,tr⟩ := hR
  let U := adjointCutoff E R
  have inc : E ⊆ U := subset_union_left
  let d := fun k i => m k i U
  let I := fun k i => if i ∈ Ω k then (1:ℝ) else 0
  let A := fun n k i => ∏ v ∈ U, (B v n).A (component v k i)
  have selected (k : ℕ) : (s k).filter (fun i => ∀ v, ∀ _ : v ∈ U,
      component v k i ∈ S v) = Ω k :=
    harmonic_local_packet_eq E U inc (fun v i => component v k i ∈ S v)
      (fun v i => ((D v).label (component v k i)).1 = 0) (s k) (Ω k) (adm k)
      (fun v hv i => sph v hv _) (ambient k) (packet k)
  have prime := fun p hp => (adjoint_base_primes U p hp).2.ne_top
  have capUnit : ∀ v ∈ U, ∀ x, 0 ≤ (C v).A x ∧ (C v).A x ≤ 1 := by
    intro v _ x
    rw [cap]
    split <;> simp
  have tests (n : ℕ) := tr (fun v => B v n) (fun v _ x => (approx v n x).1)
  have bound := harmonic_ww_mass prime hK (tr C capUnit)
  let M := ∏ v ∈ U, ∫ x, (C v).A x ∂(L v).pl
  have cut : Nonempty (Cutoff s d I A) := by
    refine ⟨⟨fun k i => ∏ v ∈ U, (C v).A (component v k i),
      fun n => (U.card:ℝ)*(1/((n:ℝ)+1)),M+1,hd,?_,fun n => by positivity,?_,
      (bound.eventually_lt_const (show M < M+1 by linarith)).mono fun _ h => h.le⟩⟩
    · intro n k i hi
      have idI := harmonic_packet_indicator U (s k)
        (fun v _ j => component v k j ∈ S v) i hi
      rw [selected k] at idI
      have hprod : (∏ v ∈ U, if component v k i ∈ S v then (1:ℝ) else 0) = I k i := by
        refine Eq.trans ?_ idI
        exact prod_congr rfl fun v hv => by simp only [dif_pos hv]
      rw [← hprod]
      refine harmonic_product_error U (fun v => (B v n).A (component v k i))
        (fun v => if component v k i ∈ S v then 1 else 0)
        (fun v => (C v).A (component v k i)) ?_ ?_ ?_ ?_ ?_
      · intro v _
        exact (abs_of_nonneg (approx v n _).1.1).trans_le (approx v n _).1.2
      · intro v _
        dsimp only
        split <;> simp
      · intro v _
        simp only [cap]
        split <;> simp
      · intro v _ hz
        simp only [cap] at hz
        split at hz
        · exact (one_ne_zero hz).elim
        next hx => exact ⟨(approx v n _).2.1 hx,if_neg (fun h => hx (sub v h))⟩
      · exact fun v _ => (approx v n _).2.2
    · simpa only [mul_zero] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (U.card:ℝ)
  have hm := tendsto_finset_prod U (fun v _ => lim v)
  change Tendsto _ _ (𝓝 (∏ v ∈ U, (L v).pl.real (S v))) at hm
  rw [show (∏ v ∈ U, (L v).pl.real (S v)) = b from hp U inc] at hm
  have sel (k : ℕ) : (s k).filter (fun i => i ∈ Ω k) = Ω k := by
    ext i
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨by rw [← selected k] at h; exact (mem_filter.mp h).1,h⟩⟩
  have mass := cut.some.mass hm (fun n => harmonic_ww_mass prime hK (tests n))
  simpa only [I,mul_ite,mul_one,mul_zero,← sum_filter,sel] using mass

theorem harmonic_unsigned_count [IsTotallyReal F] {Λ Χ : Type}
    (E : Finset P) (t : ∀ v, (L v).D.Ω → (L v).D.Ω)
    (Q : P → JointLabel → Prop) (r c : P → ℕ)
    (data : ∀ v, harmonicRelativeInput v (L v) (D v) (t v) (r v))
    (fixed : ∀ v p, Q v p → p.1.1 = c v ∨ p.2.1 = c v)
    (compatible : ∀ v ∈ E, ∃ x, Q v (twistPair (D v).label (t v) x))
    (norm : ∀ v ∉ E, (L v).D.μ ((D v).family.levels 0) = 1)
    (sph : ∀ v ∉ E, ∀ x, Q v (twistPair (D v).label (t v) x) ↔ ((D v).label x).1 = 0)
    (K : ℕ → ℝ) (hK : Tendsto K atTop atTop) (Ω : ℕ → Finset ι)
    (adm : ℕ → ι → Prop) (m : ℕ → ι → Finset P → ℝ)
    (packet : ∀ k i, i ∈ Ω k ↔ adm k i ∧ ∀ v,
      Q v (twistPair (D v).label (t v) (component v k i)))
    (products : ∀ᶠ R in atTop, ∃ s : ℕ → Finset ι,
      (∀ k i, i ∈ s k ↔ adm k i ∧
        ∀ v ∉ adjointCutoff E R, ((D v).label (component v k i)).1 = 0) ∧
      harmonicUnsignedTests L component (adjointCutoff E R) K s
        (fun k i => m k i (adjointCutoff E R)))
    (C : ℝ) (M : ℕ) (hc : 0 ≤ C)
    (B L₀ c₁ HD HX HU : ℝ) (hc₀ : 0 ≤ c₁)
    (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ) (A : ℝ) (ha : 0 ≤ A)
    (analytic : ∀ Q u, u ∈ family Q → Differentiable ℂ (full u) ∧
      ∃ a : ℕ → ℂ, a 1 = 1 ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (full u s))
    (tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        A * (Q*T^(Module.finrank ℚ F))^(adjointTZPower * (1-σ)))
    (k : ℕ → InfinitePlace F → ℕ)
    (rows : ∀ᶠ cut in atTop, ∀ᶠ j in atTop,
      adjointSignedEndpointRow (Χ:=Χ) E C M B L₀ c₁ HD HX HU
        family full (K j) (k j) (Ω j) (m j) cut)
    (ρ : ℕ → Finset ι) (tw : ℕ → ι → ι)
    (bij : ∀ n, Function.Bijective (tw n))
    (matchRows : ∀ n i, i ∈ ρ n ↔ tw n i ∈ Ω n) :
    let b := ∏ v ∈ E, (L v).pl.real {x | Q v (twistPair (D v).label (t v) x)}
    let scal := fun n => c₁ / (∏ u, ((k n u:ℝ)-1))
    0 < b ∧ Tendsto (fun n => scal n * (ρ n).card) atTop (𝓝 b) := by
  intro b scal
  obtain ⟨hb,mass⟩ := harmonic_unsigned_masses L D component E t Q r c data fixed
    compatible norm sph K hK Ω adm m packet products
  have test := (adjoint_signed_endpoints E C M hc B L₀ c₁ HD HX HU hc₀
    family full A ha analytic tz K hK k Ω m rows).2.1
  refine ⟨hb,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  obtain ⟨R,hR,limit⟩ := ((test (ε/2) (half_pos he)).and mass).exists
  filter_upwards [hR,Metric.tendsto_nhds.mp limit (ε/2) (half_pos he)] with n hn near
  have small := hn (fun _ => 1) (by simp)
  let y := ∑ i ∈ Ω n, m n i (adjointCutoff E R)
  have err : dist (scal n * (Ω n).card) y < ε/2 := by
    rw [Real.dist_eq,← Real.norm_eq_abs,← Complex.norm_real]
    simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast,y,Complex.ofReal_sum]
    simpa only [sum_const,nsmul_eq_mul,mul_one,one_mul] using small
  rw [card_bijective (tw n) (bij n) (matchRows n)]
  exact (dist_triangle _ y _).trans_lt ((add_lt_add err near).trans_eq (add_halves ε))

theorem harmonic_unsigned_patterns [IsTotallyReal F] {Λ Χ S : Type} [Fintype S]
    (E : Finset P) (t : ∀ v, (L v).D.Ω → (L v).D.Ω)
    (Q : (S → ℤˣ) → P → JointLabel → Prop) (r c : P → ℕ)
    (data : ∀ v, harmonicRelativeInput v (L v) (D v) (t v) (r v))
    (fixed : ∀ e v p, Q e v p → p.1.1 = c v ∨ p.2.1 = c v)
    (compatible : ∀ e, ∀ v ∈ E, ∃ x, Q e v (twistPair (D v).label (t v) x))
    (norm : ∀ v ∉ E, (L v).D.μ ((D v).family.levels 0) = 1)
    (sph : ∀ e, ∀ v ∉ E, ∀ x, Q e v (twistPair (D v).label (t v) x) ↔ ((D v).label x).1 = 0)
    (K : ℕ → ℝ) (hK : Tendsto K atTop atTop)
    (C : ℝ) (M : ℕ) (hc : 0 ≤ C)
    (B L₀ c₁ HD HX HU : ℝ) (hc₀ : 0 ≤ c₁)
    (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ) (A : ℝ) (ha : 0 ≤ A)
    (analytic : ∀ Q u, u ∈ family Q → Differentiable ℂ (full u) ∧
      ∃ a : ℕ → ℂ, a 1 = 1 ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (full u s))
    (tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        A * (Q*T^(Module.finrank ℚ F))^(adjointTZPower * (1-σ)))
    (k : ℕ → InfinitePlace F → ℕ)
    (s : ℕ → Finset ι) (label : ℕ → ι → S → ℤˣ)
    (inputs : ∀ e, ∃ (Ω : ℕ → Finset ι) (adm : ℕ → ι → Prop) (m : ℕ → ι → Finset P → ℝ)
      (tw : ℕ → ι → ι),
      (∀ j i, i ∈ Ω j ↔ adm j i ∧ ∀ v,
        Q e v (twistPair (D v).label (t v) (component v j i))) ∧
      (∀ᶠ R in atTop, ∃ a : ℕ → Finset ι,
        (∀ j i, i ∈ a j ↔ adm j i ∧
          ∀ v ∉ adjointCutoff E R, ((D v).label (component v j i)).1 = 0) ∧
        harmonicUnsignedTests L component (adjointCutoff E R) K a
          (fun j i => m j i (adjointCutoff E R))) ∧
      (∀ᶠ cut in atTop, ∀ᶠ j in atTop,
        adjointSignedEndpointRow (Χ:=Χ) E C M B L₀ c₁ HD HX HU family full (K j) (k j) (Ω j) (m j) cut) ∧
      (∀ n, Function.Bijective (tw n)) ∧
      (∀ n i, i ∈ patternRow s label e n ↔ tw n i ∈ Ω n)) :
    let b := fun e => ∏ v ∈ E, (L v).pl.real {x | Q e v (twistPair (D v).label (t v) x)}
    let scal := fun n => c₁ / (∏ u, ((k n u:ℝ)-1))
    (∀ e, 0 < b e ∧ Tendsto (fun n => scal n * (patternRow s label e n).card) atTop (𝓝 (b e))) ∧
    ((∀ n, 0 < scal n) → (∀ p e, b (Function.update e p (-e p)) = b e) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ T : Finset (S → ℤˣ),
        |(((s n).filter fun i => label n i ∈ T).card:ℝ) / (s n).card -
          (T.card:ℝ) / Fintype.card (S → ℤˣ)| < ε) ∧
      ∀ (_ : S) (h : ℕ → ℝ) (Z : ℕ → ι → ℂ) (root : ℕ → ℤˣ),
        (∀ e : S → ℤˣ, ∀ φ : ℕ → ℕ, StrictMono φ →
          (∀ j, root (φ j) * ∏ p, e p = 1) →
          1/4 ≤ liminf (fun j => ((harmonicFullEvent K h (patternRow s label e) Z (φ j)).card : ℝ) /
            (patternRow s label e (φ j)).card) atTop) →
        1/8 ≤ liminf (fun n => ((harmonicFullEvent K h s Z n).card : ℝ) / (s n).card) atTop) := by
  intro b scal
  have counts (e) : 0 < b e ∧ Tendsto (fun n => scal n * (patternRow s label e n).card)
      atTop (𝓝 (b e)) := by
    obtain ⟨Ω,adm,m,tw,packet,products,rows,bij,matchRows⟩ := inputs e
    exact harmonic_unsigned_count L D component E t (Q e) r c data (fixed e)
      (compatible e) norm (sph e) K hK Ω adm m packet products C M hc B L₀ c₁ HD HX HU
      hc₀ family full A ha analytic tz k rows _ tw bij matchRows
  refine ⟨counts,fun pos flip => ⟨harmonic_pattern_distribution s label scal pos b flip counts,?_⟩⟩
  intro p h Z root
  exact pattern_family_eighth s label K h Z root scal pos b (fun e => (counts e).1)
    (fun e => (counts e).2) p (flip p)

end QuadraticTwists.Hilbert.Hecke
