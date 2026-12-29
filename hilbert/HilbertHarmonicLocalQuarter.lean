import HilbertIdealMertensTrace
import HilbertHarmonicPacketTests
import HilbertHarmonicSphericalMass

/-! §28, lines 6687–6710, and §29, lines 6978–6986.
A single family of local components describes the packet at every
cutoff. The untested ambient family imposes sphericity outside the
cutoff. At added places inversion gives both mass and sign one. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F ι : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "I" => Ideal (𝓞 F)
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 200000

theorem harmonic_local_packet_eq (E R : Finset P) (hR : E ⊆ R)
    (p q : P → ι → Prop) (s Ω : Finset ι) (adm : ι → Prop)
    (sph : ∀ v ∉ E, ∀ i, p v i ↔ q v i)
    (ambient : ∀ i, i ∈ s ↔ adm i ∧ ∀ v ∉ R, q v i)
    (packet : ∀ i, i ∈ Ω ↔ adm i ∧ ∀ v, p v i) :
    s.filter (fun i => ∀ v, ∀ _ : v ∈ R, p v i) = Ω := by
  ext i
  rw [mem_filter,ambient,packet]
  constructor
  · rintro ⟨⟨h,ho⟩,hi⟩
    refine ⟨h,fun v => ?_⟩
    by_cases hv : v ∈ R
    · exact hi v hv
    exact (sph v (mt (@hR v) hv) i).mpr (ho v hv)
  rintro ⟨h,hp⟩
  exact ⟨⟨h,fun v hv => (sph v (mt (@hR v) hv) i).mp (hp v)⟩,fun v _ => hp v⟩

variable {τ : ∀ v : FinitePlace F, fieldAt v → ℂ} {d : FinitePlace F → ℕ}
    (L : ∀ v, TracePlace v (τ v) (d v)) (D : ∀ v, MixedFamily v (L v))
    (component : ∀ v, ℕ → ι → (L v).D.Ω)

def harmonicLocalRows (R : Finset P) (κ ε : ℝ) (K : ℕ → ℝ)
    (s Ω : ℕ → Finset ι) (mass : ℕ → ι → ℝ) (Z : ℕ → ι → ℂ) : Prop :=
  (∀ k, ∀ i ∈ s k, 0 ≤ mass k i) ∧
  ∃ (a : ℕ → ι → P → ℂˣ) (V : ℕ → ι → ℝ),
  (∀ᶠ k in atTop, ∀ i ∈ s k, ∀ v ∉ R, ‖(a k i v : ℂ)‖ = 1) ∧
  (∀ᶠ k in atTop, ∀ i ∈ Ω k, mass k i ≠ 0 → omittedEulerLaw R (V k i) (Z k i)) ∧
  ∀ B : ∀ v ∈ R, SpectralTest (L v).D (L v).h,
  let A := fun k i v => if hv : v ∈ R then (B v hv).A (component v k i) else 1
  let w := fun k i => mass k i * ∏ v ∈ R, A k i v
  let m := fun v => if hv : v ∈ R then ∫ x, (B v hv).A x ∂(L v).pl else 1
  let z := fun v => if hv : v ∈ R then
    ∫ x, (B v hv).A x * labelSign ((D v).label x).2 ∂(L v).pl else 1
  let plus := (∏ v ∈ R, m v) + ε * (∏ v ∈ R, z v)
  let f := fun k i => harmonicTraceCoeff R (a k i)
  (∃ H : ℝ, ∀ᶠ k in atTop, WW (mixedPrimeSet R) (K k) (∏ v ∈ R, m v) H (s k) (w k) (f k)) ∧
  (∃ W : ℝ, 0 ≤ W ∧ ∀ᶠ k in atTop,
    firstWtHyp (mixedPrimeSet R) (K k) W plus (s k) (w k) (fun _ => 1) (V k) (f k)) ∧
  (∀ θ : ℝ, 0 < θ → θ < 1/3 → ∃ (H J e : ℝ) (C : ℕ → ℝ) (err : ℕ → I → ℝ),
    0 ≤ H ∧ 0 < e ∧ θ + e < 1/3 ∧ ∀ᶠ k in atTop, |C k| ≤ J ∧
    sharpTTHyp (mixedPrimeSet R) (K k^θ) (K k) (excludedResidue (removedPrimeIdeals R) κ)
      plus (C k) (s k) (w k) (V k) (f k) (err k) ∧
    quarterBlocks (mixedPrimeSet R) (K k) H (e/2) (err k))

variable (E : Finset (FinitePlace F)) (twist : ∀ v, (L v).D.Ω → (L v).D.Ω)
    (Q : FinitePlace F → JointLabel → Prop) (r c₀ : FinitePlace F → ℕ) (η : ℕ → ℝ)
    (ε : ℝ) (σ : FinitePlace F → ℝ) (adm : ℕ → ι → Prop)
    (hc₀ : ∀ v, BallConductor (F:=F) v (τ v) (d v))
    (he : ∀ n, 0 ≤ η n) (ht : Tendsto η atTop (𝓝 0))
    (tests : ∀ v n, localTestConclusion (L v).D (D v).label (L v).h
      (twist v) (r v) (c₀ v) (Q v) (η n))
    (norm : ∀ v ∉ E, (L v).D.μ ((D v).family.levels 0) = 1)
    (sph : ∀ v ∉ E, ∀ x, Q v (twistPair (D v).label (twist v) x) ↔ ((D v).label x).1 = 0)
    (hs : ∀ v ∈ E, ∀ x, Q v (twistPair (D v).label (twist v) x) →
      labelSign ((D v).label x).2 = σ v)
    (sign : ε * (∏ v ∈ E, σ v) = 1)
include hc₀ he ht tests norm sph hs sign

theorem harmonic_local_product_limits :
    let S := fun v => {x | Q v (twistPair (D v).label (twist v) x)}
    let μ := fun v => (L v).pl.real (S v)
    ∃ B : ∀ v, ℕ → SpectralTest (L v).D (L v).h,
    let m := fun n v => ∫ x, (B v n).A x ∂(L v).pl
    let z := fun n v => ∫ x, (B v n).A x * labelSign ((D v).label x).2 ∂(L v).pl
    (∀ v n x, |(B v n).A x - (if x ∈ S v then 1 else 0)| ≤ η n) ∧
    ∀ R : Finset P, E ⊆ R →
      Tendsto (fun n => ∏ v ∈ R, m n v) atTop (𝓝 (∏ v ∈ E, μ v)) ∧
      Tendsto (fun n => (∏ v ∈ R, m n v) + ε * (∏ v ∈ R, z n v))
        atTop (𝓝 (2 * ∏ v ∈ E, μ v)) := by
  intro S μ
  choose B hB using fun v => harmonic_local_limits v (L v) (D v) (hc₀ v)
    (twist v) (r v) (c₀ v) (Q v) η he ht (tests v)
  obtain ⟨_,hp,sg⟩ := harmonic_spherical_enlarge E L D norm S sph
  obtain ⟨sgn,eq⟩ := sg σ hs
  let σ' := fun v => if v ∈ E then σ v else 1
  refine ⟨B,fun v n x => ((hB v).2.2.2.1 n x).2.2,?_⟩
  intro R hR
  have hsign : ε * (∏ v ∈ R, σ' v) = 1 := by rw [(eq R hR).1]; exact sign
  have hm := tendsto_finset_prod R (fun v _ => (hB v).2.2.2.2.1)
  have hz := tendsto_finset_prod R (fun v _ => (hB v).2.2.2.2.2 (σ' v) (sgn v))
  have h := hm.add (hz.const_mul ε)
  rw [prod_mul_distrib,← mul_assoc,hsign,one_mul] at h
  rw [← hp R hR]
  exact ⟨hm,by simpa only [two_mul] using h⟩

theorem harmonic_local_trace_data {R : Finset P} (hR : E ⊆ R)
    {κ : ℝ} {K : ℕ → ℝ} {s Ω : ℕ → Finset ι} {mass : ℕ → ι → ℝ} {Z : ℕ → ι → ℂ}
    (ambient : ∀ k i, i ∈ s k ↔ adm k i ∧ ∀ v ∉ R, ((D v).label (component v k i)).1 = 0)
    (packet : ∀ k i, i ∈ Ω k ↔ adm k i ∧ ∀ v,
      Q v (twistPair (D v).label (twist v) (component v k i)))
    (rows : harmonicLocalRows L D component R κ ε K s Ω mass Z) :
    harmonicTraceData R κ K Ω mass
      (fun v => (L v).pl.real {x | Q v (twistPair (D v).label (twist v) x)}) Z := by
  let S := fun v => {x | Q v (twistPair (D v).label (twist v) x)}
  let μ := fun v => (L v).pl.real (S v)
  let σ' := fun v => if v ∈ E then σ v else 1
  obtain ⟨_,hp,sg⟩ := harmonic_spherical_enlarge E L D norm S sph
  obtain ⟨sgn,eq⟩ := sg σ hs
  have hsign : ε * (∏ v ∈ R, σ' v) = 1 := by rw [(eq R hR).1]; exact sign
  have hΩ : (fun k => (s k).filter (fun i => ∀ v, ∀ _ : v ∈ R, component v k i ∈ S v)) = Ω := by
    funext k
    exact harmonic_local_packet_eq E R hR (fun v i => component v k i ∈ S v)
      (fun v i => ((D v).label (component v k i)).1 = 0) (s k) (Ω k) (adm k)
      (fun v hv i => sph v hv _) (ambient k) (packet k)
  obtain ⟨B,C,sub,sel,_,approx,lim,_,signed⟩ := harmonic_packet_tests R (τ:=τ) (d:=d)
    (fun v _ => L v) (fun v _ => D v) (fun v _ => hc₀ v) (fun v _ => twist v)
    r c₀ Q η he ht (fun v _ => tests v) s (fun v _ => component v)
  have hz := (signed ε σ' (fun v _ => sgn v)).1
  obtain ⟨pos,a,V,unit,euler,tr⟩ := rows
  let J := fun k i v => if _ : v ∈ R then (if component v k i ∈ S v then (1:ℝ) else 0) else 1
  let U := fun k i v => if hv : v ∈ R then (C v hv).A (component v k i) else 1
  let A := fun n k i v => if hv : v ∈ R then (B v hv n).A (component v k i) else 1
  let m := fun n v => if hv : v ∈ R then ∫ x, (B v hv n).A x ∂(L v).pl else 1
  let z := fun n v => if hv : v ∈ R then
    ∫ x, (B v hv n).A x * labelSign ((D v).label x).2 ∂(L v).pl else 1
  refine ⟨s,J,U,A,η,m,z,ε,σ',V,pos,?_,?_,he,ht,approx,?_,hsign,?_,euler,
    a,unit,⟨(∏ v ∈ R, if hv : v ∈ R then ∫ x, (C v hv).A x ∂(L v).pl else 1),(tr C).1⟩,fun n => (tr (fun v hv => B v hv n)).1,
    fun n => (tr (fun v hv => B v hv n)).2.1,
    fun θ hθ hθ' n => (tr (fun v hv => B v hv n)).2.2 θ hθ hθ'⟩
  · rw [← hΩ]; exact sub
  · rw [← hΩ]; exact sel
  · intro v hv
    simpa only [dif_pos hv,m] using lim v hv
  · intro v hv
    simpa only [dif_pos hv,z] using hz v hv

theorem harmonic_local_ordinary_quarter (c H J C A₀ M B₀ G : ℝ) (d₀ : ℕ)
    (hA : 0 ≤ A₀) (hm : 0 ≤ M) (hB : 0 ≤ B₀) (hG : 0 < G)
    (hc : 0 ≤ c) (hC : 0 ≤ C)
    {κ A δ : ℝ} (hκ : 0 < κ) (hd : 0 < δ) (hd' : δ ≤ 1) (ha : 0 ≤ A)
    (count : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ A * Y ^ (1 - δ))
    (K h : ℕ → ℝ) (hK : Tendsto K atTop atTop) (hh : Tendsto h atTop atTop)
    (k : ℕ → InfinitePlace F → ℕ) (Ω ρ : ℕ → Finset ι)
    (b : ℕ → ι → Finset P → ℝ) (D₀ : ℕ → ℝ)
    (pos : ∀ v ∈ E, 0 < (L v).pl.real {x | Q v (twistPair (D v).label (twist v) x)})
    (localPacket : ∀ n i, i ∈ Ω n ↔ adm n i ∧ ∀ v,
      Q v (twistPair (D v).label (twist v) (component v n i)))
    (Z W : ℕ → ι → ℂ) (tw : ℕ → ι → ι)
    (htw : ∀ n, Function.Involutive (tw n))
    (packet : ∀ n i, i ∈ ρ n ↔ tw n i ∈ Ω n)
    (central : ∀ n, ∀ i ∈ ρ n, Z n (tw n i) = W n i)
    (rows : ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      adjointAnalyticRow E c C H J A₀ M B₀ G R (K n) d₀ (k n) (Ω n) (b n) (D₀ n))
    (traces : ∀ᶠ R in atTop, ∃ s : ℕ → Finset ι,
      (∀ n i, i ∈ s n ↔ adm n i ∧ ∀ v ∉ adjointCutoff E R, ((D v).label (component v n i)).1 = 0) ∧
      harmonicLocalRows L D component (adjointCutoff E R) κ ε K s Ω
        (fun n i => adjointMass (b n i) (D₀ n) (adjointCutoff E R)) Z) :
    let μ := fun v => (L v).pl.real {x | Q v (twistPair (D v).label (twist v) x)}
    let m := fun R n i => adjointMass (b n i) (D₀ n) (adjointCutoff E R)
    let r := fun n => c / (∏ v, ((k n v:ℝ)-1))
    let bΩ := ∏ v ∈ E, μ v
    let T := harmonicFullEvent K h Ω Z
    let U := harmonicFullEvent K h ρ W
    0 < bΩ ∧
    (∀ᶠ R in atTop, Tendsto (fun n => ∑ i ∈ Ω n, m R n i) atTop (𝓝 bΩ) ∧
      Lower (fun n => ∑ i ∈ T n, m R n i) (bΩ/4)) ∧
    Tendsto (fun n => r n * (Ω n).card) atTop (𝓝 bΩ) ∧
    Lower (fun n => r n * (T n).card) (bΩ/4) ∧
    1/4 ≤ liminf (fun n => ((T n).card : ℝ) / (Ω n).card) atTop ∧
    Tendsto (fun n => r n * (ρ n).card) atTop (𝓝 bΩ) ∧
    Lower (fun n => r n * (U n).card) (bΩ/4) ∧
    1/4 ≤ liminf (fun n => ((U n).card : ℝ) / (ρ n).card) atTop := by

  intro μ
  have spherical := (harmonic_spherical_enlarge E L D norm
    (fun v => {x | Q v (twistPair (D v).label (twist v) x)}) sph).1
  refine harmonic_count_ordinary_quarter E c H J C A₀ M B₀ G d₀ hA hm hB hG hc hC hκ hd hd'
    ha count K h hK hh k Ω ρ b D₀ μ pos spherical Z W tw htw packet central rows ?_
  filter_upwards [traces] with R hR
  obtain ⟨s,ambient,tr⟩ := hR
  exact harmonic_local_trace_data L D component E twist Q r c₀ η ε σ adm hc₀ he ht tests
    norm sph hs sign subset_union_left ambient localPacket tr

end QuadraticTwists.Hilbert.Hecke

