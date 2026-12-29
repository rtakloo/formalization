import HilbertHarmonicEitherSign

/-! §22, lines 5057–5058, and §29, lines 6978–6981.
The first assertion of the main theorem. The scaled count
a_k #F_k tends to bΩ > 0 with a_k = c/∏(k_v − 1) and k_v ≥ 4, so the
family size is between two positive multiples of K = ∏ k_v. The
constant c is then necessarily positive. No sign condition is used. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 200000

theorem family_size_of_scaled_limit {V : Type} [Fintype V] {c b : ℝ}
    (hc : 0 ≤ c) (hb : 0 < b) (K : ℕ → ℝ) (k : ℕ → V → ℕ) (N : ℕ → ℕ)
    (hk : ∀ᶠ n in atTop, (∀ v, 4 ≤ k n v) ∧ (∏ v, (k n v:ℝ)) = K n)
    (lim : Tendsto (fun n => c / (∏ v, ((k n v:ℝ)-1)) * N n) atTop (𝓝 b)) :
    0 < c ∧ ∀ᶠ n in atTop,
      b * (3/4)^(Fintype.card V) / (2*c) * K n ≤ N n ∧ (N n:ℝ) ≤ 2*b/c * K n := by
  have hc' : 0 < c := by
    refine lt_of_le_of_ne hc fun h => ?_
    subst h
    simp only [zero_div,zero_mul] at lim
    exact hb.ne (tendsto_nhds_unique tendsto_const_nhds lim)
  refine ⟨hc',?_⟩
  filter_upwards [hk,lim.eventually_const_lt (show b/2 < b by linarith),
    lim.eventually_lt_const (show b < 2*b by linarith)] with n hn hlow hup
  obtain ⟨h4,hK⟩ := hn
  have h4' (v : V) : (4:ℝ) ≤ k n v := by exact_mod_cast h4 v
  have hP : 0 < ∏ v, ((k n v:ℝ)-1) := prod_pos fun v _ => by linarith [h4' v]
  have hPK : (∏ v, ((k n v:ℝ)-1)) ≤ K n := by
    rw [← hK]
    exact prod_le_prod (fun v _ => by linarith [h4' v]) (fun v _ => by linarith)
  have hKP : (3/4:ℝ)^(Fintype.card V) * K n ≤ ∏ v, ((k n v:ℝ)-1) := by
    rw [← hK,← card_univ,← prod_const,← prod_mul_distrib]
    exact prod_le_prod (fun v _ => by linarith [h4' v]) (fun v _ => by linarith [h4' v])
  rw [div_mul_eq_mul_div,lt_div_iff₀ hP] at hlow
  rw [div_mul_eq_mul_div,div_lt_iff₀ hP] at hup
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
    have h := mul_le_mul_of_nonneg_left hKP hb.le
    linarith
  · rw [div_mul_eq_mul_div,le_div_iff₀ hc']
    have h := mul_le_mul_of_nonneg_left hPK hb.le
    linarith

variable {F ι : Type} [Field F] [NumberField F]
variable {τ : ∀ v : FinitePlace F, fieldAt v → ℂ} {d : FinitePlace F → ℕ}
    (L : ∀ v, TracePlace v (τ v) (d v)) (D : ∀ v, MixedFamily v (L v))
    (component : ∀ v, ℕ → ι → (L v).D.Ω)
    (E : Finset (FinitePlace F)) (twist : ∀ v, (L v).D.Ω → (L v).D.Ω)
    (Q : FinitePlace F → JointLabel → Prop) (r c₀ : FinitePlace F → ℕ) (η : ℕ → ℝ)
    (adm : ℕ → ι → Prop)
    (hc₀ : ∀ v, BallConductor (F:=F) v (τ v) (d v))
    (he : ∀ n, 0 ≤ η n) (ht : Tendsto η atTop (𝓝 0))
    (tests : ∀ v n, localTestConclusion (L v).D (D v).label (L v).h
      (twist v) (r v) (c₀ v) (Q v) (η n))
    (norm : ∀ v ∉ E, (L v).D.μ ((D v).family.levels 0) = 1)
    (sph : ∀ v ∉ E, ∀ x, Q v (twistPair (D v).label (twist v) x) ↔ ((D v).label x).1 = 0)
include hc₀ he ht tests norm sph

theorem harmonic_family_size (c H J C A₀ M B₀ G : ℝ) (d₀ : ℕ)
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
    0 < c ∧ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ n in atTop,
      c₁ * K n ≤ (ρ n).card ∧ ((ρ n).card:ℝ) ≤ c₂ * K n := by
  obtain ⟨hb,_,_,total⟩ := harmonic_either_sign_count L D component E twist Q r c₀ η adm
    hc₀ he ht tests norm sph c H J C A₀ M B₀ G d₀ hA hm hB hG hc hC hκ hd hd' ha count
    K hK k Ω ρ b D₀ pos localPacket tw htw packet rows traces
  obtain ⟨R,hR⟩ := rows.exists
  obtain ⟨hc',size⟩ := family_size_of_scaled_limit hc hb K k (fun n => (ρ n).card)
    (hR.mono fun n row => ⟨row.1,row.2.1⟩) total
  exact ⟨hc',_,_,by positivity,by positivity,size⟩

end QuadraticTwists.Hilbert.Hecke
