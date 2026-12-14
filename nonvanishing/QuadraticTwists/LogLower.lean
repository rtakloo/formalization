import QuadraticTwists.LogTiltSmooth

/-! # Equation (17.2) with a positive mollified cutoff and the actual complex central value -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve TraceError ShortGaussian Real Filter Topology Finset Typical Gaussian
open scoped Classical

def centralLog (I : Instance) (i : Fin I.F.d) :=
  (log ‖I.X.central i‖ + B (K I)/2) / √(B (K I))

def lowerEvent (J : ℕ → Instance) (P : Finset ℕ) (a ξ b : ℝ) (k : ℕ) :=
  univ.filter fun i => b ≤ |(box (J k) P a).value i| ∧
    ((J k).X.central i = 0 ∨ centralLog (J k) i < Z J P (J 0).D k i - ξ)

variable (J : ℕ → Instance) (P : Finset ℕ) {a : ℝ}

theorem coordinate_eq (hP : ∀ k, forbidden (J k) P = P)
    (hd : ∀ k, (J k).D = (J 0).D) {k : ℕ} (hy : Y (K (J k)) ≤ K (J k)^a)
    (i : Fin (J k).F.d) :
    (coord J P a).Z k i = Z J P (J 0).D k i := by
  have ht : small (box (J k) P a) (Y (K (J k))) = supportSet P (K (J k)) := by
    change ((primes (K (J k)^a) \ forbidden (J k) P).filter
      fun p : ℕ => (p:ℝ) ≤ Y (K (J k))) = primes (Y (K (J k))) \ P
    rw [hP]
    ext p
    constructor
    · intro h
      obtain ⟨h₁,h₂⟩ := mem_filter.mp h
      obtain ⟨hp,hP'⟩ := mem_sdiff.mp h₁
      exact mem_sdiff.mpr ⟨ProductRule.prime_mem (mem_filter.mp hp).2 h₂,hP'⟩
    · intro h
      obtain ⟨hp,ho⟩ := mem_sdiff.mp h
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨primes_subset hy hp,ho⟩,(PrimeSum.prime_bounds hp).2⟩
  rw [Z_formula]
  change primeSum (box (J k) P a) (Y (K (J k))) (eigen (J k).F i) / _ = _
  rw [primeSum,ht]
  simp only [box,hd k,supportSet,coord]

theorem raw_of_rare (H : Petersson.Inputs) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hω : ∀ k i, 0 < weight (J k).F i) {A : Event (fun k => (J k).F.d)}
    (h : Rare (law J hω) A) :
    Tendsto (fun k => ∑ i ∈ A k, weight (J k).F i) atTop (𝓝 0) := by
  unfold Rare at h
  have ht := (mass_limit J H hw).mul h
  rw [mul_zero] at ht
  refine ht.congr fun k => ?_
  rw [Law.mass,mul_sum]
  exact sum_congr rfl fun i _ => by rw [law,Transfer.scaled,Transfer.raw_one]

theorem loglo (E : PrimeEstimates) (H : SquareTrace.External) (F : Active.Fourier)
    (hp : ∀ p ∈ P, Nat.Prime p) (hP : ∀ k, forbidden (J k) P = P)
    (ha : 0 < a) (ha' : a < 1/3) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hd : ∀ k, (J k).D = (J 0).D) (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hω : ∀ k i, 0 < weight (J k).F i) (D : Transfer.Ramanujan)
    {ξ b : ℝ} (hξ : 0 < ξ) (hb : 0 < b) :
    Tendsto (fun k => ∑ i ∈ lowerEvent J P a ξ b k, weight (J k).F i) atTop (𝓝 0) := by
  have ht := control J P E H.first.petersson H.hecke ha ha' hw hω
  have hm := smooth J P E hp hP ha ha' hw hd hω D H F hs
  apply raw_of_rare J H.first.petersson hw hω
  apply (Coordinate.control_low_rare ht hm hξ hb).sub
  filter_upwards [hw.eventually (lengths ha ha')] with k hk
  intro i hi
  obtain ⟨hv,hg⟩ := (mem_filter.mp hi).2
  refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  by_cases hz : central (J k) i = 0
  · exact Or.inl hz
  right
  rw [coordinate_eq J P hP hd hk.2.2.2.1 i]
  have hn : (J k).X.central i ≠ 0 := by
    intro he
    exact hz (by rw [central,he,Complex.zero_re])
  refine lt_of_le_of_lt ?_ (hg.resolve_left hn)
  exact div_le_div_of_nonneg_right (add_le_add
    (log_le_log (abs_pos.mpr hz) (Complex.abs_re_le_norm _)) le_rfl) (sqrt_nonneg _)

end QuadraticTwists.Arithmetic.Joint.LogTilt
