import HilbertIdealMollifier

/-! §28. Both moment comparisons on the same set of prime ideals.
The constants are uniform in the arithmetic family, conditional on WW,
the Hecke law, the two Mertens inequalities and the cubic remainder. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real QuadraticTwists.Hilbert.Primes QuadraticTwists.Typical
open scoped Classical ContDiff

theorem ideal_moments (w : ℝ → ℝ) (hd : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (hw : ∀ x, 1 ≤ x → w x = 0) (hn : ∀ x, |w x| ≤ 1) {A : ℝ} (ha : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F ι : Type} [Field F] [NumberField F]
      (S : Set (Ideal (𝓞 F))) (K θ B D : ℝ) (s : Finset ι)
      (v : ι → ℝ) (a : ι → Ideal (𝓞 F) → ℝ),
      let R := log (log K)
      let X := K^θ
      let Y := K^(1/R^4:ℝ)
      let J := ⌈R^2⌉₊
      let p : Places S X → ℝ := normP
      let r := below S X Y
      (∀ q ∈ S, q ≠ ⊥ ∧ q.IsPrime) → WW S K B D s v a →
      (∀ i ∈ s, ∀ k : Places S X → ℕ, a i (idealIndex k) = basis k (fun q => a i q.val)) →
      1 < K → 0 < θ → θ < 1/3 → 240 ≤ R → 2*A ≤ R → 148 ≤ θ*R^2 →
      0 ≤ B → 0 ≤ D →
      (∑ j, 1/p j) ≤ log (log X)+A →
      log (log Y)-A ≤ (∑ j ∈ r, 1/p j) →
      tiltConstant * (∑ j, 1/(p j)^(3/2:ℝ)) ≤ 2*A →
      let W := fun d => w (log (Squarefree.index p d)/log X)
      let T := fun i => ∑ j ∈ r, 1/√(p j)*a i j.val
      let M := fun i => idealMollifier W (a i)
      (∑ i ∈ s, v i * (M i * amp J (T i))^2) ≤ B*(C*exp (3*R)*R^8) + D/X ∧
      |(∑ i ∈ s, v i * (T i)^2) - B * ∑ j ∈ r, 1/p j| ≤ 4*D/X := by
  obtain ⟨C,hC,H⟩ := arithmetic w hd hc hw hn ha
  refine ⟨C,hC,?_⟩
  intro F ι _ _ S K θ B D s v a R X Y J p r hs tr he hk ht ht' hR hA hθ hb hd' hu hl hz W T M
  obtain ⟨h₁,h₂⟩ := H S K θ B D s v a hs tr he hk ht ht' hR hA hθ hb hd' hu hl hz
  refine ⟨le_trans (le_of_eq ?_) h₁,h₂⟩
  refine sum_congr rfl fun i hi => ?_
  have hx : 1 < X := one_lt_rpow hk ht
  have hw' : ∀ d, X < Squarefree.index p d → W d = 0 := smooth_supported hx hw
  unfold M
  rw [ideal_mollifier_eq W (a i) hw' (he i hi)]

theorem sharp_mollifier {F : Type} [Field F] [NumberField F]
    (S : Set (Ideal (𝓞 F))) (X : ℝ) (a : Ideal (𝓞 F) → ℝ)
    (ha : ∀ k : Places S X → ℕ, a (idealIndex k) = basis k (fun q => a q.val)) :
    let p : Places S X → ℝ := normP
    idealMollifier (Squarefree.cut p X) a =
      ∑ m, Squarefree.coeff p (Squarefree.cut p X) m *
        ∏ q, if m q then 1/√(p q)*a q.val else 1 := by
  intro p
  exact ideal_mollifier_eq _ _ (fun d h => if_neg (not_le.mpr h)) ha

end QuadraticTwists.Hilbert.Hecke
