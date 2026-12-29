import HilbertIdealTrace

/-! §28. Both moment comparisons on the same set of prime ideals.
The constants are uniform in the arithmetic family, conditional on WW,
the Hecke law, the two Mertens inequalities and the cubic remainder. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real QuadraticTwists.Hilbert.Primes QuadraticTwists.Typical
open scoped Classical ContDiff

theorem arithmetic (w : ℝ → ℝ) (hd : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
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
      let M := fun i => ∑ m, Squarefree.coeff p W m *
        ∏ j, if m j then 1/√(p j)*a i j.val else 1
      (∑ i ∈ s, v i * (M i * amp J (T i))^2) ≤ B*(C*exp (3*R)*R^8) + D/X ∧
      |(∑ i ∈ s, v i * (T i)^2) - B * ∑ j ∈ r, 1/p j| ≤ 4*D/X := by
  obtain ⟨C,hC,H⟩ := raw_bound w hd hc hw hn ha
  refine ⟨C,hC,?_⟩
  intro F ι _ _ S K θ B D s v a R X Y J p r hs tr he hk ht ht' hR hA hθ hb hd' hu hl hz W T M
  have hw' := ideal_trace hs tr he
  have hY : 4 ≤ Y := cutoff_large hk rfl hR
  have hr := below_bound S X Y
  let t := fun i (q : Places S X) => a i q.val
  have hmass := (ranges p r (one_lt_rpow hk ht)
    (rpow_le_self_of_one_le hk.le (by linarith)) (show 0 < R by linarith) rfl hu hl).1
  exact ⟨H p r K θ B D s v t normP_lower hk ht ht' (by linarith) hA hθ hY hr hb hd' hu hl hz hw',
    short_bound normP_lower r hk rfl hR ht ht' hθ ha (by linarith) hr hmass hd' s v t hw'⟩

end QuadraticTwists.Hilbert.Hecke
