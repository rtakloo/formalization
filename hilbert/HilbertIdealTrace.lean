import HilbertIdealIndex

/-! §24 to §28. Apply WW only to integral ideals coprime to S.
The unramified Hecke relation and the arithmetic trace remain inputs. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real QuadraticTwists.Hilbert.Primes
open scoped Classical
variable {F ι : Type} [Field F] [NumberField F]

def WW (S : Set (Ideal (𝓞 F))) (K B D : ℝ) (s : Finset ι)
    (v : ι → ℝ) (a : ι → Ideal (𝓞 F) → ℝ) : Prop :=
  ∀ m : Ideal (𝓞 F), 1 ≤ (Ideal.absNorm m:ℝ) → (Ideal.absNorm m:ℝ) ≤ K →
    (∀ q ∈ S, ¬ q ∣ m) →
    |(∑ i ∈ s, v i * a i m) - B * (if m = ⊤ then 1 else 0)| ≤
      D * K^(-3+1/4:ℝ) * (Ideal.absNorm m:ℝ)^(3/2+1/4:ℝ)

theorem ideal_trace {S : Set (Ideal (𝓞 F))} {K B D X : ℝ} {s : Finset ι}
    {v : ι → ℝ} {a : ι → Ideal (𝓞 F) → ℝ}
    (hs : ∀ q ∈ S, q ≠ ⊥ ∧ q.IsPrime) (tr : WW S K B D s v a)
    (hecke : ∀ i ∈ s, ∀ k : Places S X → ℕ,
      a i (idealIndex k) = basis k (fun q => a i q.val))
    (k : Places S X → ℕ) (h1 : 1 ≤ size normP k) (h2 : size normP k ≤ K) :
    |(∑ i ∈ s, v i * basis k (fun q => a i q.val)) - B * (if k = 0 then 1 else 0)| ≤
      D * K^(-3+1/4:ℝ) * (size normP k)^(3/2+1/4:ℝ) := by
  have h := tr (idealIndex k) (by rwa [norm_index]) (by rwa [norm_index])
    (fun q hq => index_good k q hq (hs q hq).1 (hs q hq).2)
  have he : (∑ i ∈ s, v i * a i (idealIndex k)) =
      ∑ i ∈ s, v i * basis k (fun q => a i q.val) :=
    sum_congr rfl fun i hi => by rw [hecke i hi]
  simpa only [norm_index,he,index_unit] using h

def below (S : Set (Ideal (𝓞 F))) (X Y : ℝ) : Finset (Places S X) :=
  univ.filter fun q => normP q ≤ Y

theorem below_bound (S : Set (Ideal (𝓞 F))) (X Y : ℝ) :
    ∀ q ∈ below S X Y, normP q ≤ Y :=
  fun _ h => (mem_filter.mp h).2

end QuadraticTwists.Hilbert.Hecke
