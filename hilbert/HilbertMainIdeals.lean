import HilbertMainForms

/-! §28, (oneM) and (twoM). Exact differences for the ideal mollifier.
The second difference retains the lower-order local term and the log discrepancy. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset Real NumberField QuadraticTwists.Squarefree QuadraticTwists.Typical QuadraticTwists.Hilbert.Primes
open scoped Classical
variable {F ι : Type} [Field F] [NumberField F]
variable (S : Set (Ideal (𝓞 F))) (X : ℝ) (a : ι → Ideal (𝓞 F) → ℝ) (L : ι → ℝ)

def idealAtom (m : Divisor (Places S X)) (i : ι) :=
  (∏ q, if m q then 1/√(normP q)*a i q.val else 1) * L i

def sharpValue (i : ι) :=
  idealMollifier (cut (normP : Places S X → ℝ) X) (a i) * L i

theorem sharp_value (i : ι)
    (ha : ∀ k : Places S X → ℕ, a i (idealIndex k) = basis k (fun q => a i q.val)) :
    sharpValue S X a L i = sharpMix normP X (idealAtom S X a L) i := by
  unfold sharpValue
  rw [sharp_mollifier S X (a i) ha]
  simp only [sharpMix,idealAtom,sharp,sum_mul,mul_assoc]

theorem main_ideals (s : Finset ι) (v : ι → ℝ) (K κ B C : ℝ)
    (ha : ∀ i ∈ s, ∀ k : Places S X → ℕ, a i (idealIndex k) = basis k (fun q => a i q.val)) :
    let p : Places S X → ℝ := normP
    let h := H p (cut p X)
    let f := idealAtom S X a L
    let M := sharpValue S X a L
    (∑ i ∈ s, v i * M i) - B*h =
      ∑ m, sharp p X m * ((∑ i ∈ s, v i*f m i) - B / index p m) ∧
    (∑ i ∈ s, v i * M i ^ 2) - 2*κ*B*h*(log K + log X) =
      (∑ m, ∑ l, sharp p X m * sharp p X l *
        ((∑ i ∈ s, v i * (f m i * f l i)) - secondEntry p K κ B C m l)) +
      2*κ*(B*(logTerm p X - log X*h) + C*h) := by
  intro p h f M
  have hp : ∀ q, 1 < p q := fun q => lt_of_lt_of_le (by norm_num) (normP_lower q)
  have he : ∀ i ∈ s, M i = sharpMix p X f i := fun i hi => sharp_value S X a L i (ha i hi)
  constructor
  · rw [← sharp_first p X s v f hp B]
    exact congrArg (· - B*h) (sum_congr rfl fun i hi => by rw [he i hi])
  · rw [← sharp_second p X s v f hp K κ B C]
    have e : (∑ i ∈ s, v i * M i ^ 2) = ∑ i ∈ s, v i * sharpMix p X f i ^ 2 :=
      sum_congr rfl fun i hi => by rw [he i hi]
    rw [e]
    unfold h
    ring

end QuadraticTwists.Hilbert.Hecke
