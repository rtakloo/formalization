import HilbertRawBound
import HilbertShortBound
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-! §§24, 28. Finite good prime sets in the ring of integers. The Hecke
index is an actual integral ideal, independent of norm collisions. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset
variable {F : Type} [Field F] [NumberField F]

def Places (S : Set (Ideal (𝓞 F))) (X : ℝ) :=
  {q : Ideal (𝓞 F) // q ≠ ⊥ ∧ q.IsPrime ∧ q ∉ S ∧ (Ideal.absNorm q:ℝ) ≤ X}

variable {S : Set (Ideal (𝓞 F))} {X : ℝ}

instance placesFinite : Fintype (Places S X) := by
  classical
  apply Set.Finite.fintype
  apply (Ideal.finite_setOf_absNorm_le ⌊X⌋₊).subset
  exact fun q h => Nat.le_floor h.2.2.2

def normP (q : Places S X) := (Ideal.absNorm q.val:ℝ)

theorem normP_lower (q : Places S X) : 2 ≤ normP q := by
  have h0 := mt Ideal.absNorm_eq_zero_iff.mp q.property.1
  have h1 := mt Ideal.absNorm_eq_one_iff.mp q.property.2.1.ne_top
  unfold normP
  exact_mod_cast (show 2 ≤ Ideal.absNorm q.val by omega)

def idealIndex (k : Places S X → ℕ) := ∏ q, q.val ^ k q

theorem norm_index (k : Places S X → ℕ) :
    (Ideal.absNorm (idealIndex k):ℝ) = size normP k := by
  simp only [idealIndex,map_prod,map_pow,Nat.cast_prod,Nat.cast_pow,size,normP]

theorem index_unit (k : Places S X → ℕ) : idealIndex k = ⊤ ↔ k = 0 := by
  constructor
  · intro he
    funext q
    by_contra hn
    have hk : 1 ≤ k q := Nat.one_le_iff_ne_zero.mpr hn
    have hq : q.val ∣ idealIndex k :=
      (dvd_pow_self q.val (Nat.ne_of_gt hk)).trans (dvd_prod_of_mem _ (mem_univ q))
    rw [he,Ideal.dvd_iff_le] at hq
    exact q.property.2.1.ne_top (top_unique hq)
  · rintro rfl
    rw [← Ideal.one_eq_top]; simp only [idealIndex,Pi.zero_apply,pow_zero,prod_const_one]

theorem index_good (k : Places S X → ℕ) (p : Ideal (𝓞 F)) (hs : p ∈ S)
    (hp : p ≠ ⊥) (hpr : p.IsPrime) : ¬ p ∣ idealIndex k := by
  have hh := Ideal.prime_of_isPrime hp hpr
  intro hd
  obtain ⟨q,_,hq⟩ := (hh.dvd_finset_prod_iff (fun q : Places S X => q.val ^ k q)).mp hd
  have he := (q.property.2.1.isMaximal q.property.1).eq_of_le hpr.ne_top
    (Ideal.dvd_iff_le.mp (hh.dvd_of_dvd_pow hq))
  exact q.property.2.2.1 (he.symm ▸ hs)

end QuadraticTwists.Hilbert.Hecke
