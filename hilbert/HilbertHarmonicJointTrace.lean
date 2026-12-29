import HilbertHarmonicNormalizedCuspImage
import HilbertHarmonicTranslateConverse
import HilbertHarmonicTraceTest
import HilbertHarmonicAtkinFinite

/-! §30, 7036–7039. Joint prime trace kernels on the normalized cusp image.
At a fixed Atkin–Lehner sign the bad-prime law also follows from the trace. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset
open scoped Classical
set_option maxHeartbeats 2400000
set_option quotPrecheck false

local notation "Forms" => ({z : ℂ // 0 < z.im} → ℂ)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℤ

def harmonicJointTrace (N n : ℕ) (f : Forms) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ N → ∀ b d : ℤ, (p:ℤ)*d-((N/p:ℕ):ℤ)*b = 1 →
    ∀ z : ℂ, 0 < z.im →
      harmonicPrimeTrace p (N/p) (n+1) b d (harmonicUpperExtension f) z = 0 ∧
      harmonicPrimeTrace p (N/p) (n+1) b d
        (harmonicAtkinOp p (N/p) (n+1) b d (harmonicUpperExtension f)) z = 0

def harmonicTraceSum (p m n : ℕ) (b d : ℤ) (g : ℂ → ℂ) (z : ℂ) :=
  ∑ q : Option (Fin p),
    let γ := harmonicTraceRep p m b d q
    g (((γ 0 0:ℂ)*z+γ 0 1)/((γ 1 0:ℂ)*z+γ 1 1)) / ((γ 1 0:ℂ)*z+γ 1 1)^(2*(n+2))

theorem harmonic_joint_transversal {N n : ℕ} {f : Forms} (trace : harmonicJointTrace N n f)
    (p : ℕ) (hp : p.Prime) (dv : p ∣ N) (b d : ℤ)
    (bez : (p:ℤ)*d-((N/p:ℕ):ℤ)*b = 1) :
    let m := N/p
    let rep := harmonicTraceRep p m b d
    let g := harmonicUpperExtension f
    (∀ q, (rep q).det = 1 ∧ (m:ℤ) ∣ rep q 1 0) ∧
    (∀ γ : Mat, γ.det = 1 → (m:ℤ) ∣ γ 1 0 →
      ∃! q, ∃ δ : Mat, δ.det = 1 ∧ (N:ℤ) ∣ δ 1 0 ∧ γ = δ * rep q) ∧
    ∀ z : ℂ, 0 < z.im →
      harmonicTraceSum p m n b d g z = 0 ∧
      harmonicTraceSum p m n b d (harmonicAtkinOp p m (n+1) b d g) z = 0 := by
  intro m rep g
  refine ⟨harmonic_trace_level p m b d bez,?_,?_⟩
  · intro γ det lev
    have prod : (p:ℤ)*m = N := by exact_mod_cast Nat.mul_div_cancel' dv
    simpa only [prod,rep] using harmonic_trace_transversal p m hp b d bez γ det lev
  intro z hz
  have eq (h : ℂ → ℂ) :
      harmonicTraceSum p m n b d h z = harmonicPrimeTrace p m (n+1) b d h z :=
    harmonic_trace_sum p m (n+1) b d h z
  rw [eq,eq]
  exact trace p hp dv b d bez z hz

theorem harmonic_trace_recovers_u (p m n : ℕ) (hp : p.Prime) (b d : ℤ)
    (f : ℂ → ℂ) (ε : ℂ) (sq : ε^2 = 1)
    (act : ∀ z : ℂ, 0 < z.im → harmonicAtkinOp p m n b d f z = ε*f z)
    (trace : ∀ z : ℂ, 0 < z.im → harmonicPrimeTrace p m n b d f z = 0) :
    harmonicTranslateLaw f p 0 (-ε * (p:ℂ)^n) := by
  intro z hz
  have h : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have shift (j : ℕ) (_ : j ∈ range p) : harmonicAtkinOp p m n b d f ((z+j)/p) =
      ε * f ((z+j)/p) := by
    apply act
    simp only [Complex.div_natCast_im,Complex.add_im,Complex.natCast_im,add_zero]
    exact div_pos hz (by exact_mod_cast hp.pos)
  have raw := trace z hz
  rw [harmonic_prime_trace p m n hp,sum_congr rfl shift,← mul_sum,
    mul_left_comm (p:ℂ)⁻¹ ε] at raw
  let V := (p:ℂ)⁻¹ * ∑ j ∈ range p, f ((z+j)/p)
  have eq : ε * V = (p:ℂ)^n * (-f z) := by
    have hraw : ((p:ℂ)^n)⁻¹ * (ε*V) = -f z := eq_neg_of_add_eq_zero_right raw
    rw [← hraw,mul_inv_cancel_left₀ (pow_ne_zero n h)]
  rw [zero_mul,add_zero]
  calc
    V = ε * (ε * V) := by rw [← mul_assoc,← pow_two,sq,one_mul]
    _ = _ := by rw [eq]; ring

local notation "atkin" => (fun (N n : ℕ) (f : Forms) (ε : ℕ → ℤˣ) =>
  ∀ p : ℕ, p.Prime → p ∣ N → ∀ b d : ℤ, (p:ℤ)*d-((N/p:ℕ):ℤ)*b = 1 →
    ∀ z : ℂ, 0 < z.im →
      let J := (p:ℂ)*(N/p:ℕ)*z + (p:ℂ)*d
      0 < (((p:ℂ)*z+b)/J).im ∧ harmonicAtkinOp p (N/p) (n+1) b d (harmonicUpperExtension f) z =
        (ε p:ℂ) * harmonicUpperExtension f z)

theorem harmonic_joint_trace_iff {N n : ℕ} (hN : Squarefree N) (f : Forms)
    (ε : ℕ → ℤˣ) (act : atkin N n f ε) :
    harmonicJointTrace N n f ↔ ∀ p : ℕ, p.Prime → p ∣ N →
      harmonicTranslateLaw (harmonicUpperExtension f) p 0 (-(ε p:ℂ)*(p:ℂ)^(n+1)) := by
  have sq (p) : (ε p:ℂ)^2 = 1 := by
    rcases Int.units_eq_one_or (ε p) with h|h <;> rw [h] <;> norm_num
  constructor
  · intro trace p hp dv
    obtain ⟨b,d,bez,_⟩ := harmonic_atkin_matrix N p hN hp dv
    exact harmonic_trace_recovers_u p (N/p) (n+1) hp b d _ _ (sq p)
      (fun z hz => (act p hp dv b d bez z hz).2)
      (fun z hz => (trace p hp dv b d bez z hz).1)
  intro u p hp dv b d bez
  exact harmonic_trace_test p (N/p) (n+1) hp b d _ _ (sq p) (act p hp dv b d bez) (u p hp dv)

def harmonicTraceEigenform (N n : ℕ) (f : Forms) (a l : ℕ → ℂ) (ε : ℕ → ℤˣ) : Prop :=
  harmonicNormalizedCusp N (2*(n+2)) f a ∧
  harmonicEulerRow a (harmonicPrimeClassical N (n+1) l (fun p => (ε p:ℂ)))
    (harmonicSecondClassical N (n+1)) ∧
  atkin N n f ε ∧ harmonicJointTrace N n f ∧
  ∀ p : ℕ, p.Prime →
    (¬p ∣ N → harmonicTranslateLaw (harmonicUpperExtension f) p ((p:ℂ)^(2*(n+1)+1))
      ((p:ℂ)^(n+1)*(Real.sqrt p:ℂ)*l p)) ∧
    (p ∣ N → harmonicTranslateLaw (harmonicUpperExtension f) p 0 (-(ε p:ℂ)*(p:ℂ)^(n+1)))

theorem harmonic_joint_trace_image {ι : Type} (N : ℕ) (hN : Squarefree N)
    (s : ℕ → Finset ι) (forms : ℕ → Finset Forms) (e : ∀ n, ↥(s n) ≃ ↥(forms n))
    (a : ℕ → Forms → ℕ → ℂ) (ε : ℕ → Forms → ℕ → ℤˣ)
    (l : ι → ℕ → ℂ) (sign : ι → ℕ → ℤˣ)
    (act : ∀ n, ∀ f ∈ forms n, atkin N n f (ε n f))
    (cusp : ∀ n, ∀ f ∈ forms n, harmonicNormalizedCusp N (2*(n+2)) f (a n f))
    (data : ∀ n (i : s n),
      ε n (e n i).val = sign i.val ∧
      harmonicEulerRow (a n (e n i).val)
        (harmonicPrimeClassical N (n+1) (l i.val) (fun p => (sign i.val p:ℂ)))
        (harmonicSecondClassical N (n+1))) :
    ∀ n, ∀ f ∈ forms n,
      ∃ i : s n, (e n i).val = f ∧ ε n f = sign i.val ∧
        harmonicTraceEigenform N n f (a n f) (l i.val) (ε n f) := by
  intro n f hf
  obtain ⟨i,hi⟩ := (e n).surjective ⟨f,hf⟩
  obtain ⟨sg,row⟩ := data n i
  rw [hi] at sg row
  change ε n f = sign i.val at sg
  rw [← sg] at row
  have normalized := cusp n f hf
  have hecke := harmonic_observable_hecke (f:=f) (N:=N) (n:=n+1)
    (l:=l i.val) (s:=fun p => (ε n f p:ℂ)) ⟨a n f,row,normalized.2.2.1⟩
  refine ⟨i,congrArg Subtype.val hi,sg,normalized,row,act n f hf,?_,hecke⟩
  exact (harmonic_joint_trace_iff hN f (ε n f) (act n f hf)).mpr
    (fun p hp => (hecke p hp).2)

end QuadraticTwists.Hilbert.Hecke
