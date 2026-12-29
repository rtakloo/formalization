import HilbertHarmonicJointTrace
import HilbertHarmonicPeterssonTrace
import HilbertHarmonicAdelizationCoverage

/-! §22, 5090–5092. The Petersson new subspace on upper half-plane functions. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
local notation "Forms" => ({z : ℂ // 0 < Complex.im z} → ℂ)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℤ
local notation "extU" => harmonicUpperExtension
set_option maxHeartbeats 3000000

def harmonicCuspSubspace (N n : ℕ) : Submodule ℂ Forms where
  carrier := { f | DifferentiableOn ℂ (extU f) {z : ℂ | 0 < z.im} ∧
    harmonicLowerLaw N (n+1) (extU f) ∧
    ∀ A : Mat, A.det = 1 → Tendsto
      (fun z => extU f (harmonicMobius A z) / ((A 1 0:ℂ)*z + A 1 1)^(2*(n+2)))
      (comap Complex.im atTop) (𝓝 0) }
  zero_mem' := by
    have eq : extU 0 = fun _ => 0 := by funext z; simp [harmonicUpperExtension]
    simp [eq,harmonicLowerLaw,differentiableOn_const,tendsto_const_nhds]
  add_mem' := by
    rintro f g ⟨hf,lf,zf⟩ ⟨hg,lg,zg⟩
    have eq : extU (f+g) = fun z => extU f z + extU g z := by
      funext z
      unfold harmonicUpperExtension
      split <;> simp
    refine ⟨by rw [eq]; exact hf.add hg,?_,?_⟩
    · intro A det dv z hz
      rw [eq]
      simp only [lf A det dv z hz,lg A det dv z hz,mul_add]
    intro A det
    simpa only [eq,add_div,add_zero] using (zf A det).add (zg A det)
  smul_mem' := by
    rintro c f ⟨hf,lf,zf⟩
    have eq : extU (c • f) = fun z => c * extU f z := by
      funext z
      unfold harmonicUpperExtension
      split <;> simp
    refine ⟨by rw [eq]; exact hf.const_mul c,?_,?_⟩
    · intro A det dv z hz
      rw [eq]
      simp only [lf A det dv z hz]
      ring
    intro A det
    simpa only [eq,mul_div_assoc,mul_zero] using (zf A det).const_mul c

theorem harmonic_normalized_subspace {N n : ℕ} {f : Forms} {a : ℕ → ℂ}
    (cusp : harmonicNormalizedCusp N (2*(n+2)) f a) : f ∈ harmonicCuspSubspace N n := by
  refine ⟨cusp.1,?_,?_⟩
  · intro A det dv z hz
    obtain ⟨hw,eq⟩ := (cusp.2.2.2 _ _ _ _ (Matrix.det_fin_two A ▸ det)).1 dv ⟨z,hz⟩
    rw [harmonicMobius,harmonicUpperExtension,harmonicUpperExtension,dif_pos hw,dif_pos hz]
    exact eq
  intro A det
  rw [Matrix.det_fin_two] at det
  exact (cusp.2.2.2 _ _ _ _ det).2.2

/-- A vanishing integral is tested only on the integrable domain. -/
def harmonicPeterssonKernel (n : ℕ) (ν : Measure ℂ) (g : ℂ → ℂ) : Submodule ℂ Forms where
  carrier := { f | Integrable (harmonicPetersson (n+1) (extU f) g) ν ∧
    (∫ z, harmonicPetersson (n+1) (extU f) g z ∂ν) = 0 }
  zero_mem' := by
    have h : harmonicPetersson (n+1) (extU 0) g = fun _ => 0 := by
      funext z; simp [harmonicPetersson,harmonicUpperExtension]
    exact ⟨by rw [h]; exact integrable_zero _ _ _,by simp [h]⟩
  add_mem' := by
    rintro f h ⟨hf,zf⟩ ⟨hh,zh⟩
    have eq : harmonicPetersson (n+1) (extU (f+h)) g =
        harmonicPetersson (n+1) (extU f) g + harmonicPetersson (n+1) (extU h) g := by
      funext z
      simp only [harmonicPetersson,harmonicUpperExtension,Pi.add_apply]
      split <;> ring
    refine ⟨by rw [eq]; exact hf.add hh,?_⟩
    rw [eq,integral_add' hf hh,zf,zh,add_zero]
  smul_mem' := by
    rintro c f ⟨hf,zf⟩
    have eq : harmonicPetersson (n+1) (extU (c • f)) g =
        fun z => c * harmonicPetersson (n+1) (extU f) g z := by
      funext z
      simp only [harmonicPetersson,harmonicUpperExtension,Pi.smul_apply,smul_eq_mul]
      split <;> ring
    refine ⟨by rw [eq]; exact hf.const_mul c,?_⟩
    rw [eq,integral_const_mul,zf,mul_zero]

def harmonicPeterssonNew (N n : ℕ) (ν : Measure ℂ) : Submodule ℂ Forms :=
  harmonicCuspSubspace N n ⊓
    ⨅ p : ℕ, ⨅ (_ : p.Prime), ⨅ (_ : p ∣ N), ⨅ g : harmonicCuspSubspace (N/p) n,
      harmonicPeterssonKernel n ν (extU g.val) ⊓
      harmonicPeterssonKernel n ν (fun z => extU g.val (p*z))

/-- The action on the upper half-plane is exactly the image of the
level matrices. The action outside the upper half-plane is trivial. -/
def harmonicEffectiveLevel (Γ : Type) [Group Γ] [MulAction Γ ℂ] (N : ℕ) : Prop :=
  FaithfulSMul Γ ℂ ∧
  (∀ γ : Γ, ∃ A : Mat, A.det = 1 ∧ (N:ℤ) ∣ A 1 0 ∧
    ∀ z : ℂ, γ • z = if 0 < z.im then harmonicMobius A z else z) ∧
  ∀ A : Mat, A.det = 1 → (N:ℤ) ∣ A 1 0 →
    ∃ γ : Γ, ∀ z : ℂ, γ • z = if 0 < z.im then harmonicMobius A z else z

variable (Γ : Type) [Group Γ] [Countable Γ] [MeasurableSpace Γ]
    [MulAction Γ ℂ] [MeasurableSMul Γ ℂ] (μ : Measure ℂ) [SMulInvariantMeasure Γ ℂ μ]

theorem harmonic_old_domains (p m n : ℕ) (hp : p.Prime) (eff : harmonicEffectiveLevel Γ (p*m))
    (S T : Set ℂ) (hs : IsFundamentalDomain Γ S μ) (ht : IsFundamentalDomain Γ T μ)
    (f g : ℂ → ℂ) (hf : harmonicLowerLaw (p*m) n f) (hg : harmonicLowerLaw m n g)
    (u : ℂ → ℂ) (hu : u = g ∨ u = fun z => g (p*z)) :
    (IntegrableOn (harmonicPetersson n f u) S μ ↔ IntegrableOn (harmonicPetersson n f u) T μ) ∧
    (∫ z in S, harmonicPetersson n f u z ∂μ) = ∫ z in T, harmonicPetersson n f u z ∂μ := by
  suffices inv : ∀ γ : Γ, ∀ z : ℂ, harmonicPetersson n f u (γ • z) =
      harmonicPetersson n f u z from ⟨hs.integrableOn_iff ht inv,hs.setIntegral_eq ht inv⟩
  intro γ z
  obtain ⟨A,det,dv,act⟩ := eff.2.1 γ
  rw [act]
  split
  case isFalse => rfl
  case isTrue hz =>
    rcases hu with rfl|rfl
    · have ne : (A 1 0:ℂ)*z+A 1 1 ≠ 0 := by
        intro h
        have hi := congrArg Complex.im h
        have hr := congrArg Complex.re h
        simp [hz.ne'] at hi
        simp [hi] at hr
        simp [Matrix.det_fin_two,hi,hr] at det
      have small : (m:ℤ) ∣ A 1 0 :=
        dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_left _ _) dv
      rw [harmonic_petersson_change n A det z f _ (hg A det small z hz),hf A det dv z hz,
        mul_div_cancel_left₀ _ (pow_ne_zero _ ne)]
      rfl
    · exact harmonic_raised_invariant p m n hp f g hf hg A det dv z hz

def harmonicPrimeTiling (p m : ℕ) : Prop :=
  ∃ (b d : ℤ) (S T : Set ℂ) (low : Measure ℂ),
    (p:ℤ)*d-(m:ℤ)*b = 1 ∧
    IsFundamentalDomain Γ S μ ∧ IsFundamentalDomain Γ T μ ∧
    (∀ᵐ z ∂low, 0 < z.im) ∧ (∀ᵐ z ∂μ.restrict S, 0 < z.im) ∧
    μ.restrict S = Measure.sum (fun i => low.map (harmonicMobius (harmonicTraceRep p m b d i))) ∧
    (μ.restrict S).map (harmonicAtkinPoint p m b d) = μ.restrict T

theorem harmonic_trace_classical_new (N n : ℕ) (eff : harmonicEffectiveLevel Γ N)
    (S : Set ℂ) (hs : IsFundamentalDomain Γ S μ)
    (tiles : ∀ p : ℕ, p.Prime → p ∣ N → harmonicPrimeTiling Γ μ p (N/p))
    (f : Forms) (a l : ℕ → ℂ) (ε : ℕ → ℤˣ)
    (eigen : harmonicTraceEigenform N n f a l ε)
    (int : ∀ p : ℕ, p.Prime → p ∣ N → ∀ g : harmonicCuspSubspace (N/p) n,
      IntegrableOn (harmonicPetersson (n+1) (extU f) (extU g.val)) S μ ∧
      IntegrableOn (harmonicPetersson (n+1) (extU f) (fun z => extU g.val (p*z))) S μ) :
    harmonicClassicalNew N n (harmonicPeterssonNew N n (μ.restrict S)) f a := by
  refine harmonic_new_of_euler ?_ eigen.1 eigen.2.1
  have hf := harmonic_normalized_subspace eigen.1
  simp only [harmonicPeterssonNew,Submodule.mem_inf,Submodule.mem_iInf]
  refine ⟨hf,?_⟩
  intro p hp dv g
  let m := N/p
  have prod : p*m = N := Nat.mul_div_cancel' dv
  have level : harmonicLowerLaw (p*m) (n+1) (extU f) := by
    rw [prod]
    exact hf.2.1
  have lower : harmonicLowerLaw m (n+1) (extU g.val) := g.property.2.1
  have effective : harmonicEffectiveLevel Γ (p*m) := by rwa [prod]
  obtain ⟨b,d,U,T,low,bez,hu,ht,pos,upper,tile,move⟩ := tiles p hp dv
  obtain ⟨hi,hj⟩ := int p hp dv g
  have dom := harmonic_old_domains Γ μ p m (n+1) hp effective S U hs hu _ _ level lower
  have first := dom _ (Or.inl rfl)
  have second := dom _ (Or.inr rfl)
  have action (γ : Γ) (z : ℂ) : γ • z = z ∨ (0 < z.im ∧ ∃ A : Mat,
      A.det = 1 ∧ ((p*m:ℕ):ℤ) ∣ A 1 0 ∧ γ • z = harmonicMobius A z) := by
    obtain ⟨A,det,dvd,act⟩ := effective.2.1 γ
    by_cases hz : 0 < z.im
    · exact Or.inr ⟨hz,A,det,dvd,(act z).trans (if_pos hz)⟩
    exact Or.inl ((act z).trans (if_neg hz))
  have van := harmonic_trace_orthogonal p m (n+1) hp b d bez _ _ lower
    (eigen.2.2.2.1 p hp dv b d bez) Γ μ U T hu ht low pos upper tile move
    (first.1.mp hi) (second.1.mp hj) level action
  exact ⟨⟨hi,first.2.trans van.1⟩,⟨hj,second.2.trans van.2⟩⟩

end QuadraticTwists.Hilbert.Hecke
