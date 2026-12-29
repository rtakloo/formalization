import HilbertHarmonicTraceKernel
import HilbertHarmonicPacketForms

/-! §22, line 5093. The two Petersson kernels exclude decompositions through
the two degeneracy maps from the same lower level, with arbitrary scaling. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
open scoped Classical ComplexConjugate
attribute [local instance] harmonicGammaMeas harmonic_gamma_countable harmonic_gamma_singleton
  harmonic_gamma_action harmonic_area_invariant
local notation "Forms" => ({z : ℂ // 0 < Complex.im z} → ℂ)
local notation "extU" => harmonicUpperExtension
set_option maxHeartbeats 2400000

/-- A member of the canonical newspace in the sum of the two old images vanishes.
The second argument of the Petersson pairing is conjugate-linear. -/
theorem harmonic_old_pair_vanish {N n : ℕ} {f : Forms} (hN : Squarefree N)
    (hf : f ∈ harmonicCanonicalNew N hN n) (p : ℕ) (hp : p.Prime) (dv : p ∣ N)
    (c : ℂ) (cn : c ≠ 0) (d : ℂ) (g h : Forms)
    (hg : g ∈ harmonicCuspSubspace (N/p) n) (hh : h ∈ harmonicCuspSubspace (N/p) n)
    (decomp : ∀ u : {z : ℂ // 0 < z.im}, c * f u = g u + d * extU h ((p:ℂ)*u.val)) :
    f = 0 := by
  simp only [harmonicCanonicalNew,harmonicPeterssonNew,Submodule.mem_inf,Submodule.mem_iInf] at hf
  have first := (hf.2 p hp dv ⟨g,hg⟩).1
  have second := (hf.2 p hp dv ⟨h,hh⟩).2
  let ν := harmonicHyperbolicArea.restrict (harmonicLevelDomain N hN)
  let F := harmonicPetersson (n+1) (extU f) (extU f)
  let G := harmonicPetersson (n+1) (extU f) (extU g)
  let H := harmonicPetersson (n+1) (extU f) (fun z => extU h ((p:ℂ)*z))
  have ig : Integrable G ν := first.1
  have ih : Integrable H ν := second.1
  have zg : (∫ z, G z ∂ν) = 0 := first.2
  have zh : (∫ z, H z ∂ν) = 0 := second.2
  have nc : conj c ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr cn
  have eq : F = fun z => (conj c)⁻¹ * (G z + conj d * H z) := by
    funext z
    apply mul_left_cancel₀ nc
    rw [mul_inv_cancel_left₀ nc]
    by_cases hz : 0 < z.im
    · have e : c * extU f z = extU g z + d * extU h ((p:ℂ)*z) := by
        rw [show extU f z = f ⟨z,hz⟩ from dif_pos hz,
          show extU g z = g ⟨z,hz⟩ from dif_pos hz]
        exact decomp ⟨z,hz⟩
      let k := (z.im:ℂ)^(2*(n+1+1)) * extU f z
      change conj c * (k * conj (extU f z)) =
        k * conj (extU g z) + conj d * (k * conj (extU h ((p:ℂ)*z)))
      rw [← mul_assoc,mul_comm (conj c) k,mul_assoc,← map_mul,e,map_add,map_mul]
      ring
    have outside : extU f z = 0 := dif_neg hz
    simp only [F,G,H,harmonicPetersson,outside,mul_zero,zero_mul,add_zero]
  have int : Integrable F ν := by
    rw [eq]
    exact (ig.add (ih.const_mul (conj d))).const_mul _
  have vanish : (∫ z, F z ∂ν) = 0 := by
    rw [eq,integral_const_mul,integral_add ig (ih.const_mul (conj d)),
      integral_const_mul,zg,zh,mul_zero,add_zero,mul_zero]
  exact harmonic_petersson_definite hf.1 (harmonicLevelDomain N hN)
    (harmonic_level_domain N hN) int vanish

/-- A normalized classical newform admits no scaled sum of the two degeneracies,
including the dilation factor p^(n+2) coming from the upper axis. -/
theorem harmonic_no_old_pair {N n : ℕ} {f : Forms} {b : ℕ → ℂ} (hN : Squarefree N)
    (hf : harmonicClassicalNew N n (harmonicCanonicalNew N hN n) f b)
    (p : ℕ) (hp : p.Prime) (dv : p ∣ N) (c : ℂ) (cn : c ≠ 0) (d : ℂ) (g h : Forms)
    (hg : g ∈ harmonicCuspSubspace (N/p) n) (hh : h ∈ harmonicCuspSubspace (N/p) n) :
    ¬ ∀ u : {z : ℂ // 0 < z.im}, c * f u = g u + d * extU h ((p:ℂ)*u.val) := by
  intro decomp
  have van := harmonic_old_pair_vanish hN hf.1 p hp dv c cn d g h hg hh decomp
  have zero : ∀ u : {z : ℂ // 0 < z.im}, HasSum (fun j : ℕ => (0:ℂ) *
      Complex.exp (2*Real.pi*Complex.I*((j:ℂ)+1)*u.val)) (f u) := by
    intro u
    simp only [zero_mul,van,Pi.zero_apply]
    exact hasSum_zero
  have bad := harmonic_packet_unique b (fun _ => 0) f hf.2.1.2.2.1 zero 1 one_pos
  rw [hf.2.1.2.1] at bad
  exact one_ne_zero bad

end QuadraticTwists.Hilbert.Hecke
