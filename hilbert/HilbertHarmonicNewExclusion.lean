import HilbertHarmonicNoOldPair
import HilbertHarmonicLowerAxes
import HilbertHarmonicOldProjection
import HilbertHarmonicOldDetection

/-! §22, v1 line 5092. A classical newform excludes unit invariants at every
prime of its squarefree level in the same irreducible summand as its lift.
The projection and detection arguments use the actual level and Haar family. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar finitePGLHaar_isHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 6000

variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure] (n : ℕ)
local notation "P" => FinitePlace ℚ
local notation "U" => {z : ℂ // 0 < Complex.im z}
local notation "k" => (fun _ : InfinitePlace ℚ => 2*(n+1)+1)
local notation "V" => harmonicFiniteSmooth ν k
local notation "Axis" => (fun t : V => harmonicUpperAxis (n+1) (harmonicRealization ν k t))
local notation "R" => traceRight (finitePGLHaar ℚ) ν

/-- Pass a sum in the ambient Hilbert space to an identity at every upper point. -/
theorem harmonic_upper_axis_sum (z x y : V) (u : FinitePGL ℚ)
    (sum : z.val = x.val + R (u,1) y.val) :
    let t : V := ⟨R (u,1) y.val,harmonic_finite_translate ν k u y⟩
    ∀ w : ℂ, Axis z w = Axis x w + Axis t w := by
  intro t w
  have e : z = x + t := Subtype.ext sum
  simp only [e,map_add,harmonicUpperAxis,ContinuousMap.add_apply,mul_add]

variable (I : Ideal (𝓞 ℚ))
local notation "V₀" => KLFixed ν (harmonicArchSpace ν k) I

/-- At a prime dividing the squarefree level, a spherical vector in the
lift's block would express the newform as a sum of two lower-level images. -/
theorem harmonic_new_exclusion (Q : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) ν)))
    (N : ℕ) (hN : Squarefree N)
    (f : U → ℂ) (b : ℕ → ℂ) (hf : harmonicClassicalNew N n (harmonicCanonicalNew N hN n) f b)
    (ne : I ≠ 0) (lev : ∀ w : P, localExponent I w = N.factorization (harmonicRatNorm w))
    (dim : FiniteDimensional ℂ (V₀))
    (red : harmonicReducing ν Q)
    (irr : ∀ Y, Y ≤ Q → Y ≠ ⊥ → harmonicReducing ν Y → Y = Q)
    (L : ∀ w : P, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 ℚ)) w))
    (D : ∀ w, MixedFamily w (L w)) (σ : ∀ w, (L w).D.Ω)
    (slice : ∀ w, harmonicHasSlice w (L w) (finitePGLHaar ℚ) ν Q (σ w))
    (z : V) (fixed : z.val ∈ V₀) (mem : z.val ∈ Q)
    (c : ℂ) (cn : c ≠ 0) (upper : ∀ u : U, Axis z u.val = c * f u) :
    ∀ w : P, harmonicRatNorm w ∣ N →
      ¬ ∃ y ∈ ((V₀) ⊓ Q) ⊓ harmonicUnitSpace w ν, y ≠ 0 := by
  intro w dv
  rintro ⟨u,hu,un⟩
  have hc := harmonic_slice_unramified w ν (L w) (D w) (σ w) Q red irr (slice w)
    ⟨u,hu.1.2,hu.2,un⟩
  let p := harmonicRatNorm w
  have hp : p.Prime := harmonic_rat_prime w
  have one : localExponent I w = 1 :=
    (lev w).trans (Nat.factorization_eq_one_of_squarefree hN hp dv)
  let a := (p:fieldAt w)⁻¹
  have hn : ‖a‖ = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)^1 := by
    change ‖(harmonicRatNorm w : fieldAt w)⁻¹‖ = (harmonicRatNorm w : ℝ)^1
    rw [norm_inv,harmonic_local_generator,inv_inv,pow_one]
  have ha : a ≠ 0 := by
    rw [← norm_ne_zero_iff,hn,pow_one]
    change (p : ℝ) ≠ 0
    exact_mod_cast hp.ne_zero
  letI : FiniteDimensional ℂ (V₀) := dim
  obtain ⟨x,hx,y,hy,δ,hδ,decomp,h₀,h₁⟩ :=
    harmonic_old_projection w ν k I Q red one a ha hn z.val ⟨fixed,mem⟩
  have zero := harmonic_old_detection w ν I (L w) (D w) (σ w) Q (harmonicArchSpace ν k)
    red irr (slice w) one hc a ha hn δ hδ h₀ h₁
  rw [zero,add_zero] at decomp
  let X : V := ⟨x,harmonic_level_incl ν k I ne hx.1.1⟩
  let Y : V := ⟨y,harmonic_level_incl ν k I ne hy.1.1⟩
  have wp : harmonicRatPlace p = w := harmonic_rat_inverse w
  have lo (t : V) (ht : t.val ∈ ((V₀) ⊓ Q) ⊓ harmonicUnitSpace w ν) :
      (fun r : U => Axis t r.val) ∈ harmonicCuspSubspace (N/p) n :=
    harmonic_lower_axis ν n N p hN.ne_zero hp dv I lev t ht.1.1 (by rw [wp]; exact ht.2)
  let g := fun r : U => Axis X r.val
  let h := fun r : U => Axis Y r.val
  apply harmonic_no_old_pair hN hf p hp dv c cn ((p:ℂ)^(n+2)) g h (lo X hx) (lo Y hy)
  let d := ttFiniteInsert (harmonicRatPlace p) (harmonicGoodAt (harmonicRatPlace p) 0
    (p:ℚ)⁻¹ (inv_ne_zero (by exact_mod_cast hp.ne_zero)))
  have sum : z.val = X.val + R (d,1) Y.val := by
    unfold d
    rw [wp,← harmonic_lower_shift w p hp ha]
    exact decomp
  let t : V := ⟨R (d,1) Y.val,harmonic_finite_translate ν k d Y⟩
  have mul (r : U) : Axis t r.val = (p:ℂ)^(n+2) * Axis Y ((p:ℂ)*r.val) :=
    harmonic_dilated_axis ν n p hp I Y hy.1.1 r
  intro r
  have im : 0 < ((p:ℂ)*r.val).im := by
    simp only [Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,add_zero]
    exact mul_pos (by exact_mod_cast hp.pos) r.property
  have ext : harmonicUpperExtension h ((p:ℂ)*r.val) = Axis Y ((p:ℂ)*r.val) := by
    unfold harmonicUpperExtension
    exact dif_pos im
  rw [← upper r,harmonic_upper_axis_sum ν n z X Y d sum r.val,ext]
  exact congrArg (fun q => g r + q) (mul r)

end QuadraticTwists.Hilbert.Hecke
