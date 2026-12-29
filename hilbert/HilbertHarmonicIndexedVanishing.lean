import HilbertHarmonicIndexedTwist
import HilbertAdjointSignVanishing
import HilbertAdjointPatternCounts
import HilbertAdjointKronecker

/-! §§22 and 30, lines 5052–5055 and 7036–7046.
Use the self-dual standard functional equation of the image summand,
with its own conductor and Fricke signs at all finite places. Recover
the prescribed sign on the selected packet before passing back to the
original family. In the rational case split off exactly the primes
dividing the discriminant, including the overlap with the level. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset
open scoped Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 500000

section General
variable {P V ι : Type} [Fintype V]

/-- Absolute conductor of the degree-two standard completion, with
Δ the field discriminant and q the residue cardinality. -/
def harmonicStandardConductor (Δ : ℝ) (q : P → ℕ) (b : P → LocalLabel) :=
  Δ^2 * ∏' v, (q v : ℝ) ^ (b v).1

def harmonicStandardRoot (k : V → ℕ) (b : P → LocalLabel) :=
  (∏ j, Complex.I ^ k j) * ∏' v, (labelSign (b v).2 : ℂ)

/-- Standard global input for a holomorphic self-dual representation
of PGL₂ in the unitary normalization. This does not involve a prescribed
packet or a sign hypothesis. -/
def harmonicStandardFE (Δ : ℝ) (q : P → ℕ) (k : V → ℕ)
    (b : P → LocalLabel) (L : ℂ → ℂ) : Prop :=
  let N := harmonicStandardConductor Δ q b
  let Λ := fun z : ℂ =>
    (N:ℂ)^(z/2) * (∏ j, Complex.Gammaℂ (z + ((k j:ℂ) - 1)/2)) * L z
  ∀ z : ℂ, z.re = 1/2 → Λ z = harmonicStandardRoot k b * Λ (1-z)

variable (E : Finset P) (l : P → ℕ) (η : P → Bool) (ε : P → Option Bool)
    (d : P → Option ℕ) (adm : ℕ → ι → Prop) (L T : P → ι → LocalLabel)
    (A Z : ι → ℂ → ℂ) (tw : ι → ι) (s ρ Ω : ℕ → Finset ι)
    (Δ : ℝ) (q : P → ℕ) (k : ℕ → V → ℕ)

/-- Spherical labels contribute one even if the indexing set of
finite places is infinite. The prescribed sign is the first coordinate
of the local pair, while the prescribed original conductor is the second. -/
theorem harmonic_indexed_root (hΔ : Δ ≠ 0) (hq : ∀ v, 0 < q v)
    (m : ℕ) (i : ι) (ha : ∀ v, admissibleLabel (L v i))
    (hi : harmonicSelected E l η ε d adm L T m i) :
    let b := fun v => L v i
    0 < harmonicStandardConductor Δ q b ∧
    harmonicStandardRoot (k m) b =
      (∏ j, Complex.I ^ k m j) * ∏ v ∈ E, (labelSign (η v):ℂ) := by
  intro b
  have ho (v) (hv : v ∉ E) : (b v).1 = 0 := by
    simpa only [harmonicJointRule,if_neg hv] using hi.2 v
  have hs (v) (hv : v ∈ E) : (b v).2 = η v := by
    have h := hi.2 v
    rw [harmonicJointRule,if_pos hv] at h
    exact h.2.1
  constructor
  · unfold harmonicStandardConductor
    rw [tprod_eq_prod (s:=E) (fun v hv => by rw [ho v hv,pow_zero])]
    exact mul_pos (sq_pos_of_ne_zero hΔ)
      (prod_pos fun v _ => pow_pos (by exact_mod_cast hq v) _)
  unfold harmonicStandardRoot
  have unit (v) (hv : v ∉ E) : (labelSign (b v).2 : ℂ) = 1 := by
    have e : (b v).2 = true := ha v (ho v hv)
    simp [e,labelSign]
  rw [tprod_eq_prod unit]
  exact congrArg (_ * ·) (prod_congr rfl fun v hv => by rw [hs v hv])

/-- The ordinary functional equation is needed only on the image.
Sign, conductor and completion data for the original twist are not
additional hypotheses. -/
theorem harmonic_indexed_vanishing
    (pkt : harmonicIndexedPacket E l η ε d adm L T A Z tw s ρ Ω)
    (hΔ : Δ ≠ 0) (hq : ∀ v, 0 < q v) (m : ℕ) (hk : ∀ j, 1 ≤ k m j)
    (ha : ∀ i, adm m i → ∀ v, admissibleLabel (L v i))
    (fe : ∀ i, adm m i → harmonicStandardFE Δ q (k m) (fun v => L v i) (Z i))
    (neg : (∏ j, Complex.I ^ k m j) * ∏ v ∈ E, (labelSign (η v):ℂ) = -1) :
    (∀ i ∈ Ω m, Z i (1/2) = 0) ∧
    (∀ i ∈ ρ m, A i (1/2) = 0) ∧
    (∀ t : ℝ, 0 ≤ t → ((ρ m).filter fun i => t < ‖A i (1/2)‖) = ∅) ∧
    ∀ K h, harmonicFullEvent K h ρ (fun _ i => A i (1/2)) m = ∅ := by
  have vanish (i) (hi : i ∈ Ω m) : Z i (1/2) = 0 := by
    have h := (pkt.2.1 m i).mp hi
    obtain ⟨hn,he⟩ := harmonic_indexed_root E l η ε d adm L T Δ q k hΔ hq m i (ha i h.1) h
    exact central_sign_vanishing (k m) hk _ hn (Z i) _ (he.trans neg) (fe i h.1)
  have zero (i) (hi : i ∈ ρ m) : A i (1/2) = 0 := by
    rw [← pkt.2.2.2.1 m i hi]
    exact vanish _ ((pkt.2.2.1 m i).mp hi)
  have empty (t : ℝ) (ht : 0 ≤ t) :
      ((ρ m).filter fun i => t < ‖A i (1/2)‖) = ∅ := by
    by_contra h
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
    obtain ⟨h,hh⟩ := mem_filter.mp hi
    rw [zero i h,norm_zero] at hh
    exact (not_lt.mpr ht) hh
  exact ⟨vanish,zero,empty,fun K h => empty (centralThreshold (K m) (h m))
    (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))⟩

/-- Select the prescription of a particular member of the full
level. This also covers partially specified and overlapping patterns. -/
theorem harmonic_member_vanishing
    (packets : ∀ e : P → Bool, ∃ r o, harmonicIndexedPacket E l e (fun _ => none)
      (fun _ => none) adm L T A Z tw s r o)
    (hΔ : Δ ≠ 0) (hq : ∀ v, 0 < q v) (m : ℕ) (hk : ∀ j, 1 ≤ k m j)
    (ha : ∀ i, adm m i → ∀ v, admissibleLabel (L v i))
    (fe : ∀ i, adm m i → harmonicStandardFE Δ q (k m) (fun v => L v i) (Z i))
    (i : ι) (hi : adm m i) (hl : ∀ v, (L v i).1 = l v)
    (neg : (∏ j, Complex.I ^ k m j) * ∏ v ∈ E, (labelSign (T v i).2:ℂ) = -1) :
    A i (1/2) = 0 := by
  obtain ⟨r,o,hp⟩ := packets (fun v => (T v i).2)
  have mem : i ∈ r m := (hp.1 m i).mpr ⟨hi,hl,fun _ _ => by simp [harmonicPrescribe]⟩
  exact (harmonic_indexed_vanishing E l _ _ _ adm L T A Z tw s r o Δ q k hp hΔ hq m hk
    ha fe neg).2.1 i mem

end General

section Rational
variable (N : ℕ) (D : ℤ)
local notation "S" => patternPrimes N D
local notation "B" => D.natAbs.primeFactors

/-- Multiplication on the positive denominator N₀, including N₀=1. -/
theorem harmonic_pattern_kronecker (hD : rationalFundamental D) :
    rationalKronecker D (∏ p ∈ S, p) = ∏ p ∈ S, rationalKronecker D p := by
  have hp (p) (h : p ∈ S) : 0 < p :=
    (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).pos
  rw [rational_kronecker_product hD (prod_pos hp)]
  have h (p) (h : p ∈ S) := rational_kronecker_product hD (hp p h)
  rw [prod_congr rfl h,prod_comm]
  refine prod_congr rfl ?_
  intro v hv
  have aux (t : Finset ℕ) :
      rationalUnitChar D v ((∏ p ∈ t, p : ℕ):ℤ) =
        ∏ p ∈ t, rationalUnitChar D v p := by
    induction t using Finset.induction_on with
    | empty =>
      obtain ⟨χ,_,_,he⟩ := rational_unit_realized D (Nat.prime_of_mem_primeFactors hv)
      have e := he 1
      rw [Int.cast_one,map_one] at e
      rw [prod_empty,prod_empty,Nat.cast_one]
      exact_mod_cast e.symm
    | @insert p t ht ih =>
      rw [prod_insert ht,prod_insert ht,Nat.cast_mul,rational_unit_mul,ih]
  exact aux S

/-- At a ramified place the unramified parts of the two inducing
parameters and the uniformizer factor of the quadratic character all
cancel. The surviving normalized Gauss square includes residue
characteristic two. -/
theorem harmonic_pattern_product (hD : rationalFundamental D)
    (η : ℕ → ℤˣ) (b : ℕ → ℂ)
    (ram : ∀ p ∈ B, ∃ (z δ : ℂ) (ψ : AddChar (ZMod (rationalModulus D p)) ℂ),
      (p ∉ N.primeFactors → z ≠ 0) ∧ δ^2 = 1 ∧ ψ.IsPrimitive ∧
      b p = rationalPairedFactor N D p (η p) z
        (δ ^ rationalExponent D p * rationalGauss (rationalModulus D p) (rationalUnitChar D p) ψ))
    (unram : ∀ p ∈ S, b p = (rationalKronecker D p:ℂ) * ((η p:ℤ):ℂ)) :
    (∏ p ∈ B ∪ S, b p) =
      ((Int.sign D * rationalKronecker D (∏ p ∈ S, p) : ℤ):ℂ) *
        ∏ p ∈ S, ((η p:ℤ):ℂ) := by
  have hd : Disjoint B S := by
    apply Finset.disjoint_left.mpr
    intro p hp h
    exact (mem_filter.mp h).2 (by
      have hd := Int.natAbs_dvd_natAbs.mp
        (show (p:ℤ).natAbs ∣ D.natAbs by simpa using Nat.dvd_of_mem_primeFactors hp)
      exact hd)
  have eq (p) (hp : p ∈ B) : b p = (rationalUnitChar D p (-1):ℂ) := by
    obtain ⟨z,δ,ψ,hz,hδ,hψ,he⟩ := ram p hp
    have prime := Nat.prime_of_mem_primeFactors hp
    have hq : rationalModulus D p ≠ 0 := by
      rw [rational_modulus_pow]
      exact pow_ne_zero _ prime.ne_zero
    rw [he,rational_pair_cancel N D prime _ _ _ hz,mul_pow,← pow_mul,
      mul_comm (rationalExponent D p),pow_mul,hδ,one_pow,one_mul]
    exact rational_gauss_normalized hq _ (rational_unit_realized D prime) _ hψ
  rw [prod_union hd,prod_congr rfl eq,prod_congr rfl unram,prod_mul_distrib,
    ← Int.cast_prod,← Int.cast_prod,(fundamental_root hD 0).1,
    harmonic_pattern_kronecker N D hD,Int.cast_mul,mul_assoc]

/-- The unramified contribution for level primes is obtained from the
local intertwiner on the actual newvector, without assuming the
Fricke sign of its twist. -/
theorem harmonic_steinberg_root {F : Type} [Field F] [NumberField F] (v : FinitePlace F)
    {τ : fieldAt v → ℂ} {d : ℕ} (M : TracePlace v τ d) (J : MixedFamily v M)
    (a b : M.D.Ω) (c : ℂ) (ha : (J.label a).1 = 1)
    (ψ : fieldAt v →*₀ ℂ) (hs : ∀ x ≠ 0, ψ x ^ 2 = 1)
    (hu : ∀ x, ‖x‖ = 1 → ψ x = 1) (hc : ψ J.family.a = c)
    (U : M.D.X a ≃ₗᵢ[ℂ] M.D.X b)
    (inter : ∀ m z, M.D.ρ b (M.H.e (projAt v m)) (U z) =
      ψ m.val.det • U (M.D.ρ a (M.H.e (projAt v m)) z)) :
    (labelSign (J.label b).2:ℂ) = c * (labelSign (J.label a).2:ℂ) := by
  have e := (harmonic_unramified_profile v M J a b ψ hs hu
    (harmonic_local_twist_witness v M J a b ψ U inter)).2
  rwa [ha,pow_one,hc] at e

/-- Convert F489's unit-valued pattern sign to the complex sign of
the completed standard functional equation. -/
theorem harmonic_pattern_phase (n : ℕ) (χ : ℤˣ) (η : ℕ → ℤˣ)
    (neg : patternRoot χ n * (∏ p : S, η p.val) = -1) :
    Complex.I ^ (2*(n+1)) * (((χ:ℤ):ℂ) * ∏ p ∈ S, ((η p:ℤ):ℂ)) = -1 := by
  have e := congrArg (Units.coeHom ℤ) neg
  rw [patternRoot,map_mul,map_mul,map_pow,map_prod,prod_coe_sort S (fun p => Units.coeHom ℤ (η p))] at e
  change (-1:ℤ)^(n+1) * (χ:ℤ) * ∏ p ∈ S, (η p:ℤ) = -1 at e
  rw [pow_mul,Complex.I_sq,← mul_assoc,← Int.cast_prod]
  exact_mod_cast e

local notation "P" => FinitePlace ℚ

/-- Negative patterns at squarefree level, in the indexing of F489.
The map w enumerates the exceptional rational places. The local
inputs at discriminant primes are the two inducing factors, prior
to cancellation. At the remaining level primes the input is the
unramified twist action, prior to identifying its sign. -/
theorem harmonic_rational_vanishing {ι : Type}
    (hD : rationalFundamental D)
    (w : ℕ → P) (inj : Set.InjOn w (↑(B ∪ S) : Set ℕ))
    {τ : ∀ v : P, fieldAt v → ℂ} {d : P → ℕ}
    (M : ∀ v, TracePlace v (τ v) (d v)) (J : ∀ v, MixedFamily v (M v))
    (σ : ∀ v, ι → (M v).D.Ω) (t : ∀ v, (M v).D.Ω → (M v).D.Ω)
    (l : P → ℕ) (lev : ∀ p ∈ S, l (w p) = 1)
    (adm : ℕ → ι → Prop) (A Z : ι → ℂ → ℂ) (tw : ι → ι) (s : ℕ → Finset ι)
    (base : ∀ m i, i ∈ s m ↔ adm m i ∧ ∀ v, ((J v).label (σ v i)).1 = l v)
    (packets : ∀ e : P → Bool, ∃ r o,
      harmonicIndexedPacket ((B ∪ S).image w) l e (fun _ => none) (fun _ => none) adm
        (fun v i => (J v).label (σ v i)) (fun v i => (J v).label (t v (σ v i))) A Z tw s r o)
    (χ : ℤˣ) (hχ : (χ:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p))
    (n : ℕ) (a : ι → ℕ → ℤˣ)
    (atkin : ∀ i ∈ s n, ∀ p ∈ S, (labelSign ((J (w p)).label (σ (w p) i)).2:ℂ) =
      ((a i p:ℤ):ℂ))
    (ram : ∀ i ∈ s n, ∀ p ∈ B,
      ∃ (z δ : ℂ) (ψ : AddChar (ZMod (rationalModulus D p)) ℂ),
      (p ∉ N.primeFactors → z ≠ 0) ∧ δ^2 = 1 ∧ ψ.IsPrimitive ∧
      (labelSign ((J (w p)).label (t (w p) (σ (w p) i))).2:ℂ) =
        rationalPairedFactor N D p (a i p) z
          (δ ^ rationalExponent D p * rationalGauss (rationalModulus D p) (rationalUnitChar D p) ψ))
    (unram : ∀ p ∈ S, ∃ ψ : fieldAt (w p) →*₀ ℂ,
      (∀ x ≠ 0, ψ x ^ 2 = 1) ∧ (∀ x, ‖x‖ = 1 → ψ x = 1) ∧
      ψ (J (w p)).family.a = (rationalKronecker D p:ℂ) ∧
      ∀ x, ∃ U : (M (w p)).D.X x ≃ₗᵢ[ℂ] (M (w p)).D.X (t (w p) x),
        ∀ m y, (M (w p)).D.ρ (t (w p) x) ((M (w p)).H.e (projAt (w p) m)) (U y) =
          ψ m.val.det • U ((M (w p)).D.ρ x ((M (w p)).H.e (projAt (w p) m)) y))
    (fe : ∀ i, adm n i → harmonicStandardFE 1 (fun v : P => Ideal.absNorm v.maximalIdeal.asIdeal) (fun _ : Unit => 2*(n+1))
      (fun v => (J v).label (σ v i)) (Z i))
    (η : S → ℤˣ) (neg : patternRoot χ n * ∏ p, η p = -1) :
    ∀ i ∈ patternRow s (fun _ i p => a i p.val) η n, A i (1/2) = 0 := by
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  obtain ⟨had,hl⟩ := (base n i).mp hi
  let L := fun v j => (J v).label (σ v j)
  let T := fun v j => (J v).label (t v (σ v j))
  have ha (j) (_ : adm n j) (v) : admissibleLabel (L v j) :=
    family_admissible v (M v).D (M v).ψ (M v).P (M v).h (M v).H
      (J v).label (J v).x (J v).family (σ v j)
  have hp (v : P) : 0 < Ideal.absNorm v.maximalIdeal.asIdeal :=
    zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)
  refine harmonic_member_vanishing ((B ∪ S).image w) l adm L T A Z tw s 1
    (fun v : P => Ideal.absNorm v.maximalIdeal.asIdeal)
    (fun m (_ : Unit) => 2*(m+1)) packets one_ne_zero hp n (fun _ => show 1 ≤ 2*(n+1) by omega)
    ha fe i had hl ?_
  have good (p) (h : p ∈ S) :
      (labelSign (T (w p) i).2:ℂ) = (rationalKronecker D p:ℂ) * ((a i p:ℤ):ℂ) := by
    obtain ⟨ψ,hψ,hu,hc,act⟩ := unram p h
    obtain ⟨U,hU⟩ := act (σ (w p) i)
    rw [← atkin i hi p h]
    exact harmonic_steinberg_root (w p) (M (w p)) (J (w p)) _ _
      _ ((hl _).trans (lev p h)) ψ hψ hu hc U hU
  have hneg : patternRoot χ n * (∏ p : S, a i p.val) = -1 := by
    change (fun p : S => a i p.val) = η at he
    rwa [← he] at neg
  have e := harmonic_pattern_product N D hD (a i)
    (fun p => (labelSign (T (w p) i).2:ℂ)) (ram i hi) good
  rw [← hχ] at e
  rw [Fintype.prod_unique,prod_image inj,e]
  exact harmonic_pattern_phase N D n χ (a i) hneg

end Rational
end QuadraticTwists.Hilbert.Hecke
