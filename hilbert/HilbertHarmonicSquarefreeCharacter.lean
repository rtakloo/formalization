import HilbertHarmonicIndexedVanishing
import HilbertHarmonicSquarefreeUnion

/-! §§22 and 30, lines 5100–5107 and 7022–7035.
The character in the squarefree count has two roles. On pattern
primes use its unramified value, and at discriminant primes use the
inertia character at minus one. The latter is recovered from the
two inducing integrals and the monodromy correction. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset MeasureTheory
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 500000

variable (N : ℕ) (D : ℤ)
local notation "S" => patternPrimes N D
local notation "B" => D.natAbs.primeFactors

theorem harmonic_character_unit {p : ℕ} (hp : p.Prime) (x : ℤ)
    (hu : IsUnit (x : ZMod (rationalModulus D p))) : IsUnit (rationalUnitChar D p x) := by
  obtain ⟨χ,_,hq,he⟩ := rational_unit_realized D hp
  have hn := (hu.map χ).ne_zero
  rcases hq x with h|h|h
  · exact (hn h).elim
  · rw [he] at h
    rw [show rationalUnitChar D p x = 1 by exact_mod_cast h]
    exact isUnit_one
  rw [he] at h
  rw [show rationalUnitChar D p x = -1 by exact_mod_cast h]
  exact isUnit_one.neg

theorem harmonic_kronecker_unit (hD : rationalFundamental D)
    (p : ℕ) (hp : p ∈ S) : IsUnit (rationalKronecker D p) := by
  obtain ⟨h,hnd⟩ := mem_filter.mp hp
  have prime := Nat.prime_of_mem_primeFactors h
  rw [rational_kronecker_product hD prime.pos]
  apply IsUnit.prod_iff.mpr
  intro v hv
  apply harmonic_character_unit D (Nat.prime_of_mem_primeFactors hv)
  have ne : p ≠ v := by
    rintro rfl
    apply hnd
    apply Int.natAbs_dvd_natAbs.mp
    simpa using Nat.dvd_of_mem_primeFactors hv
  rw [Int.cast_natCast,ZMod.isUnit_iff_coprime,rational_modulus_pow]
  exact (Nat.coprime_primes prime (Nat.prime_of_mem_primeFactors hv) |>.mpr ne).pow_right _

/-- Construct all the integral units, including the single character
value used by F596. Extra places in E get the identity. -/
theorem harmonic_squarefree_units {P : Type} (hD : rationalFundamental D)
    (w : ℕ → P) (inj : Set.InjOn w (↑(B ∪ S) : Set ℕ))
    (E : Finset P) (sub : (B ∪ S).image w ⊆ E) :
    ∃ σ : P → ℤˣ,
      (∀ p ∈ B, (σ (w p):ℤ) = rationalUnitChar D p (-1)) ∧
      (∀ p ∈ S, (σ (w p):ℤ) = rationalKronecker D p) ∧
      (∀ v, v ∉ (B ∪ S).image w → σ v = 1) ∧
      ((∏ v ∈ E, σ v : ℤˣ):ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p) := by
  have hd : Disjoint B S := by
    apply disjoint_left.mpr
    intro p hp h
    apply (mem_filter.mp h).2
    apply Int.natAbs_dvd_natAbs.mp
    simpa using Nat.dvd_of_mem_primeFactors hp
  let vals : ℕ → ℤˣ := fun p =>
    if hb : p ∈ B then
      (harmonic_character_unit D (Nat.prime_of_mem_primeFactors hb) (-1)
        (by simp)).unit
    else if hs : p ∈ S then (harmonic_kronecker_unit N D hD p hs).unit else 1
  let f : ↥(B ∪ S) → P := fun p => w p.val
  have hf : Function.Injective f := fun a b e => Subtype.ext (inj a.property b.property e)
  let σ : P → ℤˣ := Function.extend f (fun p => vals p.val) (fun _ => 1)
  have eval (p) (h : p ∈ B ∪ S) : σ (w p) = vals p :=
    hf.extend_apply _ _ (⟨p,h⟩ : ↥(B ∪ S))
  have hb (p) (h : p ∈ B) : (σ (w p):ℤ) = rationalUnitChar D p (-1) := by
    rw [eval p (mem_union_left _ h)]
    simp only [vals,dif_pos h,IsUnit.unit_spec]
  have hs (p) (h : p ∈ S) : (σ (w p):ℤ) = rationalKronecker D p := by
    rw [eval p (mem_union_right _ h)]
    simp only [vals,dif_neg (disjoint_right.mp hd h),dif_pos h,IsUnit.unit_spec]
  have ho (v) (hv : v ∉ (B ∪ S).image w) : σ v = 1 :=
    Function.extend_apply' _ _ _ (fun ⟨p,hp⟩ => hv (mem_image.mpr ⟨p,p.property,hp⟩))
  refine ⟨σ,hb,hs,ho,?_⟩
  rw [← prod_subset sub (fun v _ hv => ho v hv),prod_image inj,prod_union hd]
  change Units.coeHom ℤ ((∏ p ∈ B, σ (w p)) * ∏ p ∈ S, σ (w p)) = _
  rw [map_mul,map_prod,map_prod]
  change (∏ p ∈ B, (σ (w p):ℤ)) * (∏ p ∈ S, (σ (w p):ℤ)) = _
  rw [prod_congr rfl hb,prod_congr rfl hs,(fundamental_root hD 0).1,
    harmonic_pattern_kronecker N D hD]

section Local
variable {p : ℕ} [Fact p.Prime] [NeZero (rationalModulus D p)]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
local notation "X" => Fin 2 → ℂ

/-- The standard conductor-shell formula for one character with
unramified parameter a. The inverse unit character is extended by zero. -/
def harmonicInducedShell (χ : DirichletCharacter ℂ (rationalModulus D p))
    (μ : Measure ℤ_[p]) (r : ℕ) (a δ : ℂ) :=
  (a*δ)^r * (Real.sqrt (rationalModulus D p) : ℂ) *
    ∫ y, χ⁻¹ (rationalReduction D p y) * ZMod.stdAddChar (-(rationalReduction D p y)) ∂μ

/-- Relative local input before using primitivity or evaluating a
factor. The two parameter values may both depend on the representation.
The determinant acts on the usual quotient of inertia invariants. -/
def harmonicInducedEpsilon (p : ℕ) [Fact p.Prime] [NeZero (rationalModulus D p)]
    [MeasurableSpace ℤ_[p]] (z : ℂ) : Prop :=
  ∃ (χ : DirichletCharacter ℂ (rationalModulus D p)) (μ : Measure ℤ_[p])
    (r : ℕ) (a b δ : ℂ) (M : Module.End ℂ X),
    let I := (rationalUnitAction D p χ X).invariants
    let Q := I ⧸ (LinearMap.ker M).comap I.subtype
    (∀ n : ℕ, χ n = (rationalRestriction D p n:ℂ)) ∧
    (∀ n, (∀ u : ℤ_[p]ˣ, PadicInt.toZModPow n (u : ℤ_[p]) = 1 →
      χ (rationalReduction D p u) = 1) ↔ r ≤ n) ∧
    IsProbabilityMeasure μ ∧ μ.IsAddLeftInvariant ∧ a*b = 1 ∧ δ^2 = 1 ∧
    ∃ Φ : Module.End ℂ Q, z = harmonicInducedShell D χ μ r a δ *
      harmonicInducedShell D χ μ r b δ * LinearMap.det Φ

theorem harmonic_induced_root (hD : rationalFundamental D)
    (hp : p ∈ B) (z : ℂ) (h : harmonicInducedEpsilon D p z) :
    z = (rationalUnitChar D p (-1):ℂ) := by
  obtain ⟨χ,μ,r,a,b,δ,M,hχ,hr,hm,hl,hab,hδ,Φ,he⟩ := h
  obtain ⟨ψ,hpψ,hq,hn,hψ⟩ := rational_restriction_primitive hD hp
  have e : χ = ψ := by
    ext x
    have h := (hχ x.val.val).trans (hψ x.val.val).symm
    simpa only [ZMod.natCast_zmod_val] using h
  subst χ
  have hc (n) : r ≤ n ↔ rationalExponent D p ≤ n :=
    (hr n).symm.trans (rational_padic_conductor D ψ hpψ n)
  have er := le_antisymm ((hc _).mpr le_rfl) ((hc _).mp le_rfl)
  have eq (a : ℂ) : harmonicInducedShell D ψ μ r a δ =
      a ^ r * rationalShellFactor μ D δ := by
    unfold harmonicInducedShell rationalShellFactor
    rw [hq.inv,er,mul_pow]
    simp_rw [← hψ,ZMod.natCast_zmod_val]
    ring
  letI := hm
  letI := hl
  rw [he,rational_monodromy_det D ψ hn M Φ,mul_one,eq,eq,mul_mul_mul_comm,← mul_pow,
    hab,one_pow,one_mul,← sq,rational_shell_square μ hD hp δ hδ]

end Local

/-- A prime-indexed version fixing the Borel structure and the
nonzero modulus needed for the conductor-shell integral. -/
def harmonicRamifiedModel (p : ℕ) (hp : p.Prime) (z : ℂ) : Prop :=
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero (rationalModulus D p) := ⟨by
    rw [rational_modulus_pow]
    exact pow_ne_zero _ hp.ne_zero⟩
  letI : MeasurableSpace ℤ_[p] := borel _
  harmonicInducedEpsilon D p z

/-- Both the fixed sign and the paired-factor interface. At the
overlap with the level the identity holds for either original
Steinberg sign, since the two unramified parts multiply to one. -/
theorem harmonic_ramified_pair (hD : rationalFundamental D) (p : ℕ)
    (hp : p ∈ B) (z : ℂ)
    (h : harmonicRamifiedModel D p (Nat.prime_of_mem_primeFactors hp) z) :
    z = (rationalUnitChar D p (-1):ℂ) ∧
    ∀ η : ℤˣ, ∃ (a δ : ℂ) (ψ : AddChar (ZMod (rationalModulus D p)) ℂ),
      (p ∉ N.primeFactors → a ≠ 0) ∧ δ^2 = 1 ∧ ψ.IsPrimitive ∧
      z = rationalPairedFactor N D p η a
        (δ ^ rationalExponent D p * rationalGauss (rationalModulus D p) (rationalUnitChar D p) ψ) := by
  have prime := Nat.prime_of_mem_primeFactors hp
  letI : Fact p.Prime := ⟨prime⟩
  have hq : rationalModulus D p ≠ 0 := by
    rw [rational_modulus_pow]
    exact pow_ne_zero _ prime.ne_zero
  letI : NeZero (rationalModulus D p) := ⟨hq⟩
  letI : MeasurableSpace ℤ_[p] := borel _
  letI : BorelSpace ℤ_[p] := ⟨rfl⟩
  have root := harmonic_induced_root D hD hp z h
  refine ⟨root,?_⟩
  intro η
  change harmonicInducedEpsilon D p z at h
  obtain ⟨_,_,_,a,b,δ,_,_,_,_,_,hab,hδ,_⟩ := h
  let ψ : AddChar (ZMod (rationalModulus D p)) ℂ := ZMod.stdAddChar.mulShift (-1)
  have hψ : ψ.IsPrimitive := by
    apply AddChar.zmod_char_primitive_of_eq_one_only_at_zero
    intro t ht
    have e : ZMod.stdAddChar (-t) = ZMod.stdAddChar (0 : ZMod (rationalModulus D p)) := by
      simpa [ψ,AddChar.mulShift_apply] using ht
    exact neg_eq_zero.mp (ZMod.injective_stdAddChar e)
  have ha : p ∉ N.primeFactors → a ≠ 0 := fun _ => left_ne_zero_of_mul_eq_one hab
  refine ⟨a,δ,ψ,ha,hδ,hψ,?_⟩
  rw [root,rational_pair_cancel N D prime _ _ _ ha,mul_pow,← pow_mul,
    mul_comm (rationalExponent D p),pow_mul,hδ,one_pow,one_mul]
  exact (rational_gauss_normalized hq _ (rational_unit_realized D prime) _ hψ).symm

/-- Additional places may be kept in the fixed set without changing
the sign. The unramified character and conductor zero force this. -/
theorem harmonic_extra_sign {F : Type} [Field F] [NumberField F]
    (v : FinitePlace F) {τ : fieldAt v → ℂ} {d : ℕ} (L : TracePlace v τ d)
    (J : MixedFamily v L) (a b : L.D.Ω) (ha : (J.label a).1 = 0)
    (ψ : fieldAt v →*₀ ℂ) (hs : ∀ x ≠ 0, ψ x ^ 2 = 1)
    (hu : ∀ x, ‖x‖ = 1 → ψ x = 1)
    (U : L.D.X a ≃ₗᵢ[ℂ] L.D.X b)
    (inter : ∀ m z, L.D.ρ b (L.H.e (projAt v m)) (U z) =
      ψ m.val.det • U (L.D.ρ a (L.H.e (projAt v m)) z)) :
    (J.label b).2 = squarefreeBool 1 := by
  have hb := (harmonic_unramified_profile v L J a b ψ hs hu
    (harmonic_local_twist_witness v L J a b ψ U inter)).1.trans ha
  have e := family_admissible v L.D L.ψ L.P L.h L.H J.label J.x J.family b hb
  simpa [squarefreeBool] using e

local notation "P" => FinitePlace ℚ

/-- F597's away condition and F596's ram and character conditions,
simultaneously for the same global level family, without assuming
the value of any fixed sign. -/
theorem harmonic_squarefree_character {ι : Type}
    (hD : rationalFundamental D) (w : ℕ → P) (inj : Set.InjOn w (↑(B ∪ S) : Set ℕ))
    (E : Finset P) (sub : (B ∪ S).image w ⊆ E)
    {τ : ∀ v : P, fieldAt v → ℂ} {d : P → ℕ}
    (M : ∀ v, TracePlace v (τ v) (d v)) (J : ∀ v, MixedFamily v (M v))
    (x : ∀ v, ι → (M v).D.Ω) (twist : ∀ v, (M v).D.Ω → (M v).D.Ω)
    (l : P → ℕ) (zero : ∀ v ∈ E, v ∉ (B ∪ S).image w → l v = 0)
    (adm : ℕ → ι → Prop) (s : ℕ → Finset ι)
    (base : ∀ k i, i ∈ s k ↔ adm k i ∧ ∀ v, ((J v).label (x v i)).1 = l v)
    (ram : ∀ p (hp : p ∈ B), ∀ a, ((J (w p)).label a).1 = l (w p) →
      harmonicRamifiedModel D p (Nat.prime_of_mem_primeFactors hp)
        (labelSign ((J (w p)).label (twist (w p) a)).2:ℂ))
    (extra : ∀ v ∈ E, v ∉ (B ∪ S).image w →
      ∃ ψ : fieldAt v →*₀ ℂ, (∀ a ≠ 0, ψ a ^ 2 = 1) ∧ (∀ a, ‖a‖ = 1 → ψ a = 1) ∧
      ∀ a, ∃ U : (M v).D.X a ≃ₗᵢ[ℂ] (M v).D.X (twist v a),
        ∀ m y, (M v).D.ρ (twist v a) ((M v).H.e (projAt v m)) (U y) =
          ψ m.val.det • U ((M v).D.ρ a ((M v).H.e (projAt v m)) y)) :
    let W := fun p : S => w p.val
    let T := fun v i => (J v).label (twist v (x v i))
    Function.Injective W ∧ (∀ p, W p ∈ E) ∧
    ∃ σ : P → ℤˣ,
      (∀ p : S, (σ (W p):ℤ) = rationalKronecker D p.val) ∧
      ((∏ v ∈ E, σ v : ℤˣ):ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p) ∧
      (∀ k, ∀ i ∈ s k, ∀ v ∈ E, v ∉ Set.range W → (T v i).2 = squarefreeBool (σ v)) ∧
      ∀ k, ∀ i ∈ s k, ∀ p ∈ B, ∀ η : ℤˣ,
        ∃ (a δ : ℂ) (ψ : AddChar (ZMod (rationalModulus D p)) ℂ),
          (p ∉ N.primeFactors → a ≠ 0) ∧ δ^2 = 1 ∧ ψ.IsPrimitive ∧
          (labelSign (T (w p) i).2:ℂ) = rationalPairedFactor N D p η a
            (δ ^ rationalExponent D p * rationalGauss (rationalModulus D p) (rationalUnitChar D p) ψ) := by
  intro W T
  obtain ⟨σ,hb,hs,ho,hχ⟩ := harmonic_squarefree_units N D hD w inj E sub
  have mem (p : S) : p.val ∈ B ∪ S := mem_union_right _ p.property
  have pair (k) (i) (hi : i ∈ s k) (p) (hp : p ∈ B) :=
    harmonic_ramified_pair N D hD p hp _ (ram p hp (x (w p) i) (((base k i).mp hi).2 _))
  refine ⟨fun a b e => Subtype.ext (inj (mem a) (mem b) e),
    fun p => sub (mem_image.mpr ⟨p.val,mem p,rfl⟩),σ,fun p => hs _ p.property,hχ,?_,
    fun k i hi p hp => (pair k i hi p hp).2⟩
  intro k i hi v hv hn
  by_cases h : v ∈ (B ∪ S).image w
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    have hbp := (mem_union.mp hp).resolve_right (fun hh => hn ⟨⟨p,hh⟩,rfl⟩)
    apply (squarefree_label _ _).mp
    rw [hb p hbp]
    have he : (labelSign (T (w p) i).2:ℂ) = (rationalUnitChar D p (-1):ℂ) :=
      (pair k i hi p hbp).1
    exact_mod_cast he
  obtain ⟨ψ,hψ,hu,act⟩ := extra v hv h
  obtain ⟨U,inter⟩ := act (x v i)
  rw [ho v h]
  exact harmonic_extra_sign v (M v) (J v) _ _ ((((base k i).mp hi).2 v).trans (zero v hv h))
    ψ hψ hu U inter

end QuadraticTwists.Hilbert.Hecke
