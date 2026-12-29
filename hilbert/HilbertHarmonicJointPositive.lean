import HilbertHarmonicParityMass
import HilbertHarmonicSignedQuarter
import HilbertHarmonicLowConductorMass

/-! §§22 and 30, lines 5109–5112 and 7043–7046.
Positive joint masses for fixed and unrestricted original signs. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 400000
local notation "P" => FinitePlace ℚ
local notation "W" => harmonicRatPlace

theorem harmonic_joint_low (w : P) (L : TracePlace w (mixedTraceChar w)
    (localExponent (differentIdeal ℤ (𝓞 ℚ)) w)) (A : MixedFamily w L)
    (t : L.D.Ω → L.D.Ω) (r : ℕ) (data : harmonicRelativeInput w L A t r) :
    Function.Involutive t ∧ (∀ i, harmonicHilbertIrred L.D i) ∧
    ∀ c : ℕ, c ≤ 1 → ∀ b : Bool, (c = 0 → b = true) →
      ∃ i, A.label i = (c,b) := by
  obtain ⟨χ,sq,sep,hc,exh,fell,irr,bls,act⟩ := data
  obtain ⟨u,_,inv,_,uniq,_⟩ := harmonic_relative_tests w L A χ sq sep hc exh fell irr r bls
  have same : u = t := by
    funext i
    obtain ⟨V,h⟩ := act i
    exact uniq i _ V h
  subst u
  refine ⟨inv,irr,?_⟩
  intro c h b hb
  obtain ⟨_,_,⟨x,hx⟩,⟨y,hy⟩⟩ := harmonic_mixed_low_conductors w L A
  rcases Nat.eq_zero_or_pos c with h₀|h₀
  · have htrue := family_admissible w L.D L.ψ L.P L.h L.H A.label A.x A.family x hx
    exact ⟨x,Prod.ext (hx.trans h₀.symm) (htrue.trans (hb h₀).symm)⟩
  have he : c = 1 := by omega
  by_cases hs : (A.label y).2 = b
  · exact ⟨y,Prod.ext (hy.trans he.symm) hs⟩
  obtain ⟨s,_,flip⟩ := harmonic_parity_flip w L A exh fell irr sep
  refine ⟨s y,?_⟩
  rw [flip y hy,he]
  cases h₁ : (A.label y).2 <;> cases b <;> simp [h₁] at hs ⊢

def harmonicImageLabel (D : ℤ) (v : P) (c : ℕ) (b : Bool) : LocalLabel :=
  let p := harmonicRatNorm v
  if p ∈ D.natAbs.primeFactors then
    (2 * rationalExponent D p, decide (rationalUnitChar D p (-1) = 1))
  else (c,decide ((rationalKronecker D p : ℂ)^c * (labelSign b : ℂ) = 1))

variable {D : ℤ} (hD : rationalFundamental D)
    (M : ∀ v : P, TracePlace v (mixedTraceChar v) (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (A : ∀ v, MixedFamily v (M v)) (t : ∀ v, (M v).D.Ω → (M v).D.Ω)
    (r : P → ℕ) (data : ∀ v, harmonicRelativeInput v (M v) (A v) (t v) (r v))
    (ψ : ∀ v : P, fieldAt v →*₀ ℂ)
    (sq : ∀ v (x : (fieldAt v)ˣ), ψ v x.val ^ 2 = 1)
    (V : ∀ v i, (M v).D.X i ≃ₗᵢ[ℂ] (M v).D.X (t v i))
    (act : ∀ v i g z, (M v).D.ρ (t v i) (originalEquiv v (M v) g) (V v i z) =
      harmonicLocalDet ((ψ v).toMonoidHom.comp (Units.coeHom _)) (sq v) g •
        V v i ((M v).D.ρ i (originalEquiv v (M v) g) z))
    (un : ∀ v (hd : ¬ (harmonicRatNorm v:ℤ) ∣ D),
      ψ v = harmonicRatUnram v (harmonic_rat_unit D hD v hd).unit)
    (ram : ∀ p (hp : p ∈ D.natAbs.primeFactors),
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      ∀ x, ψ (W p) x = harmonicPadicChar hD hp ((harmonic_completion (p:=p)).choose x))

include data act un ram in
theorem harmonic_joint_labels [NeZero D.natAbs] (l : P → ℕ) (hl : ∀ v, l v ≤ 1)
    (b : P → Bool) (hb : ∀ v, l v = 0 → b v = true) :
    ∃ a : ∀ v, (M v).D.Ω, ∀ v,
      (A v).label (a v) = (l v,b v) ∧
      twistPair (A v).label (t v) (t v (a v)) = (harmonicImageLabel D v (l v) (b v),(l v,b v)) := by
  have low (v) := harmonic_joint_low v (M v) (A v) (t v) (r v) (data v)
  choose a ha using fun v => (low v).2.2 (l v) (hl v) (b v) (hb v)
  let σ := fun v => t v (a v)
  have tw (v) (m : InvertibleAt v) (z) :
      (M v).D.ρ (σ v) ((M v).H.e (projAt v m)) (V v (a v) z) =
        ψ v m.val.det • V v (a v) ((M v).D.ρ (a v) ((M v).H.e (projAt v m)) z) := by
    have he : originalEquiv v (M v) (pglAtHomeo v (projAt v m)) = (M v).H.e (projAt v m) := by
      change (M v).H.e ((pglAtHomeo v).symm (pglAtHomeo v _)) = _
      rw [Homeomorph.symm_apply_apply]
    have e := act v (a v) (pglAtHomeo v (projAt v m)) z
    rw [he] at e
    exact e
  have lc (v) : ((A v).label (a v)).1 = l v := congrArg Prod.fst (ha v)
  have image (p : ℕ) (prime : p.Prime) :
      (A (W p)).label (σ (W p)) = harmonicImageLabel D (W p) (l (W p)) (b (W p)) := by
    have hn := (harmonic_rat_place p prime).2
    simp only [harmonicImageLabel,hn]
    split_ifs with hp
    · letI : Fact p.Prime := ⟨prime⟩
      letI : NeZero (rationalModulus D p) :=
        ⟨by rw [rational_modulus_pow]; exact pow_ne_zero _ prime.ne_zero⟩
      obtain ⟨hc,hs,_⟩ := harmonic_gauss_actual_scalar M A a σ hD hp (V (W p) _) (by
        intro m z
        rw [tw,ram p hp,← RingHom.map_det]) (low _).2.1 ((lc _).le.trans (hl _))
      have eig : harmonicAxisW M A σ (W p) =
          (labelSign ((A (W p)).label (σ (W p))).2:ℂ) • harmonicAxisNew M A σ (W p) :=
        ((A (W p)).family.fricke _).eigen
      rw [harmonic_padic_minus_one] at hs
      have sign := smul_left_injective ℂ (harmonic_axis_new_nonzero M A σ (W p)) (eig.symm.trans hs)
      refine Prod.ext hc ?_
      change _ = decide (rationalUnitChar D p (-1) = 1)
      have eq : rationalUnitChar D p (-1) = 1 ↔ (labelSign ((A (W p)).label (σ (W p))).2:ℂ) = 1 := by
        rw [sign]; norm_cast
      simp only [eq]
      cases ((A (W p)).label (σ (W p))).2 <;> norm_num [labelSign]
    have hd : ¬ (harmonicRatNorm (W p):ℤ) ∣ D := by
      rw [hn]
      exact fun h => hp (Nat.mem_primeFactors.mpr ⟨prime,
        by simpa using Int.natAbs_dvd_natAbs.mpr h,NeZero.ne _⟩)
    obtain ⟨hc,hs,_⟩ := harmonic_unramified_kronecker D hD (W p) hd (M (W p)) (A (W p))
      (a (W p)) (σ (W p)) (V (W p) _) (fun m z => by rw [tw,un _ hd])
    simp only [hn,ha] at hc hs
    refine Prod.ext hc ?_
    dsimp only
    rw [← hs]
    cases ((A (W p)).label (σ (W p))).2 <;> norm_num [labelSign]
  refine ⟨a,fun v => ⟨ha v,?_⟩⟩
  have him := image _ (harmonic_rat_prime v)
  rw [harmonic_rat_inverse] at him
  rw [twistPair,(low v).1 (a v),ha v]
  exact congrArg (fun k => (k,(l v,b v))) him

include data act un ram in
theorem harmonic_joint_positive [NeZero D.natAbs] (E : Finset P)
    (l : P → ℕ) (hl : ∀ v, l v ≤ 1) (b : P → Bool) (hb : ∀ v, l v = 0 → b v = true)
    (old : P → Option Bool) (lev : P → Option ℕ)
    (ho : ∀ v ∈ E, ∀ e, old v = some e → b v = e)
    (hd : ∀ v ∈ E, ∀ n, lev v = some n → (harmonicImageLabel D v (l v) (b v)).1 = n) :
    let η := fun v => (harmonicImageLabel D v (l v) (b v)).2
    let S := fun v => {x | harmonicJointRule E l η old lev v (twistPair (A v).label (t v) x)}
    (∀ v, (S v).Nonempty ∧ 0 < (M v).pl.real (S v)) ∧
    0 < ∏ v ∈ E, (M v).pl.real (S v) := by
  intro η S
  obtain ⟨a,ha⟩ := harmonic_joint_labels hD M A t r data ψ sq V act un ram l hl b hb
  have pos (v) : (S v).Nonempty ∧ 0 < (M v).pl.real (S v) := by
    have hit : (S v).Nonempty := by
      by_cases hv : v ∈ E
      · refine ⟨t v (a v),?_⟩
        change harmonicJointRule E l η old lev v (twistPair (A v).label (t v) _)
        rw [(ha v).2,harmonicJointRule,if_pos hv]
        exact ⟨rfl,rfl,ho v hv,hd v hv⟩
      obtain ⟨x,hx⟩ := (harmonic_mixed_low_conductors v (M v) (A v)).2.2.1
      refine ⟨x,?_⟩
      change harmonicJointRule E l η old lev v (twistPair (A v).label (t v) _)
      rw [harmonicJointRule,if_neg hv]
      exact hx
    have fixed (p) (h : harmonicJointRule E l η old lev v p) :
        p.1.1 = (if v ∈ E then l v else 0) ∨ p.2.1 = (if v ∈ E then l v else 0) := by
      unfold harmonicJointRule at h
      split_ifs at h ⊢ with hv
      · exact Or.inr h.1
      exact Or.inl h
    obtain ⟨_,_,hp,_⟩ := harmonic_relative_sequence v (M v) (A v) (t v) (r v)
      _ (harmonicJointRule E l η old lev v) (data v) fixed
    exact ⟨hit,hp hit⟩
  exact ⟨pos,Finset.prod_pos fun v _ => (pos v).2⟩


/- At a prime common to the level and discriminant the same image
sign works for both original signs. The unrestricted event is their
disjoint union. The optional conductor rule may retain the exact depth. -/
include data act un ram in
theorem harmonic_shared_signs [NeZero D.natAbs] (E : Finset P)
    (l : P → ℕ) (η : P → Bool) (old : P → Option Bool) (lev : P → Option ℕ)
    (v : P) (hv : v ∈ E) (hl : l v = 1)
    (hp : harmonicRatNorm v ∈ D.natAbs.primeFactors)
    (hs : η v = decide (rationalUnitChar D (harmonicRatNorm v) (-1) = 1))
    (hd : ∀ n, lev v = some n → 2 * rationalExponent D (harmonicRatNorm v) = n) :
    let S := fun o : Option Bool => {x | harmonicJointRule E l η (Function.update old v o) lev v
      (twistPair (A v).label (t v) x)}
    (∀ o, 0 < (M v).pl.real (S o)) ∧
    S none = S (some false) ∪ S (some true) ∧ Disjoint (S (some false)) (S (some true)) ∧
    ∀ b, ∃ x ∈ S (some b), twistPair (A v).label (t v) x =
      ((2 * rationalExponent D (harmonicRatNorm v),η v),(1,b)) := by
  intro S
  let J := fun o => harmonicJointRule E l η (Function.update old v o) lev v
  have fixed (o) (p) (h : J o p) : p.1.1 = 1 ∨ p.2.1 = 1 := by
    unfold J harmonicJointRule at h
    rw [if_pos hv,hl] at h
    exact Or.inr h.1
  have hit (b : Bool) : ∃ x ∈ S (some b), twistPair (A v).label (t v) x =
      ((2 * rationalExponent D (harmonicRatNorm v),η v),(1,b)) := by
    obtain ⟨a,ha⟩ := harmonic_joint_labels hD M A t r data ψ sq V act un ram
      (fun _ => 1) (fun _ => le_rfl) (fun _ => b) (fun _ h => by contradiction)
    have eq := (ha v).2
    simp only [harmonicImageLabel,if_pos hp,← hs] at eq
    refine ⟨t v (a v),?_,eq⟩
    change J (some b) (twistPair (A v).label (t v) _)
    rw [eq]
    simp [J,harmonicJointRule,hv,hl,harmonicPrescribe]
    exact hd
  have key (b x) : x ∈ S (some b) ↔ x ∈ S none ∧
      (twistPair (A v).label (t v) x).2.2 = b := by
    cases b <;> simp [S,harmonicJointRule,hv,harmonicPrescribe,and_assoc,and_left_comm,and_comm]
  have eq : S none = S (some false) ∪ S (some true) := by
    ext x
    rw [Set.mem_union,key,key,← and_or_left]
    cases (twistPair (A v).label (t v) x).2.2 <;> simp
  refine ⟨?_,eq,Set.disjoint_left.mpr ?_,hit⟩
  · intro o
    obtain ⟨_,_,pos,_⟩ := harmonic_relative_sequence v (M v) (A v) (t v) (r v)
      1 (J o) (data v) (fixed o)
    apply pos
    cases o with
    | none =>
      obtain ⟨x,h,_⟩ := hit false
      exact ⟨x,((key false x).mp h).1⟩
    | some b =>
      obtain ⟨x,h,_⟩ := hit b
      exact ⟨x,h⟩
  intro x h k
  exact Bool.false_ne_true (((key false x).mp h).2.symm.trans ((key true x).mp k).2)

end QuadraticTwists.Hilbert.Hecke
