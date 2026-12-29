import HilbertHarmonicAtkinCuspImage
import HilbertHarmonicAdelizationCoverage
import Mathlib.Data.Set.Card

/-! §22, lines 5093–5094. Count the normalized classical forms themselves
using only the operator signs and the entire twisted Dirichlet series. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset Filter Topology QuadraticTwists.Moments
open scoped Classical
set_option maxHeartbeats 2500000
local notation "Forms" => ({z : ℂ // 0 < Complex.im z} → ℂ)
variable {N n : ℕ} {D : ℤ}

/-- The operator determines the signs without choosing any coefficient map. -/
theorem harmonic_atkin_unique (hN : Squarefree N) {f : Forms} {a : ℕ → ℂ}
    (cusp : harmonicNormalizedCusp N (2*(n+2)) f a) {ε η : ℕ → ℤˣ}
    (he : harmonicAtkinSigns N n f ε) (ha : harmonicAtkinSigns N n f η)
    (p : ℕ) (hp : p.Prime) (dv : p ∣ N) : ε p = η p := by
  obtain ⟨z,hz⟩ : ∃ z, f z ≠ 0 := by
    by_contra! h
    have zero : ∀ z, HasSum (fun m : ℕ => (0:ℂ) *
        Complex.exp (2*Real.pi*Complex.I*((m:ℂ)+1)*z.val)) (f z) := by
      intro z
      simp [h]
      exact hasSum_zero
    have bad := harmonic_packet_unique a (fun _ => 0) f cusp.2.2.1 zero 1 one_pos
    rw [cusp.2.1] at bad
    exact one_ne_zero bad
  obtain ⟨b,d,bez,_⟩ := harmonic_atkin_matrix N p hN hp dv
  have eq := (he p hp dv b d bez z.val z.property).2.symm.trans
    (ha p hp dv b d bez z.val z.property).2
  have nz : harmonicUpperExtension f z.val ≠ 0 := by
    simpa only [harmonicUpperExtension,dif_pos z.property] using hz
  have e := mul_right_cancel₀ nz eq
  apply Units.ext
  exact_mod_cast e

def harmonicSignedClassical (N n : ℕ) (U : Submodule ℂ Forms)
    (P : (↥N.primeFactors → ℤˣ) → Prop) : Set Forms :=
  {f | (∃ a, harmonicClassicalNew N n U f a) ∧
    ∃ ε, harmonicAtkinSigns N n f ε ∧ P (fun p => ε p.val)}

def harmonicClassicalEvent (N n : ℕ) (D : ℤ) (h : ℝ) (U : Submodule ℂ Forms)
    (P : (↥N.primeFactors → ℤˣ) → Prop) : Set Forms :=
  {f | f ∈ harmonicSignedClassical N n U P ∧
    ∃ a L, harmonicClassicalNew N n U f a ∧ harmonicClassicalTwistRay D a L ∧
      centralThreshold (2*((n:ℝ)+2)) h < ‖L ((n:ℂ)+2)‖}

theorem harmonic_intrinsic_counts (hN : Squarefree N) (U : ℕ → Submodule ℂ Forms)
    (forms : ℕ → Finset Forms) (ε : ℕ → Forms → ℕ → ℤˣ)
    (J : ℕ → Forms → ℂ → ℂ) (h : ℕ → ℝ)
    (cover : ∀ k f, f ∈ forms k ↔ ∃ b, harmonicClassicalNew N k (U k) f b)
    (act : ∀ k, ∀ f ∈ forms k, harmonicAtkinSigns N k f (ε k f))
    (ray : ∀ k, ∀ f ∈ forms k, ∃ a, harmonicNormalizedCusp N (2*(k+2)) f a ∧
      harmonicClassicalTwistRay D a (J k f))
    (P : (↥N.primeFactors → ℤˣ) → Prop) (k : ℕ) :
    let row := fun i => (forms i).filter fun f => P (fun p => ε i f p.val)
    let cut := fun i : ℕ => 2*((i:ℝ)+2)
    let Z := fun i f => J i f ((i:ℂ)+2)
    harmonicSignedClassical N k (U k) P = ↑(row k) ∧
    harmonicClassicalEvent N k D (h k) (U k) P = ↑(harmonicFullEvent cut h row Z k) := by
  intro row cut Z
  have mem (f) : f ∈ harmonicSignedClassical N k (U k) P ↔ f ∈ row k := by
    unfold row; rw [mem_filter]
    constructor
    · rintro ⟨⟨b,hb⟩,η,law,ok⟩
      have hf := (cover k f).mpr ⟨b,hb⟩
      refine ⟨hf,?_⟩
      have eq : (fun p : ↥N.primeFactors => η p.val) = (fun p => ε k f p.val) :=
        funext fun p => harmonic_atkin_unique hN hb.2.1 law (act k f hf) p.val
          (Nat.prime_of_mem_primeFactors p.property) (Nat.dvd_of_mem_primeFactors p.property)
      exact eq ▸ ok
    exact fun h => ⟨(cover k f).mp h.1,ε k f,act k f h.1,h.2⟩
  refine ⟨Set.ext mem,?_⟩
  ext f
  simp only [harmonicClassicalEvent,Set.mem_setOf_eq,mem,mem_coe,harmonicFullEvent,mem_filter]
  constructor
  · rintro ⟨hf,b,L,hb,hl,gt⟩
    obtain ⟨a,ha,hj⟩ := ray k f (filter_subset _ _ hf)
    rw [(harmonic_classical_ray_unique hb.2.1 ha hl hj).2] at gt
    exact ⟨hf,gt⟩
  rintro ⟨hf,gt⟩
  have hform := filter_subset _ _ hf
  obtain ⟨b,hb⟩ := (cover k f).mp hform
  obtain ⟨a,ha,hj⟩ := ray k f hform
  have eq := harmonic_packet_unique a b f ha.2.2.1 hb.2.1.2.2.1
  obtain ⟨diff,c,ser⟩ := hj
  refine ⟨hf,b,J k f,hb,⟨diff,c,?_⟩,gt⟩
  intro y hy
  convert ser y hy using 1
  funext m
  rw [eq _ (Nat.succ_pos _)]

theorem harmonic_intrinsic_quarter (hN : Squarefree N) (U : ℕ → Submodule ℂ Forms)
    (forms : ℕ → Finset Forms) (ε : ℕ → Forms → ℕ → ℤˣ)
    (J : ℕ → Forms → ℂ → ℂ) (a : ℕ → Forms → ℕ → ℂ) (h : ℕ → ℝ)
    (cover : ∀ k f, f ∈ forms k ↔ ∃ b, harmonicClassicalNew N k (U k) f b)
    (act : ∀ k, ∀ f ∈ forms k, harmonicAtkinSigns N k f (ε k f))
    (classical : ∀ k, ∀ f ∈ forms k, harmonicClassicalNew N k (U k) f (a k f) ∧
      harmonicClassicalTwistRay D (a k f) (J k f))
    (vanish : ∀ k, ∀ f ∈ forms k, (-1:ℤ)^(k+2)*D < 0 → J k f ((k:ℂ)+2) = 0) :
    let cut := fun k : ℕ => 2*((k:ℝ)+2)
    let Z := fun k f => J k f ((k:ℂ)+2)
    (∀ k f b, harmonicClassicalNew N k (U k) f b →
      (∃! L, harmonicClassicalTwistRay D b L) ∧
      ∀ L, harmonicClassicalTwistRay D b L → (-1:ℤ)^(k+2)*D < 0 → L ((k:ℂ)+2) = 0) ∧
    ((∀ g : ℕ → ℕ, StrictMono g → (∀ j, 0 < (-1:ℤ)^(g j+2)*D) →
    ((1/4 ≤ liminf (fun j => ((harmonicFullEvent cut h forms Z (g j)).card : ℝ) /
        (forms (g j)).card) atTop) ∧
    ∀ δ : ↥N.primeFactors → ℤˣ,
      let dst := fun k => (forms k).filter (fun i => ∀ p : ↥N.primeFactors, ε k i p.val = δ p)
      (∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ᶠ j in atTop,
        lo * cut (g j) ≤ ((dst (g j)).card : ℝ) ∧ ((dst (g j)).card : ℝ) ≤ hi * cut (g j)) ∧
      1/4 ≤ liminf (fun j => ((harmonicFullEvent cut h dst Z (g j)).card : ℝ) /
        (dst (g j)).card) atTop)) →
    ∀ g : ℕ → ℕ, StrictMono g → (∀ j, 0 < (-1:ℤ)^(g j+2)*D) →
    let count := fun P k => (harmonicSignedClassical N k (U k) P).ncard
    let hit := fun P k => (harmonicClassicalEvent N k D (h k) (U k) P).ncard
    (1/4 ≤ liminf (fun j => (hit (fun _ => True) (g j) : ℝ) /
      count (fun _ => True) (g j)) atTop) ∧
    ∀ δ : ↥N.primeFactors → ℤˣ,
      let P := fun σ : ↥N.primeFactors → ℤˣ => ∀ p, σ p = δ p
      (∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ᶠ j in atTop,
        lo * cut (g j) ≤ (count P (g j) : ℝ) ∧ (count P (g j) : ℝ) ≤ hi * cut (g j)) ∧
      1/4 ≤ liminf (fun j => (hit P (g j) : ℝ) / count P (g j)) atTop) := by
  intro cut Z
  constructor
  · intro k f b hb
    have hf := (cover k f).mpr ⟨b,hb⟩
    obtain ⟨new,ray⟩ := classical k f hf
    have eq := harmonic_packet_unique (a k f) b f new.2.1.2.2.1 hb.2.1.2.2.1
    have uniq (L) (hl : harmonicClassicalTwistRay D b L) : L = J k f :=
      (harmonic_classical_ray_unique hb.2.1 new.2.1 hl ray).2
    refine ⟨⟨J k f,⟨ray.1,?_⟩,uniq⟩,fun L hl neg => (congrFun (uniq L hl) _).trans
      (vanish k f hf neg)⟩
    obtain ⟨c,ser⟩ := ray.2
    refine ⟨c,fun y hy => ?_⟩
    convert ser y hy using 1
    funext m
    rw [eq _ (Nat.succ_pos _)]
  intro bounds g hg pos count hit
  have estimates := bounds g hg pos
  have counts := harmonic_intrinsic_counts hN U forms ε J h cover act
    (fun k f hf => ⟨a k f,(classical k f hf).1.2.1,(classical k f hf).2⟩)
  have identify (P : (↥N.primeFactors → ℤˣ) → Prop) (dst : ℕ → Finset Forms)
      (he : ∀ k f, f ∈ dst k ↔ f ∈ forms k ∧ P (fun p => ε k f p.val)) :
      count P = (fun k => (dst k).card) ∧
      hit P = (fun k => (harmonicFullEvent cut h dst Z k).card) := by
    have eq : (fun i => (forms i).filter (fun f => P (fun p => ε i f p.val))) = dst := by
      ext i f
      exact mem_filter.trans (he i f).symm
    constructor
    · funext k
      have hh := (counts P k).1
      rw [← eq]
      exact (congrArg Set.ncard hh).trans (Set.ncard_coe_Finset _)
    funext k
    have hh := (counts P k).2
    rw [← eq]
    exact (congrArg Set.ncard hh).trans (Set.ncard_coe_Finset _)
  constructor
  · obtain ⟨hc,hh⟩ := identify (fun _ => True) forms (fun _ _ => ⟨fun h => ⟨h,trivial⟩,And.left⟩)
    rw [hc,hh]
    exact estimates.1
  intro δ P
  let dst := fun k => (forms k).filter (fun i => ∀ p : ↥N.primeFactors, ε k i p.val = δ p)
  obtain ⟨hc,hh⟩ := identify P dst (fun _ _ => mem_filter)
  rw [hc,hh]
  exact estimates.2 δ

/-- Restrict the actual operator tuple to any specified set of primes.
For partial overlap, the residual row and a full tuple are different choices
of T and require their own density hypotheses. -/
theorem harmonic_intrinsic_restriction (hN : Squarefree N) (U : ℕ → Submodule ℂ Forms)
    (forms : ℕ → Finset Forms) (ε : ℕ → Forms → ℕ → ℤˣ)
    (J : ℕ → Forms → ℂ → ℂ) (h : ℕ → ℝ)
    (cover : ∀ k f, f ∈ forms k ↔ ∃ b, harmonicClassicalNew N k (U k) f b)
    (act : ∀ k, ∀ f ∈ forms k, harmonicAtkinSigns N k f (ε k f))
    (ray : ∀ k, ∀ f ∈ forms k, ∃ a, harmonicNormalizedCusp N (2*(k+2)) f a ∧
      harmonicClassicalTwistRay D a (J k f))
    (T : Finset ℕ) (sub : T ⊆ N.primeFactors) (δ : ↥T → ℤˣ) (g : ℕ → ℕ) :
    let P := fun σ : ↥N.primeFactors → ℤˣ => (fun p : ↥T => σ ⟨p.val,sub p.property⟩) = δ
    let dst := patternRow forms (fun k f (p : ↥T) => ε k f p.val) δ
    let cut := fun k : ℕ => 2*((k:ℝ)+2)
    let Z := fun k f => J k f ((k:ℂ)+2)
    liminf (fun j => ((harmonicClassicalEvent N (g j) D (h (g j)) (U (g j)) P).ncard : ℝ) /
        (harmonicSignedClassical N (g j) (U (g j)) P).ncard) atTop =
    liminf (fun j => ((harmonicFullEvent cut h dst Z (g j)).card : ℝ) /
        (dst (g j)).card) atTop := by

  intro P dst cut Z
  have transfer (R : (↥N.primeFactors → ℤˣ) → Prop)
      (he : ∀ k f, f ∈ dst k ↔ f ∈ forms k ∧ R (fun p => ε k f p.val)) (k : ℕ) :
      (harmonicSignedClassical N k (U k) R).ncard = (dst k).card ∧
      (harmonicClassicalEvent N k D (h k) (U k) R).ncard =
        (harmonicFullEvent cut h dst Z k).card := by
    have eq : (fun i => (forms i).filter (fun f => R (fun p => ε i f p.val))) = dst := by
      ext i f
      exact mem_filter.trans (he i f).symm
    obtain ⟨hc,hh⟩ := harmonic_intrinsic_counts hN U forms ε J h cover act ray R k
    rw [← eq]
    exact ⟨(congrArg Set.ncard hc).trans (Set.ncard_coe_Finset _),
      (congrArg Set.ncard hh).trans (Set.ncard_coe_Finset _)⟩
  congr 1
  funext j
  obtain ⟨hc,hh⟩ := transfer P (fun i f => by simp only [dst,patternRow,mem_filter,P]) (g j)
  rw [hc,hh]

end QuadraticTwists.Hilbert.Hecke
