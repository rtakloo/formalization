import QuadraticTwists.MixedLocal
import QuadraticTwists.CrossTransport

/-! Common finite Hecke expansion for two moving quadratic characters. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve.MixedCorrection
open Finset Real

theorem alpha_range (p : ℕ) : (Set.range fun X : Twist => alpha X p).Finite := by
  refine (show ({0,1/√(p:ℝ),-1/√(p:ℝ)} : Set ℝ).Finite by simp).subset ?_
  rintro _ ⟨D,rfl⟩
  by_cases hu : IsUnit (p : ZMod D.q)
  · have h : D.value p ^ 2 = 1 := by
      rw [Twist.value,← MulChar.pow_apply' D.χ (by norm_num : 2 ≠ (0 : ℕ)),
        D.quadratic,MulChar.one_apply hu]
    rcases sq_eq_one_iff.mp h with e|e <;> simp [alpha,e]
  · simp [alpha,Twist.value,D.χ.map_nonunit hu]

abbrev Operator := (ℕ → ℝ) → ℕ → ℝ

theorem finite_act (p : ℕ) (X : ℕ → Twist) {F : ℕ → Operator} (hf : (Set.range F).Finite) :
    (Set.range fun k f => act (X k) p (F k f)).Finite := by
  let op := fun a : ℝ => fun g : Operator => fun f n =>
    (1+a^2) * g f n - a * (g f (p*n) + if p ∣ n then g f (n/p) else 0)
  refine ((alpha_range p).image2 op hf).subset ?_
  rintro _ ⟨k,rfl⟩
  exact ⟨_,⟨X k,rfl⟩,_,⟨k,rfl⟩,rfl⟩

theorem moving_operators (R : ℕ → Pair) {T : Finset ℕ}
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (ht : P ⊆ T) (H : SecondStart.Hecke) :
    ∃ F : ℕ → Operator, (Set.range F).Finite ∧
      (∀ k n, LocalIndex T n → Fixed T (fun f => F k f n)) ∧
      (∀ k i n, 0 < n → F k (eigen (R k).F i) n =
        eigen (R k).F i n * test (Joint.first (R k)) P i * test (Joint.second (R k)) P i) ∧
      (∀ k n, 0 < n → F k (crossCoeff (R k).D₁ (R k).D₂) n =
        surviving (R k).D₁ (R k).D₂ P n * crossCoeff (R k).D₁ (R k).D₂ n) := by
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨fun _ f => f,by simp,fun _ n hn => ⟨{n},fun _ => 1,by simpa using hn,by simp⟩,?_,?_⟩
    · simp [test]
    · simp [surviving]
  | @insert p P ho ih =>
    have hp := hP p (mem_insert_self _ _)
    have hu := ht (mem_insert_self p P)
    have hs : ∀ q ∈ P, Nat.Prime q := fun q hq => hP q (mem_insert_of_mem hq)
    obtain ⟨F,hfin,hF,h₁,h₂⟩ := ih hs ((subset_insert p P).trans ht)
    refine ⟨fun k f => act (R k).D₂ p (act (R k).D₁ p (F k f)),
      finite_act p _ (finite_act p _ hfin),?_,?_,?_⟩
    · exact fun k => fixed_act _ hp hu (F := fun f => act (R k).D₁ p (F k f))
        (fixed_act _ hp hu (F := F k) (hF k))
    · exact fun k i => test_insert _ _ (R k) rfl rfl i H hp ho (h₁ k i)
    · exact fun k => main_insert _ _ hp ho hs (h₂ k)

theorem moving_expansion (R : ℕ → Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    {r : ℕ} (hr : LocalIndex P r) (H : SecondStart.Hecke) :
    ∃ (S : Finset ℕ) (γ : ℕ → ℕ → ℝ) (L G : ℝ), 1 ≤ L ∧ 0 ≤ G ∧
      (∀ s ∈ S, LocalIndex P s ∧ (s:ℝ) ≤ L) ∧
      (∀ k, ∑ s ∈ S, |γ k s| * √(s:ℝ) ≤ G) ∧
      (∀ k i, eigen (R k).F i r * test (Joint.first (R k)) P i * test (Joint.second (R k)) P i =
          ∑ s ∈ S, γ k s * eigen (R k).F i s) ∧
      ∀ k, (∑ s ∈ S, γ k s * crossCoeff (R k).D₁ (R k).D₂ s) =
        if r = 1 then (∏ p ∈ P, (1-alpha (R k).D₁ p*alpha (R k).D₂ p)) else 0 := by
  classical
  obtain ⟨F,hfin,hF,h₁,h₂⟩ := moving_operators R P hp (Subset.refl P) H
  letI := hfin.fintype
  have hx : ∀ u : Set.range F, Fixed P (fun f => u.val f r) := by
    rintro ⟨_,k,rfl⟩
    exact hF k r hr
  unfold Fixed at hx
  choose T c ht hc using hx
  let S := Finset.univ.biUnion T
  let b := fun u s => if s ∈ T u then c u s else 0
  let idx := fun k => (⟨F k,k,rfl⟩ : Set.range F)
  let D := fun u => ∑ s ∈ S, |b u s| * √(s:ℝ)
  have hd (u) : 0 ≤ D u := sum_nonneg fun _ _ => by positivity
  have he (k : ℕ) (f : ℕ → ℝ) : F k f r = ∑ s ∈ S, b (idx k) s * f s := by
    have hsub : T (idx k) ⊆ S := subset_biUnion_of_mem T (mem_univ _)
    simp only [b,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hsub]
    exact hc (idx k) f
  refine ⟨S,fun k => b (idx k),1 + ∑ s ∈ S, (s:ℝ),∑ u, D u,
    le_add_of_nonneg_right (by positivity),sum_nonneg (fun u _ => hd u),?_,?_,?_,?_⟩
  · intro s h
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp h
    exact ⟨ht u s hu,(single_le_sum (f := fun n : ℕ => (n:ℝ)) (fun _ _ => by positivity) h).trans
      (le_add_of_nonneg_left zero_le_one)⟩
  · exact fun k => single_le_sum (f := D) (fun u _ => hd u) (mem_univ (idx k))
  · exact fun k i => (h₁ k i r hr.1).symm.trans (he k _)
  · intro k
    rw [← he,h₂ k r hr.1,surviving]
    by_cases ho : r = 1
    · have hc' : ∀ q ∈ P, ¬q ∣ 1 := fun q hq h => (hp q hq).ne_one (Nat.dvd_one.mp h)
      rw [ho,if_pos hc',if_pos rfl,crossCoeff_one,mul_one]
    · obtain ⟨p,hp',hd'⟩ := Nat.exists_prime_and_dvd ho
      have hn : ¬∀ q ∈ P, ¬q ∣ r := fun h => h p (hr.2 _ hp' hd') hd'
      simp [hn,ho]

end QuadraticTwists.Arithmetic.Sieve.MixedCorrection

namespace QuadraticTwists.Arithmetic.Sieve.CrossTransport
open Filter Topology TraceError Squarefree MixedTransport

theorem local_remainder (R : ℕ → Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    {r : ℕ} (hr : LocalIndex P r)     (A : DoublePoisson.Formula) (H : FirstMoment.External) (hh : SecondStart.Hecke)
    (F : QuadraticTwists.Active.Fourier)
    {δ M a : ℝ} (hd : 0 ≤ δ) (hm : 0 < M) (ha : 0 < a)
    (ha' : a < (1-2*δ)/4)
    (hk : Tendsto (fun k => K (left (R k))) atTop atTop)
    (hi : ∀ᶠ k in atTop, ((R k).D₁.q:ℝ) ≤ M*K (left (R k))^δ)
    (hj : ∀ᶠ k in atTop, ((R k).D₂.q:ℝ) ≤ M*K (left (R k))^δ)
    (w : ∀ k, Divisor (box (Joint.first (R k)) P a).Place → ℝ)
    (v : ∀ k, Divisor (box (Joint.second (R k)) P a).Place → ℝ)
    (hw : ∀ k, onBox (box (Joint.first (R k)) P a) (w k))
    (hv : ∀ k, onBox (box (Joint.second (R k)) P a) (v k)) :
    Tendsto (fun k =>
      let X := box (Joint.first (R k)) P a
      let Y := box (Joint.second (R k)) P a
      mean (R k).F (fun i => eigen (R k).F i r * (X.profileValue (w k) i * Y.profileValue (v k) i)) -
      4*Lproduct (R k)*(if r = 1 then (∏ p ∈ P, (1-alpha (R k).D₁ p*alpha (R k).D₂ p)) else 0) *
        paired X Y (w k) (v k) (kernel (R k)) / (4*X.normalizer*Y.normalizer)) atTop (𝓝 0) := by
  obtain ⟨S,γ,L,G,hL,hG,hs,hγ,he,hc⟩ := MixedCorrection.moving_expansion R P hp hr hh
  have ht := spectral_remainder R P S γ hG (Eventually.of_forall hγ) A H hh F hd hm ha ha'
    hL hk hi hj w v hw hv (fun k i => eigen (R k).F i r) hs he
  simpa only [hc] using ht

/-- The nonconstant local modes of (20.4) vanish even without zero exclusion. -/
theorem nonconstant (R : ℕ → Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    {r : ℕ} (hr : LocalIndex P r)     (A : DoublePoisson.Formula) (H : FirstMoment.External) (hh : SecondStart.Hecke)
    (F : QuadraticTwists.Active.Fourier)
    {δ M a : ℝ} (hd : 0 ≤ δ) (hm : 0 < M) (ha : 0 < a)
    (ha' : a < (1-2*δ)/4)
    (hk : Tendsto (fun k => K (left (R k))) atTop atTop)
    (hi : ∀ᶠ k in atTop, ((R k).D₁.q:ℝ) ≤ M*K (left (R k))^δ)
    (hj : ∀ᶠ k in atTop, ((R k).D₂.q:ℝ) ≤ M*K (left (R k))^δ)
    (w : ∀ k, Divisor (box (Joint.first (R k)) P a).Place → ℝ)
    (v : ∀ k, Divisor (box (Joint.second (R k)) P a).Place → ℝ)
    (hw : ∀ k, onBox (box (Joint.first (R k)) P a) (w k))
    (hv : ∀ k, onBox (box (Joint.second (R k)) P a) (v k))
    (hne : r ≠ 1) :
    Tendsto (fun k =>
      let X := box (Joint.first (R k)) P a
      let Y := box (Joint.second (R k)) P a
      mean (R k).F (fun i => eigen (R k).F i r * (X.profileValue (w k) i * Y.profileValue (v k) i)))
      atTop (𝓝 0) := by
  simpa only [if_neg hne,mul_zero,zero_mul,zero_div,sub_zero] using
    local_remainder R P hp hr A H hh F hd hm ha ha' hk hi hj w v hw hv

end QuadraticTwists.Arithmetic.Sieve.CrossTransport
