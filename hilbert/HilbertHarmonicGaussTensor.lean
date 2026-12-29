import HilbertHarmonicGaussCRT

/-! §22, line 5097. Independent negative shears acting on a multilinear realization. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter
open scoped Classical
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar finitePGLHaar_isHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 250000
variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "m" => finitePGLHaar ℚ
local notation "Ω" => traceVolume (finitePGLHaar ℚ) ν
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) ν)
local notation "R" => traceRight (finitePGLHaar ℚ) ν
local notation "Q" => TraceQuotient ℚ
local notation "Λ" => MonoidHom.range (diagonalPGL ℚ)
local notation "G" => TraceGroup ℚ
open Finset IsDedekindDomain.HeightOneSpectrum
variable {D : ℤ}
local notation "B" => D.natAbs.primeFactors
local notation "M" => rationalModulus D
local notation "C₀" => (fun p => ∏ q ∈ erase B p, M q)
set_option quotPrecheck false
local notation "X" => (∀ p : ↥B, ZMod (M p))
local notation "W" => harmonicRatPlace
local notation "P" => FinitePlace ℚ

def harmonicGaussShear (p : ↥B) (y : ZMod (M p)) : LocalPGL (fieldAt (W p)) :=
  localClass (axisUnit (-(y.val : fieldAt (W p)) / M p))

theorem harmonic_gauss_slots_prod (x : X) (l : List ↥B) (hl : l.Nodup)
    (hall : ∀ p : ↥B, p ∈ l) :
    harmonicGaussSlots x =
      (l.map fun p : ↥B => ttFiniteInsert (W p) (harmonicGaussShear (D:=D) p (x p))).prod := by
  let b := fun p : ↥B => ttFiniteInsert (W p) (harmonicGaussShear (D:=D) p (x p))
  have e (p : ↥B) : harmonicRatNorm (W p) = p :=
    (harmonic_rat_place p (Nat.prime_of_mem_primeFactors p.property)).2
  have a (w : P) (t : List ↥B) (h : ∀ p ∈ t, w ≠ W p) : (t.map b).prod w = 1 := by
    induction t with
    | nil => rfl
    | cons p t ih =>
      rw [List.map_cons,List.prod_cons]
      change ttFiniteInsert (W p) (harmonicGaussShear (D:=D) p (x p)) w * (t.map b).prod w = 1
      rw [tt_finsert_other _ _ (h p (by simp)),ih (fun q hq => h q (by simp [hq])),one_mul]
  have c (p : ↥B) (t : List ↥B) (ht : t.Nodup) (hp : p ∈ t) :
      (t.map b).prod (W p) = harmonicGaussShear (D:=D) p (x p) := by
    have inj (q : ↥B) (he : W p = W q) : p = q :=
      Subtype.ext ((e p).symm.trans ((congrArg harmonicRatNorm he).trans (e q)))
    induction t with
    | nil => simp at hp
    | cons q t ih =>
      rw [List.map_cons,List.prod_cons]
      change ttFiniteInsert (W q) (harmonicGaussShear q (x q)) (W p) *
        (t.map b).prod (W p) = _
      rcases List.mem_cons.mp hp with rfl|hp
      · rw [tt_finsert_same,a _ _ (fun r hr h => (List.nodup_cons.mp ht).1 (inj r h ▸ hr)),mul_one]
      rw [tt_finsert_other _ _ (fun h => (List.nodup_cons.mp ht).1 (inj q h ▸ hp)),
        one_mul,ih (List.nodup_cons.mp ht).2 hp]
  apply Subtype.ext
  funext w
  by_cases h : harmonicRatNorm w ∈ B
  · let p : ↥B := ⟨_,h⟩
    have hs : harmonicGaussSlots x w =
        localClass (axisUnit (-((x p).val : fieldAt w) / M p)) := dif_pos h
    change harmonicGaussSlots x w = (l.map b).prod w
    rw [hs]
    have hn : W p = w := harmonic_rat_inverse w
    exact (show ∀ v : P, W p = v → localClass (axisUnit (-((x p).val : fieldAt v) / M p)) = (l.map b).prod v from
      fun v hv => by subst v; exact (c p l hl (hall p)).symm) w hn
  · exact (show harmonicGaussSlots x w = 1 from dif_neg h).trans
      (a w l fun p _ he => h (by rw [he,e]; exact p.property)).symm

variable {V : ↥D.natAbs.primeFactors → Type*} [∀ p, AddCommMonoid (V p)] [∀ p, Module ℂ (V p)]
    (Φ : MultilinearMap ℂ V (Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) ν)))
    (ρ : ∀ p : ↥D.natAbs.primeFactors, LocalPGL (fieldAt (harmonicRatPlace p)) → V p → V p)

theorem harmonic_gauss_slots_act
    (act : ∀ (p : ↥B) (g : LocalPGL (fieldAt (W p))) (v : ∀ q, V q),
      R (ttFiniteInsert (W p) g,1) (Φ v) =
        Φ (Function.update v p (ρ p g (v p))))
    (v : ∀ q, V q) (x : X) :
    R (harmonicGaussSlots x,1) (Φ v) =
      Φ (fun p : ↥B => ρ p (harmonicGaussShear (D:=D) p (x p)) (v p)) := by
  let b := fun p : ↥B => ttFiniteInsert (W p) (harmonicGaussShear (D:=D) p (x p))
  let u := fun p : ↥B => ρ p (harmonicGaussShear (D:=D) p (x p)) (v p)
  have h (l : List ↥B) (hl : l.Nodup) :
      R ((l.map b).prod,1) (Φ v) = Φ (fun p : ↥B => if p ∈ l then u p else v p) := by
    induction l with
    | nil =>
      change R 1 (Φ v) = _
      simp [traceRight_one]
    | cons p l ih =>
      have e : (((p::l).map b).prod,1) = ((b p,1) : G) * ((l.map b).prod,1) :=
        by rw [List.map_cons,List.prod_cons,Prod.mk_mul_mk,one_mul]
      obtain ⟨hp,hl⟩ := List.nodup_cons.mp hl
      rw [e,traceRight_mul,ih hl]
      unfold b
      rw [act,if_neg hp]
      apply congrArg Φ
      funext q
      by_cases hq : q = p
      · subst q
        simp [u]
      simp [Function.update_of_ne hq,hq]
  rw [harmonic_gauss_slots_prod x univ.toList univ.nodup_toList (by simp)]
  simpa only [mem_toList,mem_univ,if_true] using h univ.toList univ.nodup_toList

theorem harmonic_gauss_tensor [NeZero D.natAbs] [∀ p : ↥B, NeZero (M p)]
    (hD : rationalFundamental D)
    (f : ∀ p, DirichletCharacter ℂ (M p)) (χ : DirichletCharacter ℂ D.natAbs)
    (hv : ∀ j : ℕ, χ j = ∏ p ∈ B, f p j)
    (act : ∀ (p : ↥B) (g : LocalPGL (fieldAt (W p))) (v : ∀ q, V q),
      R (ttFiniteInsert (W p) g,1) (Φ v) =
        Φ (Function.update v p (ρ p g (v p))))
    (N : Ideal (𝓞 ℚ)) (v : ∀ q, V q)
    (lev : ∀ a ∈ KLLevelSet N, R (a,1) (Φ v) = Φ v) :
    harmonicGaussLpVector ν χ (Φ v) = (∏ p ∈ B, f p (C₀ p)) •
      Φ (fun p : ↥B => ∑ y : ZMod (M p), f p y • ρ p (harmonicGaussShear (D:=D) p y) (v p)) := by
  rw [harmonic_gauss_crt ν hD f χ hv N _ lev,
    Φ.map_sum (fun (p : ↥B) (y : ZMod (M p)) => f p y • ρ p (harmonicGaussShear (D:=D) p y) (v p))]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [harmonic_gauss_slots_act ν Φ ρ act v x,
    Φ.map_smul_univ (fun p : ↥B => f p (x p)) (fun p => ρ p (harmonicGaussShear (D:=D) p (x p)) (v p))]

end QuadraticTwists.Hilbert.Hecke
