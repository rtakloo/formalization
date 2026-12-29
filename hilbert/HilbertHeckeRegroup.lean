import HilbertTTError

/-! §28. Reindex a finite collection of common-divisor terms,
preserving multiplicities at equal norms and at equal Hecke ideals. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset NumberField Real
open scoped Classical
variable {F : Type} [Field F]
local notation "I" => Ideal (𝓞 F)
local notation "N" => Ideal.absNorm

def factorOut (d a : I) := if h : d ∣ a then Classical.choose h else 0

theorem factor_spec {d a : I} (h : d ∣ a) : d * factorOut d a = a := by
  rw [factorOut,dif_pos h]
  exact (Classical.choose_spec h).symm

def reducedPair (z : (I × I) × I) :=
  (factorOut z.2 z.1.1, factorOut z.2 z.1.2)

def traceIndex (p : I × I) := p.1*p.2

def reducedTerms (s : Finset ((I × I) × I)) :=
  s.image fun z => (reducedPair z,z.2)

def factorPairs (s : Finset ((I × I) × I)) (m : I) :=
  ((reducedTerms s).image Prod.fst).filter (fun p => traceIndex p = m)

def commonFactors (s : Finset ((I × I) × I)) (p : I × I) :=
  ((reducedTerms s).filter fun z => z.1 = p).image Prod.snd

theorem regroup (s : Finset ((I × I) × I)) (ms : Finset I)
    (hd : ∀ z ∈ s, z.2 ∣ z.1.1 ∧ z.2 ∣ z.1.2)
    (hm : ∀ z ∈ s, traceIndex (reducedPair z) ∈ ms)
    (w : I → I → I → ℝ) :
    (∑ z ∈ s, w z.1.1 z.1.2 (traceIndex (reducedPair z))) =
    ∑ m ∈ ms, ∑ p ∈ factorPairs s m, ∑ d ∈ commonFactors s p, w (d*p.1) (d*p.2) m := by
  let T := reducedTerms s
  let P := T.image Prod.fst
  have hx : ∀ p ∈ P, traceIndex p ∈ ms := by
    intro p h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact hm y hy
  let f := fun p : I × I => ∑ d ∈ commonFactors s p, w (d*p.1) (d*p.2) (traceIndex p)
  have e : (∑ p ∈ P, f p) =
      ∑ m ∈ ms, ∑ p ∈ factorPairs s m, ∑ d ∈ commonFactors s p, w (d*p.1) (d*p.2) m := by
    rw [← sum_fiberwise_of_maps_to hx f]
    refine sum_congr rfl fun m _ => sum_congr rfl fun p hp => ?_
    unfold f
    rw [(mem_filter.mp hp).2]
  rw [← e]
  let g := fun z : (I × I) × I => w (z.2*z.1.1) (z.2*z.1.2) (traceIndex z.1)
  have eg : ∑ z ∈ T, g z = ∑ p ∈ P, f p := by
    rw [← sum_fiberwise_of_maps_to (s := T) (t := P) (g := Prod.fst)
      (fun _ h => mem_image_of_mem _ h) g]
    refine sum_congr rfl fun p _ => ?_
    unfold f commonFactors
    rw [sum_image]
    · refine sum_congr rfl fun z hz => ?_
      unfold g
      rw [(mem_filter.mp hz).2]
    · exact fun x hx y hy h => Prod.ext
        ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) h
  rw [← eg]
  have back (z) (hz : z ∈ s) :
      (z.2*(reducedPair z).1,z.2*(reducedPair z).2) = z.1 :=
    Prod.ext (factor_spec (hd z hz).1) (factor_spec (hd z hz).2)
  unfold T reducedTerms
  rw [sum_image]
  · refine sum_congr rfl fun z hz => ?_
    simp only [g,reducedPair,factor_spec (hd z hz).1,factor_spec (hd z hz).2]
  · intro x hx y hy he
    have e := congrArg (fun z : (I × I) × I => (z.2*z.1.1,z.2*z.1.2)) he
    exact Prod.ext ((back x hx).symm.trans (e.trans (back y hy))) (Prod.mk.inj he).2

theorem regroup_bound [NumberField F] (s : Finset ((I × I) × I)) (ms : Finset I)
    (hd : ∀ z ∈ s, z.2 ∣ z.1.1 ∧ z.2 ∣ z.1.2)
    (hm : ∀ z ∈ s, traceIndex (reducedPair z) ∈ ms)
    (x E : I → ℝ) {D T H Q : ℝ} (hD : 0 ≤ D) (ht : 0 ≤ T) (hh : 0 ≤ H)
    (hp : ∀ m ∈ ms, ((factorPairs s m).card:ℝ) ≤ T)
    (hs : ∀ m ∈ ms, ∀ p ∈ factorPairs s m, (∑ d ∈ commonFactors s p, 1/(N d:ℝ)) ≤ H)
    (hx : ∀ z ∈ s, |x z.1.1| ≤ D ∧ |x z.1.2| ≤ D)
    (hq : (∑ m ∈ ms, |E m|/√(N m:ℝ)) ≤ Q) :
    |∑ z ∈ s, x z.1.1 * x z.1.2 / (√(N z.1.1:ℝ) * √(N z.1.2:ℝ)) *
      E (traceIndex (reducedPair z))| ≤ T * (H * (D^2 * Q)) := by
  rw [regroup s ms hd hm (fun a b m => x a*x b/(√(N a:ℝ)*√(N b:ℝ))*E m)]
  refine tt_error ms (factorPairs s) (fun _ => commonFactors s) x E hD ht hh hp
    (fun _ _ _ h => (mem_filter.mp h).2) hs ?_ hq
  intro m _ p _ d h
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  have hz0 := (mem_filter.mp hz).1
  have ep := (mem_filter.mp hz).2
  subst p
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz0
  simpa only [reducedPair,factor_spec (hd y hy).1,factor_spec (hd y hy).2] using hx y hy

end QuadraticTwists.Hilbert.Hecke
