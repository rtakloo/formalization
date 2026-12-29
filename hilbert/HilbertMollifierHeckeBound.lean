import HilbertMollifierCoefficientBound
import HilbertMollifierEulerIdentify
import HilbertWWDivisor

/-! §28, lines 6522–6528. The absolute coefficient at a fixed ideal m
counts distinct ordered factorizations and a reciprocal sum for each.
Use the full prime set up to Nm for the factorization count. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {X : ℝ}
local notation "I" => Ideal (𝓞 F)
local notation "N" => Ideal.absNorm

theorem pair_count (s : Finset ((I × I) × I)) {m : I} (hm : m ≠ 0)
    {e : ℝ} (he : 0 < e) :
    ((factorPairs s m).card : ℝ) ≤ divisorCost F e * (N m : ℝ)^e := by
  let k := heckeExponents (S:=∅) (K:=(N m:ℝ)) m
  have hn := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hm)
  have hk : idealIndex k = m := full_index (by exact_mod_cast hn) le_rfl (by simp)
  let P := Places (F:=F) ∅ (N m:ℝ)
  let A := ∀ j : P, Fin (k j + 1)
  let f (a : A) := idealIndex (S:=∅) (X:=(N m:ℝ)) (fun j => (a j).val)
  have hcard : (factorPairs s m).card ≤ (univ.image f).card := by
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p hp
      have h : p.1 * p.2 = m := (mem_filter.mp hp).2
      have h0 : p.1 ≠ 0 := fun h' => hm (by rw [← h,h',zero_mul])
      have hd : p.1 ∣ m := ⟨p.2,h.symm⟩
      let r := heckeExponents (S:=∅) (K:=(N m:ℝ)) p.1
      have hr : idealIndex r = p.1 := full_index
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp h0))
        (by exact_mod_cast Nat.le_of_dvd hn (map_dvd Ideal.absNorm hd)) (by simp)
      have hle := (idealIndex_dvd r k).mp (by rwa [hr,hk])
      exact mem_image.mpr ⟨fun j => ⟨r j,Nat.lt_succ_of_le (hle j)⟩,mem_univ _,hr⟩
    · intro p hp q hq heq
      have h : p.1 * p.2 = m := (mem_filter.mp hp).2
      have h' : q.1 * q.2 = m := (mem_filter.mp hq).2
      have h0 : q.1 ≠ 0 := fun hz => hm (by rw [← h',hz,zero_mul])
      rw [heq] at h
      exact Prod.ext heq (mul_left_cancel₀ h0 (h.trans h'.symm))
  have ht := divisor_global he k
  rw [hk] at ht
  refine le_trans ?_ ht
  have ha : (factorPairs s m).card ≤ Nat.card A := by
    rw [Nat.card_eq_fintype_card,← card_univ]
    exact hcard.trans card_image_le
  unfold A at ha
  rw [Nat.card_pi] at ha
  simp only [Nat.card_eq_fintype_card,Fintype.card_fin] at ha
  exact_mod_cast ha

def squareTriples (S : Set I) (X : ℝ) := triples (eligible S X) (eligible S X)

theorem common_eligible (p : I × I) {d : I}
    (hd : d ∈ commonFactors (squareTriples S X) p) :
    d ∈ eligible S X ∧ d*p.1 ∈ eligible S X ∧ d*p.2 ∈ eligible S X := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
  have hz0 := (mem_filter.mp hz).1
  have ep := (mem_filter.mp hz).2
  subst p
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz0
  obtain ⟨hy,h1,h2⟩ := mem_filter.mp hy
  obtain ⟨hab,hd⟩ := mem_product.mp hy
  simpa only [reducedPair,factor_spec h1,factor_spec h2] using And.intro hd (mem_product.mp hab)

def squareAbsCoeff (S : Set I) (X : ℝ) (x : I → ℝ) (m : I) :=
  ∑ p ∈ factorPairs (squareTriples S X) m, ∑ d ∈ commonFactors (squareTriples S X) p,
    |x (d*p.1) * x (d*p.2) / (√(N (d*p.1):ℝ) * √(N (d*p.2):ℝ))|

theorem square_abs_bound {x : I → ℝ} {D e : ℝ} (he : 0 < e) (hd : 0 ≤ D)
    (hx : ∀ a ∈ eligible S X, |x a| ≤ D) {m : I} (hm : m ≠ 0) :
    squareAbsCoeff S X x m ≤ divisorCost F e * (N m : ℝ)^e *
      (reciprocalAway (F:=F) ∅ X * (D^2 / √(N m : ℝ))) := by
  have hn : 0 ≤ reciprocalAway (F:=F) ∅ X := sum_nonneg fun _ _ => by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pair_count (squareTriples S X) hm he)
    (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  have hs : commonFactors (squareTriples S X) p ⊆ awayIdeals (F:=F) ∅ X := by
    intro d hd
    obtain ⟨u,hu,rfl⟩ := (product_iff d).mp ((eligible_iff d).mp (common_eligible p hd).1)
    refine (awayIdeals_mem _).mpr ⟨?_,by rwa [sf_norm],by simp⟩
    unfold sf idealIndex
    exact prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ j.property.1
  have hr : (∑ d ∈ commonFactors (squareTriples S X) p, 1/(N d:ℝ)) ≤
      reciprocalAway (F:=F) ∅ X := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun d h => ?_
  obtain ⟨_,ha,hb⟩ := common_eligible p h
  rw [hecke_denominator d _ _ m (mem_filter.mp hp).2,abs_div,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (N d:ℝ) * √(N m:ℝ))]
  refine (div_le_div_of_nonneg_right (mul_le_mul (hx _ ha) (hx _ hb) (abs_nonneg _) hd)
    (by positivity)).trans_eq ?_
  simp only [div_eq_mul_inv,mul_inv_rev,sq]
  ring

theorem square_abs_regroup (S : Set I) (X : ℝ) (x E : I → ℝ) :
    (∑ a ∈ eligible S X, ∑ b ∈ eligible S X,
      ∑ d ∈ (eligible S X).filter (fun d => d ∣ a ∧ d ∣ b),
        |x a * x b / (√(N a:ℝ)*√(N b:ℝ))| * E (factorOut d a * factorOut d b)) =
    ∑ m ∈ (squareTriples S X).image (fun z => traceIndex (reducedPair z)),
      squareAbsCoeff S X x m * E m := by
  let w := fun a b m : I => |x a * x b / (√(N a:ℝ)*√(N b:ℝ))| * E m
  rw [common_divisors (eligible S X) (eligible S X) w]
  refine Eq.trans (regroup (squareTriples S X)
    ((squareTriples S X).image (fun z => traceIndex (reducedPair z)))
    (fun _ h => (mem_filter.mp h).2) (fun _ h => mem_image_of_mem _ h) w) ?_
  simp only [squareAbsCoeff,sum_mul,w]

end QuadraticTwists.Hilbert.Hecke
