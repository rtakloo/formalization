import HilbertMobius

/-! §28. Squarefree products of good primes. Identify the support by
prime divisibility rather than by norms. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset QuadraticTwists.Squarefree
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {X : ℝ}

def sf (m : Divisor (Places S X)) := idealIndex (fun q => if m q then 1 else 0)

theorem sf_norm (m : Divisor (Places S X)) :
    (Ideal.absNorm (sf m):ℝ) = index normP m := by
  rw [sf,norm_index]
  exact prod_congr rfl fun q _ => by cases h : m q <;> simp [h]

theorem sf_dvd (q : Places S X) (m : Divisor (Places S X)) :
    q.val ∣ sf m ↔ m q = true := by
  have hq := Ideal.prime_of_isPrime q.property.1 q.property.2.1
  unfold sf idealIndex
  rw [hq.dvd_finset_prod_iff]
  constructor
  · rintro ⟨p,_,hd⟩
    have hz := hq.dvd_of_dvd_pow hd
    have he := (p.property.2.1.isMaximal p.property.1).eq_of_le
      q.property.2.1.ne_top (Ideal.dvd_iff_le.mp hz)
    have h : p = q := Subtype.ext he
    subst p
    by_contra hn
    simp only [if_neg hn,pow_zero] at hd
    exact hq.not_unit (isUnit_of_dvd_one hd)
  · intro h
    exact ⟨q,mem_univ _,by simp [h]⟩

theorem sf_injective : Function.Injective (sf (S:=S) (X:=X)) := by
  intro a d he
  funext q
  apply Bool.eq_iff_iff.mpr
  rw [← sf_dvd,← sf_dvd,he]

theorem sf_rest {a d : Divisor (Places S X)} (h : submask a d) :
    sf a * sf (rest a d) = sf d := by
  unfold sf idealIndex
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun q _ => ?_
  have hg := h q
  cases ha : a q <;> cases hd : d q <;> simp [ha,hd,rest] at hg ⊢

def goodProduct (S : Set (Ideal (𝓞 F))) (X : ℝ) (I : Ideal (𝓞 F)) : Prop :=
  (Ideal.absNorm I:ℝ) ≤ X ∧ ∃ T : Finset (Ideal (𝓞 F)),
    (∀ q ∈ T, q ≠ ⊥ ∧ q.IsPrime ∧ q ∉ S) ∧ I = ∏ q ∈ T, q

theorem product_iff (I : Ideal (𝓞 F)) :
    goodProduct S X I ↔ ∃ m : Divisor (Places S X), index normP m ≤ X ∧ sf m = I := by
  constructor
  · rintro ⟨hi,T,ht,rfl⟩
    have hpos (q) (hq : q ∈ T) : Ideal.absNorm q ≠ 0 :=
      mt Ideal.absNorm_eq_zero_iff.mp (ht q hq).1
    have hb (q) (hq : q ∈ T) : (Ideal.absNorm q:ℝ) ≤ X := by
      have hd := map_dvd Ideal.absNorm (dvd_prod_of_mem (fun x => x) hq)
      have hle := Nat.le_of_dvd (show 0 < Ideal.absNorm (∏ x ∈ T, x) by
        rw [map_prod]; exact prod_pos fun x hx => Nat.pos_of_ne_zero (hpos x hx)) hd
      exact le_trans (by exact_mod_cast hle) hi
    let m : Divisor (Places S X) := fun q => decide (q.val ∈ T)
    have he : sf m = ∏ q ∈ T, q := by
      let t := univ.filter (fun q : Places S X => q.val ∈ T)
      have ht' : t.image Subtype.val = T := by
        ext q
        constructor
        · intro h
          obtain ⟨p,hp,rfl⟩ := mem_image.mp h
          exact (mem_filter.mp hp).2
        · intro h
          let p : Places S X := ⟨q,(ht q h).1,(ht q h).2.1,(ht q h).2.2,hb q h⟩
          exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ p,h⟩,rfl⟩
      conv_rhs => rw [← ht',prod_image (fun _ _ _ _ h => Subtype.ext h)]
      unfold sf idealIndex t
      refine Eq.trans ?_ (prod_filter (s := (univ : Finset (Places S X))) (p := fun q => q.val ∈ T) (f := fun q => q.val)).symm
      refine prod_congr rfl fun q _ => ?_
      by_cases h : q.val ∈ T <;> simp [m,h]
    exact ⟨m,by rwa [← sf_norm,he],he⟩
  · rintro ⟨m,h,rfl⟩
    let t := univ.filter (fun q : Places S X => m q = true)
    refine ⟨by rwa [sf_norm], t.image Subtype.val,?_,?_⟩
    · intro q hq
      obtain ⟨p,_,rfl⟩ := mem_image.mp hq
      exact ⟨p.property.1,p.property.2.1,p.property.2.2.1⟩
    rw [prod_image (fun _ _ _ _ h => Subtype.ext h)]
    unfold sf idealIndex t
    refine Eq.trans ?_ (prod_filter (s := (univ : Finset (Places S X))) (p := fun q => m q = true) (f := fun q => q.val)).symm
    exact prod_congr rfl fun q _ => by cases h : m q <;> simp [h]

end QuadraticTwists.Hilbert.Hecke
