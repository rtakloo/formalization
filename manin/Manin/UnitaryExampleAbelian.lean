import Manin.UnitaryExampleTrace
import Mathlib.Algebra.Polynomial.Roots

/-! Example 9.4. The product law forces an additive character to
ignore the central coordinate. Polynomiality on scalar lines then
gives linearity over the base field in characteristic zero. -/
namespace Manin

variable {F K : Type*} [Field F] [Field K]

theorem unitary_example_abelian [CharZero K] (σ : K ≃+* K)
    (hs : Function.Involutive σ) (f : Matrix (Fin 3) (Fin 3) K → F)
    (hm : ∀ x y u v, σ u = -u → σ v = -v →
      f (unitaryExampleExp σ x u * unitaryExampleExp σ y v) =
        f (unitaryExampleExp σ x u) + f (unitaryExampleExp σ y v)) :
    ∃ l : K →+ F, ∀ x u, σ u = -u → f (unitaryExampleExp σ x u) = l x := by
  have h0 : σ 0 = -0 := by simp
  have h (x y u v) (hu : σ u = -u) (hv : σ v = -v) :
      f (unitaryExampleExp σ (x+y) (u+v+(y*σ x-x*σ y)/2)) =
        f (unitaryExampleExp σ x u) + f (unitaryExampleExp σ y v) := by
    rw [← unitary_example_bch]
    exact hm x y u v hu hv
  have hf (x u) (hu : σ u = -u) :
      f (unitaryExampleExp σ x u) =
        f (unitaryExampleExp σ x 0) + f (unitaryExampleExp σ 0 u) := by
    simpa using h x 0 0 u h0 hu
  have hc (u) (hu : σ u = -u) : f (unitaryExampleExp σ 0 u) = 0 := by
    obtain ⟨x,y,he⟩ := (unitary_example_bracket_range σ hs u).mpr hu
    have hr : 0+u+(x*σ y-y*σ x)/2 = 0+0+(y*σ x-x*σ y)/2 := by rw [← he]; ring
    have hp := h y x 0 u h0 hu
    rw [add_comm y x,hr,h x y 0 0 h0 h0,add_comm (f (unitaryExampleExp σ x 0)),
      hf x u hu] at hp
    exact (add_left_cancel (show f (unitaryExampleExp σ x 0) +
      f (unitaryExampleExp σ 0 u) = f (unitaryExampleExp σ x 0) + 0 from
        (add_left_cancel hp).symm.trans (add_zero _).symm))
  have he (x u) (hu : σ u = -u) :
      f (unitaryExampleExp σ x u) = f (unitaryExampleExp σ x 0) := by
    rw [hf x u hu,hc u hu,add_zero]
  have ha (x y) : f (unitaryExampleExp σ (x+y) 0) =
      f (unitaryExampleExp σ x 0) + f (unitaryExampleExp σ y 0) := by
    have hu : σ (0+0+(y*σ x-x*σ y)/2) = -(0+0+(y*σ x-x*σ y)/2) := by
      rw [zero_add,zero_add,map_div₀,unitary_example_bracket_trace σ hs,map_ofNat,neg_div]
    exact (he _ _ hu).symm.trans (h x y 0 0 h0 h0)
  exact ⟨{ toFun := fun x => f (unitaryExampleExp σ x 0)
           map_zero' := hc 0 h0
           map_add' := ha },he⟩

variable [Algebra F K] [CharZero F]

theorem unitary_example_linearity (l : K →+ F) (x : K)
    (hp : ∃ p : Polynomial F, ∀ t : F, l (t • x) = p.eval t) (t : F) :
    l (t • x) = t • l x := by
  obtain ⟨p,hp⟩ := hp
  have he : p = Polynomial.X * Polynomial.C (l x) := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hi : (Set.range fun n : ℕ => (n : F)).Infinite :=
      Set.infinite_range_of_injective (Nat.cast_injective (R := F))
    apply hi.mono
    rintro _ ⟨n,rfl⟩
    change p.eval (n : F) = (Polynomial.X * Polynomial.C (l x)).eval (n : F)
    rw [← hp,Nat.cast_smul_eq_nsmul,map_nsmul,nsmul_eq_mul,Polynomial.eval_mul,
      Polynomial.eval_X,Polynomial.eval_C]
  rw [hp,he,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,smul_eq_mul]

theorem unitary_example_hom_trace [Algebra.IsQuadraticExtension F K]
    (σ : K ≃ₐ[F] K) (hσ : σ ≠ 1) (f : Matrix (Fin 3) (Fin 3) K → F)
    (hm : ∀ x y u v, σ u = -u → σ v = -v →
      f (unitaryExampleExp σ.toRingEquiv x u * unitaryExampleExp σ.toRingEquiv y v) =
        f (unitaryExampleExp σ.toRingEquiv x u) + f (unitaryExampleExp σ.toRingEquiv y v))
    (hp : ∀ x, ∃ p : Polynomial F, ∀ t : F,
      f (unitaryExampleExp σ.toRingEquiv (t • x) 0) = p.eval t)
    (hn : ∃ x u, σ u = -u ∧ f (unitaryExampleExp σ.toRingEquiv x u) ≠ 0) :
    ∃! c : K, c ≠ 0 ∧ ∀ x u, σ u = -u →
      f (unitaryExampleExp σ.toRingEquiv x u) = Algebra.trace F K (c*x) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨l,hl⟩ := unitary_example_abelian σ.toRingEquiv (unitary_example_involution σ hσ) f hm
  have h0 : σ.toRingEquiv 0 = -0 := by simp
  have hpol (x : K) : ∃ p : Polynomial F, ∀ t : F, l (t • x) = p.eval t := by
    obtain ⟨p,hp⟩ := hp x
    exact ⟨p,fun t => (hl _ 0 h0).symm.trans (hp t)⟩
  let L : K →ₗ[F] F := {
    toFun := l
    map_add' := l.map_add
    map_smul' := fun t x => unitary_example_linearity l x (hpol x) t }
  obtain ⟨c,hc,hu⟩ := unitary_example_trace_pairing L
  have he (x u) (h : σ u = -u) :
      f (unitaryExampleExp σ.toRingEquiv x u) = Algebra.trace F K (c*x) :=
    (hl x u h).trans (hc x)
  refine ⟨c,⟨?_,he⟩,fun d hd => hu d (fun x => (hl x 0 h0).symm.trans (hd.2 x 0 h0))⟩
  intro hz
  obtain ⟨x,u,h,hne⟩ := hn
  exact hne (by rw [he x u h,hz,zero_mul,map_zero])

end Manin
