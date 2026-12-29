import HilbertMellinClass

/-! The manuscript, v1.tex §29, lines 6841–6878. Quadratic twists, including self-twists.
The principal-series conductor sum (Schmidt §1.2, conductor table)
is required for the spherical twisted pair outside E.
The finite square-class quotients and the finite narrow ray quotient
are arithmetic inputs. A self-twist can index the inducing extension,
but does not specify its inducing character. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset
open scoped Classical
set_option maxHeartbeats 1000000

/-- Record the two possible values on representatives of a finite quotient. -/
theorem adjoint_quadratic_list {G R : Type} [CommGroup G] [CommGroup R] [Fintype R]
    (π : G →* R) (hp : Function.Surjective π) :
    ∃ X : Finset (G →* ℂˣ), X.card ≤ 2 ^ Fintype.card R ∧
      ∀ χ, χ ∈ X ↔ (∀ x, χ x ^ 2 = 1) ∧ ∀ x, π x = 1 → χ x = 1 := by
  let A := {χ : G →* ℂˣ // (∀ x, χ x ^ 2 = 1) ∧ ∀ x, π x = 1 → χ x = 1}
  let r := Function.surjInv hp
  have hr : Function.RightInverse r π := Function.rightInverse_surjInv hp
  let code := fun χ : A => fun t : R => decide (χ.val (r t) = 1)
  have rep (χ : A) (x : G) : χ.val x = χ.val (r (π x)) := by
    have h := χ.property.2 (x / r (π x)) (by rw [map_div,hr,div_self'])
    rwa [map_div,div_eq_one] at h
  have neg (χ : A) (x : G) (h : χ.val x ≠ 1) : (χ.val x : ℂ) = -1 := by
    have e : (χ.val x : ℂ)^2 = 1 := by simpa using congrArg Units.val (χ.property.1 x)
    exact (sq_eq_one_iff.mp e).resolve_left (fun he => h (Units.ext he))
  have inj : Function.Injective code := by
    intro χ ψ h
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    rw [rep χ x,rep ψ x]
    have he : χ.val (r (π x)) = 1 ↔ ψ.val (r (π x)) = 1 := by
      simpa only [code,decide_eq_decide] using congrFun h (π x)
    by_cases hx : χ.val (r (π x)) = 1
    · exact hx.trans (he.mp hx).symm
    exact Units.ext ((neg χ _ hx).trans (neg ψ _ (mt he.mpr hx)).symm)
  letI : Fintype A := Fintype.ofInjective code inj
  refine ⟨univ.image (fun χ : A => χ.val),?_,?_⟩
  · refine card_image_le.trans ?_
    rw [card_univ]
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective code inj
  intro χ
  constructor
  · intro h
    obtain ⟨ψ,_,rfl⟩ := mem_image.mp h
    exact ψ.property
  exact fun h => mem_image.mpr ⟨⟨χ,h⟩,mem_univ _,rfl⟩

/-- Finiteness of square classes makes the conductor bound simultaneous
for every quadratic local character, even at dyadic places. -/
theorem adjoint_square_class_depth {G R : Type} [CommGroup G] [CommGroup R] [Fintype R]
    (π : G →* R) (hp : Function.Surjective π) (hs : ∀ x, π x = 1 → ∃ y, x = y^2)
    (cond : (G →* ℂˣ) → ℕ) :
    ∃ m : ℕ, ∀ ν : G →* ℂˣ, (∀ x, ν x ^ 2 = 1) → cond ν ≤ m := by
  obtain ⟨X,_,hX⟩ := adjoint_quadratic_list π hp
  refine ⟨X.sup cond,fun ν hν => le_sup (f:=cond) ((hX ν).mpr ⟨hν,?_⟩)⟩
  intro x hx
  obtain ⟨y,rfl⟩ := hs x hx
  rw [map_pow,hν]

/-- A spherical target forces each twisted inducing character to have
conductor zero. Cancelling the first original unramified character
then suffices on the whole unit group. -/
theorem adjoint_twist_unramified {G : Type} [CommGroup G]
    (U : Set G) (cond : (G →* ℂˣ) → ℕ)
    (hcond : ∀ χ, cond χ = 0 ↔ ∀ u ∈ U, χ u = 1)
    (ν μ₁ μ₂ : G →* ℂˣ) (h₁ : cond μ₁ = 0) (h₂ : cond μ₂ = 0)
    (ht : cond (μ₁ * ν) + cond (μ₂ * ν) = 0) :
    cond ν = 0 ∧ cond (μ₁ * ν) = cond ν ∧ cond (μ₂ * ν) = cond ν := by
  have h (μ : G →* ℂˣ) (hμ : cond μ = 0) (hν : cond (μ * ν) = 0) : cond ν = 0 := by
    apply (hcond ν).mpr
    intro u hu
    have e := (hcond _).mp hν u hu
    rwa [MonoidHom.mul_apply,(hcond μ).mp hμ u hu,one_mul] at e
  obtain ⟨u,v⟩ := Nat.add_eq_zero_iff.mp ht
  exact ⟨h μ₁ h₁ u,u.trans (h μ₁ h₁ u).symm,v.trans (h μ₂ h₂ v).symm⟩

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "P" => FinitePlace F
local notation "U" => AdeleRing (𝓞 F) F

def adjointRayUnit (w : P) (m : ℕ) (u : (fieldAt w)ˣ) : Prop :=
  ‖u.val‖ = 1 ∧ ‖u.val - 1‖ ≤ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)⁻¹)^m

/-- A single finite list for all rows of F347. The quotient hypothesis
only concerns the prescribed ray units, with positivity at infinity.
The local and global character compatibility is needed only on idèles
positive at every real place. -/
theorem adjoint_twist_list (E : Finset P)
    (cond : ∀ w : P, ((fieldAt w)ˣ →* ℂˣ) → ℕ)
    (hc0 : ∀ w ν, cond w ν = 0 ↔ ∀ u, adjointRayUnit w 0 u → ν u = 1)
    (hc : ∀ w ν, (∀ x, ν x ^ 2 = 1) → ∀ m, cond w ν ≤ m →
      ∀ u, adjointRayUnit w m u → ν u = 1)
    (sq : ∀ w ∈ E, ∃ (R : Type) (_ : CommGroup R) (_ : Fintype R)
      (π : (fieldAt w)ˣ →* R), Function.Surjective π ∧ ∀ x, π x = 1 → ∃ y, x = y^2)
    (ray : ∀ m : P → ℕ, (∀ w ∉ E, m w = 0) →
      ∃ (R : Type) (_ : CommGroup R) (_ : Fintype R) (π : mellinClass F →* R),
        Function.Surjective π ∧ ∀ x, π x = 1 → ∃ y : Uˣ,
          (y : mellinClass F) = x ∧ (∀ v, 0 < (mellinRealUnit v y).val) ∧
          ∀ w, adjointRayUnit w (m w) (mellinFiniteUnit w y)) :
    ∃ (X : Finset (mellinClass F →* ℂˣ)) (m : P → ℕ),
      (∀ w ∉ E, m w = 0) ∧ (1 : mellinClass F →* ℂˣ) ∈ X ∧
      ∀ (χ : mellinClass F →* ℂˣ) (ν : ∀ w : P, (fieldAt w)ˣ →* ℂˣ),
      (∀ x, χ x ^ 2 = 1) → (∀ w x, ν w x ^ 2 = 1) →
      (∀ y : Uˣ, (∀ v, 0 < (mellinRealUnit v y).val) →
        χ (y : mellinClass F) = ∏ᶠ w, ν w (mellinFiniteUnit w y)) →
      (∀ w ∉ E, ∃ μ₁ μ₂, cond w μ₁ = 0 ∧ cond w μ₂ = 0 ∧
        cond w (μ₁ * ν w) + cond w (μ₂ * ν w) = 0) →
      (∀ w, cond w (ν w) ≤ m w) ∧ χ ∈ X := by
  have depth (w : P) : ∃ m : ℕ, (w ∉ E → m = 0) ∧
      (w ∈ E → ∀ ν : (fieldAt w)ˣ →* ℂˣ, (∀ x, ν x ^ 2 = 1) → cond w ν ≤ m) := by
    by_cases hw : w ∈ E
    · obtain ⟨R,gr,fr,π,hp,hs⟩ := sq w hw
      obtain ⟨m,hm⟩ := adjoint_square_class_depth π hp hs (cond w)
      exact ⟨m,fun h => (h hw).elim,fun _ => hm⟩
    exact ⟨0,fun _ => rfl,fun h => (hw h).elim⟩
  choose m hm using depth
  obtain ⟨R,gr,fr,π,hp,hr⟩ := ray m (fun w => (hm w).1)
  obtain ⟨X,_,hX⟩ := adjoint_quadratic_list (G:=mellinClass F) (R:=R) π hp
  refine ⟨X,m,fun w => (hm w).1,(hX 1).mpr (by simp),?_⟩
  intro χ ν hχ hν prod pair
  have bound (w : P) : cond w (ν w) ≤ m w := by
    by_cases hw : w ∈ E
    · exact (hm w).2 hw _ (hν w)
    obtain ⟨μ₁,μ₂,h₁,h₂,ht⟩ := pair w hw
    rw [(hm w).1 hw]
    exact (adjoint_twist_unramified {u | adjointRayUnit w 0 u} (cond w) (hc0 w)
      _ _ _ h₁ h₂ ht).1.le
  refine ⟨bound,(hX χ).mpr ⟨hχ,?_⟩⟩
  intro x hx
  obtain ⟨y,rfl,hpos,hy⟩ := hr x hx
  rw [prod y hpos]
  exact finprod_eq_one_of_forall_eq_one fun w => hc w _ (hν w) _ (bound w) _ (hy w)

/-- The extension labels attached to nontrivial self-twists have a
strictly smaller bound than the full twist list. No such assertion is
made for inducing characters over these extensions. -/
theorem adjoint_self_twist_extensions {G ι Λ : Type} [CommGroup G]
    (X : Finset (G →* ℂˣ)) (h1 : 1 ∈ X) (Ω : Finset ι)
    (tw : (G →* ℂˣ) → ι → ι) (ext : (G →* ℂˣ) → Λ)
    (D : Finset ι) (field : ι → Λ)
    (h : ∀ i ∈ D, i ∈ Ω ∧ ∃ χ ∈ X, χ ≠ 1 ∧ tw χ i = i ∧ field i = ext χ) :
    let self := X.filter fun χ => χ ≠ 1 ∧ ∃ i ∈ Ω, tw χ i = i
    (D.image field).card ≤ self.card ∧ self.card < X.card := by
  intro self
  have sub : D.image field ⊆ self.image ext := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨hi',χ,hχ,hne,he,hf⟩ := h i hi
    exact mem_image.mpr ⟨χ,mem_filter.mpr ⟨hχ,hne,i,hi',he⟩,hf.symm⟩
  exact ⟨(card_le_card sub).trans card_image_le,
    card_lt_card ⟨filter_subset _ _,fun e => (mem_filter.mp (e h1)).2.1 rfl⟩⟩

omit [IsTotallyReal F] in
/-- The conductor cap on a family member controls the inducing character
over a chosen quadratic extension (Gelbart–Jacquet §3.7 and Schmidt
Theorem 2.3.2 as cited in the manuscript). The alternatives record the split, regular nonsplit and
norm-induced conductor laws, respectively. The last uses the local
norm-filtration estimate as input. -/
theorem adjoint_inducing_conductor (E : Finset P) (level chi rep : P → ℕ)
    (hin : ∀ w ∈ E, rep w ≤ level w + 2 * chi w)
    (hout : ∀ w ∉ E, rep w = 0)
    {W : Type} (below : W → P) (xi : W → ℕ)
    (law : ∀ u, let w := below u
                (∃ b, rep w = xi u + b) ∨
                (∃ f δ : ℕ, 1 ≤ f ∧ rep w = f * xi u + δ) ∨
                (∃ m b : ℕ, rep w = m + b ∧ xi u ≤ 2*m)) :
    ∀ u, xi u ≤ if below u ∈ E then 2 * (level (below u) + 2 * chi (below u)) else 0 := by
  intro u
  have h : xi u ≤ 2 * rep (below u) := by
    rcases law u with ⟨b,hb⟩ | ⟨f,δ,hf,hδ⟩ | ⟨m,b,hb,hm⟩
    · omega
    · have hx := Nat.mul_le_mul_right (xi u) hf
      omega
    · omega
  split_ifs with hu
  · exact h.trans (Nat.mul_le_mul_left 2 (hin _ hu))
  simpa [hout _ hu] using h

end QuadraticTwists.Hilbert.Hecke
