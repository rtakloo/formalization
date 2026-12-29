import HilbertPacketIntegral

/-! §24. The finite test kills the complement of its cylinder.
A matrix coefficient need only be evaluated with the omitted
coordinates set to one when the right vector is fixed there.
No factorization of the representation is assumed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset
open scoped Classical InnerProductSpace
variable {F : Type} [Field F] [NumberField F]
    {S : Set (Ideal (𝓞 F))} {K : ℝ}
    (E : Finset (FinitePlace F)) (t : LocalTests F) (r : Places S K → ℕ)
local notation "T" => packetPlaces E S K

theorem finite_test_outside {x : FinitePGL F} (hx : x ∉ finiteCylinder T) :
    finitePGLTest r E t x = 0 := by
  change x ∉ restrictedWindow unitAt T at hx
  exact (restricted_finprod (pgl_factor_omitted r E t) x).trans (Set.indicator_of_not_mem hx _)

theorem finite_test_truncate (b : FinitePGL F → ℂ)
    (hi : ∀ x, ∀ k ∈ omittedUnits T, b (x*k) = b x) (x : FinitePGL F) :
    finitePGLTest r E t x * b x = finitePGLTest r E t x * b (finiteTruncate T x) := by
  by_cases hx : x ∈ finiteCylinder T
  · exact congrArg (finitePGLTest r E t x * ·) (omitted_invariant T b hi x hx)
  rw [finite_test_outside E t r hx,zero_mul,zero_mul]

theorem finite_matrix_truncate {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (ρ : FinitePGL F → X → X) (mul : ∀ a b v, ρ (a*b) v = ρ a (ρ b v))
    (u v : X) (fixed : ∀ k ∈ omittedUnits T, ρ k v = v) (x : FinitePGL F) :
    finitePGLTest r E t x * ⟪u,ρ x v⟫_ℂ =
      finitePGLTest r E t x * ⟪u,ρ (finiteTruncate T x) v⟫_ℂ :=
  finite_test_truncate E t r (fun y => ⟪u,ρ y v⟫_ℂ)
    (fun y k hk => by dsimp only; rw [mul,fixed k hk]) x

theorem purePacket_truncate (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (b : ∀ v : E, (L v.val v.property).D.G → ℂ)
    (c : ∀ j : Places S K, ProjectiveAt (goodPlace j) → ℂ) (x : FinitePGL F) :
    purePacket E τ L b c (finiteTruncate T x) = purePacket E τ L b c x := by
  unfold purePacket
  refine congrArg₂ (· * ·) (prod_congr rfl ?_) (prod_congr rfl ?_)
  · intro v _
    rw [truncate_inside T x v.val (mem_union_left _ v.property)]
  intro j _
  rw [truncate_inside T x (goodPlace j) (mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩))]

end QuadraticTwists.Hilbert.Hecke
