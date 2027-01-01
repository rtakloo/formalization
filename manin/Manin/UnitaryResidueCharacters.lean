import Manin.UnitaryActualResidue

/-! §20, Lemma 20.1 (v1 lines 5777–5792), using the residue sequence
at lines 5149–5157 and the evaluation kernel at lines 5750–5764.
The Brauer groups, their evaluation and residue maps, and the locally
trivial subgroup are inputs. In the application `R i` is the finite image
of the residue projection at label `i`. A common finite Galois quotient
for that image realizes its characters faithfully. The zero image allows
the trivial quotient. The fixed modulus at each label accommodates
reciprocity on that quotient, with the uniformizer convention of Lemma 3.2. -/

namespace Manin

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

section Descent

variable {B C X : Type*} [AddCommGroup B] [AddCommGroup C] [AddCommGroup X]
    {ι : Type*} {R : ι → Type*} [∀ i, AddCommGroup (R i)]
    {ev : B →+ C} {res : B →+ ∀ i, R i} {L : AddSubgroup B}

/-- The difference between lifts belongs to the locally trivial subgroup,
whose residues vanish. -/
theorem unitary_residue_lift_eq (hker : ev.ker = L) (hlocal : L ≤ res.ker)
    {b b' : B} (h : ev b = ev b') : res b = res b' := by
  have hd : b - b' ∈ L := hker ▸ (ev.sub_mem_ker_iff.mpr h)
  exact res.sub_mem_ker_iff.mp (hlocal hd)

/-- Evaluation descends the residue map to the coarse character group.
The kernel of the descended map is the image of the classes on the
compactification under restriction followed by evaluation. -/
theorem unitary_residue_descent (ext : X →+ B) (hsurj : Function.Surjective ev)
    (hker : ev.ker = L) (hlocal : L ≤ res.ker) (hpurity : ext.range = res.ker) :
    ∃ d : C →+ ∀ i, R i, (∀ b, d (ev b) = res b) ∧ d.ker = (ev.comp ext).range := by
  have hle : ev.ker ≤ res.ker := hker.symm ▸ hlocal
  let d := ev.liftOfSurjective hsurj ⟨res, hle⟩
  have hd (b : B) : d (ev b) = res b :=
    ev.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hsurj) ⟨res, hle⟩ b
  refine ⟨d, hd, ?_⟩
  ext χ
  obtain ⟨b, rfl⟩ := hsurj χ
  constructor
  · intro h
    have hb : b ∈ res.ker := AddMonoidHom.mem_ker.mpr
      ((hd b).symm.trans (AddMonoidHom.mem_ker.mp h))
    obtain ⟨x, rfl⟩ := AddMonoidHom.mem_range.mp (hpurity.symm ▸ hb)
    exact ⟨x, rfl⟩
  · rintro ⟨x, hx⟩
    have hx' : ext x ∈ res.ker := hpurity ▸ (show ext x ∈ ext.range from ⟨x, rfl⟩)
    rw [← hx, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, hd]
    exact AddMonoidHom.mem_ker.mp hx'

/-- Pulling each residue character back through a surjective Artin map
gives a single family for all lifts. Its simultaneous principal locus is
the image of the classes on the compactification. -/
theorem unitary_residue_characters {H P : ι → Type*} [∀ i, CommGroup (H i)]
    [∀ i, CommGroup (P i)] (ext : X →+ B) (hsurj : Function.Surjective ev)
    (hker : ev.ker = L) (hlocal : L ≤ res.ker) (hpurity : ext.range = res.ker)
    (ρ : ∀ i, R i →+ Additive (H i →* ℂ)) (hρ : ∀ i, Function.Injective (ρ i))
    (art : ∀ i, P i →* H i) (hart : ∀ i, Function.Surjective (art i)) :
    ∃ ψ : C → ∀ i, P i →* ℂ,
      (∀ b i, ψ (ev b) i = (ρ i (res b i)).toMul.comp (art i)) ∧
      ∀ χ, (∀ i, ψ χ i = 1) ↔ χ ∈ (ev.comp ext).range := by
  obtain ⟨d, hd, hk⟩ := unitary_residue_descent ext hsurj hker hlocal hpurity
  let ψ := fun χ i ↦ (ρ i (d χ i)).toMul.comp (art i)
  refine ⟨ψ, ?_, ?_⟩
  · intro b i
    unfold ψ
    rw [hd]
  intro χ
  rw [← hk, AddMonoidHom.mem_ker]
  constructor
  · intro h
    funext i
    apply hρ i
    rw [Pi.zero_apply, map_zero]
    apply Additive.toMul.injective
    apply MonoidHom.ext
    intro g
    obtain ⟨c, rfl⟩ := hart i g
    exact DFunLike.congr_fun (h i) c
  · intro h i
    unfold ψ
    rw [h, Pi.zero_apply, map_zero]
    exact MonoidHom.ext fun _ ↦ rfl

end Descent

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {G : Type} [CommGroup G] [TopologicalSpace G] {S : Finset (HeightOneSpectrum (𝓞 F))}
    {q : (Ideal (𝓞 K))⁰} {r : UnitaryClassGroup K →* G}
    {frob : HeightOneSpectrum (𝓞 K) → G}

/-- At a modulus containing the conductor, reciprocity factors through
the narrow class group. The image of each retained prime is its Frobenius. -/
theorem unitary_residue_artin (hr : UnitaryActualResidueReciprocity S r frob)
    (hm : NarrowMilne q) (hc : ∀ x, NarrowLocalUnits q x → r (QuotientGroup.mk x) = 1)
    (hs : ∀ P : PrimeAway q, unitaryBelow F (narrowPlace P) ∉ S) :
    ∃ art : NarrowClass q →* G, Function.Surjective art ∧
      (∀ I : PrimeToIdeal q, art (narrowClass I) = r (QuotientGroup.mk (unitaryIdealIdele I))) ∧
      ∀ P : PrimeAway q, art (narrowClass (primeToIdealOfPrime P)) = frob (narrowPlace P) := by
  obtain ⟨e, he⟩ := hm
  let π := QuotientGroup.mk' (narrowDiagonal K).range
  have hk : narrowKernel q ≤ (r.comp π).ker := by
    refine sup_le ?_ ((Subgroup.closure_le _).mpr fun x hx ↦ hc x hx)
    intro x hx
    change r (π x) = 1
    rw [show π x = 1 from (QuotientGroup.eq_one_iff _).mpr hx, map_one]
  let art := (QuotientGroup.lift _ (r.comp π) hk).comp e.symm.toMonoidHom
  have ha (x : NarrowIdele K) : art (e (QuotientGroup.mk x)) = r (QuotientGroup.mk x) := by
    simp only [art, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    rfl
  have hp (P : PrimeAway q) : art (narrowClass (primeToIdealOfPrime P)) = frob (narrowPlace P) := by
    have hx := (narrow_uniformizer_exists P).choose_spec
    rw [← he P _ hx, ha]
    exact (hr.2.2 _ (hs P) _ hx.1 hx.2.2).2 hx.2.1
  refine ⟨art, ?_, ?_, hp⟩
  · intro g
    obtain ⟨z, rfl⟩ := hr.2.1 g
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
    exact ⟨_, ha x⟩
  · intro I
    change _ = (r.comp π) (unitaryIdealIdele I)
    rw [idealMultiplicative_eq_prod (idealMultiplicative_comp narrowClass_multiplicative art) I]
    unfold unitaryIdealIdele
    rw [map_finsuppProd]
    apply Finsupp.prod_congr
    intro P _
    rw [map_pow, hp]
    have hx := (narrow_uniformizer_exists P).choose_spec
    exact congrArg (· ^ _) ((hr.2.2 _ (hs P) _ hx.1 hx.2.2).2 hx.2.1).symm

/-- The values on integral ideals prime to the modulus determine the
character on every narrow class. -/
theorem unitary_residue_ray_unique {ψ ψ' : NarrowClass q →* ℂ}
    (h : ∀ I : PrimeToIdeal q, ψ (narrowClass I) = ψ' (narrowClass I)) : ψ = ψ' := by
  apply MonoidHom.ext
  intro c
  obtain ⟨I, rfl⟩ := narrowClass_surjective q c
  exact h I

/-- The fixed-modulus ray family is determined by the residues of any
lifts. The comparison with ideal weights holds in every degree, while
the contact identity uses the degree-one extraction hypothesis. -/
theorem unitary_residue_ray_characters {B C X : Type*} [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup X] {ι : Type} {R : ι → Type*} [∀ i, AddCommGroup (R i)]
    {ev : B →+ C} {res : B →+ ∀ i, R i} {L : AddSubgroup B}
    {E : ι → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)]
    {H : ι → Type} [∀ i, CommGroup (H i)] [∀ i, TopologicalSpace (H i)]
    {Y : HeightOneSpectrum (𝓞 F) → Type} (phase : C → ∀ v, Y v → ℂ)
    (lifts : ∀ i (w : HeightOneSpectrum (𝓞 (E i))), Set (Y (unitaryBelow F w)))
    (ext : X →+ B) (hsurj : Function.Surjective ev) (hker : ev.ker = L)
    (hlocal : L ≤ res.ker) (hpurity : ext.range = res.ker)
    (ρ : ∀ i, R i →+ Additive (H i →* ℂ)) (hρ : ∀ i, Function.Injective (ρ i))
    (q : ∀ i, (Ideal (𝓞 (E i)))⁰) (r : ∀ i, UnitaryClassGroup (E i) →* H i)
    (frob : ∀ i, HeightOneSpectrum (𝓞 (E i)) → H i)
    (hg : ∀ b i, UnitaryActualResidueExtraction S (phase (ev b)) (lifts i)
      (ρ i (res b i)).toMul (frob i))
    (hr : ∀ i, UnitaryActualResidueReciprocity S (r i) (frob i))
    (hm : ∀ i, NarrowMilne (q i))
    (hc : ∀ i x, NarrowLocalUnits (q i) x → r i (QuotientGroup.mk x) = 1)
    (hs : ∀ i (P : PrimeAway (q i)), unitaryBelow F (narrowPlace P) ∉ S) :
    ∃! ψ : C → ∀ i, NarrowClass (q i) →* ℂ,
      (∀ b i (I : PrimeToIdeal (q i)), ψ (ev b) i (narrowClass I) =
        (ρ i (res b i)).toMul (r i (QuotientGroup.mk (unitaryIdealIdele I)))) ∧
      (∀ χ i (P : PrimeAway (q i)), let w := narrowPlace P
        Ideal.absNorm w.asIdeal = Ideal.absNorm (unitaryBelow F w).asIdeal →
        ∀ y ∈ lifts i w, phase χ (unitaryBelow F w) y =
          ψ χ i (narrowClass (primeToIdealOfPrime P))) ∧
      ∀ χ, (∀ i, ψ χ i = 1) ↔ χ ∈ (ev.comp ext).range := by
  choose art hart hw hp using fun i ↦ unitary_residue_artin (hr i) (hm i) (hc i) (hs i)
  obtain ⟨ψ, hψ, ht⟩ :=
    unitary_residue_characters ext hsurj hker hlocal hpurity ρ hρ art hart
  have hweight (b : B) (i : ι) (I : PrimeToIdeal (q i)) :
      ψ (ev b) i (narrowClass I) =
        (ρ i (res b i)).toMul (r i (QuotientGroup.mk (unitaryIdealIdele I))) := by
    rw [hψ, MonoidHom.comp_apply, hw]
  refine ⟨ψ, ⟨hweight, ?_, ht⟩, ?_⟩
  · intro χ i P w hn y hy
    obtain ⟨b, rfl⟩ := hsurj χ
    rw [hψ, MonoidHom.comp_apply, hp]
    exact hg b i w (hs i P) hn y hy
  · intro ψ' h
    funext χ i
    obtain ⟨b, rfl⟩ := hsurj χ
    exact unitary_residue_ray_unique fun I ↦ (h.1 b i I).trans (hweight b i I).symm

end Manin
