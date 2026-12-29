import HilbertIdealConeCount
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne

/-! §28, v1 lines 6476–6482. Quantitative boundary geometry for the ideal
count. Compactify the logarithmic radial variable before taking a grid.
We use Mathlib's Dirichlet basis and closure/interior inclusions. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open NumberField.mixedEmbedding.fundamentalCone NumberField.Units.dirichletUnitTheorem
open scoped Classical NNReal
variable {F : Type} [Field F] [NumberField F]
set_option maxHeartbeats 1000000

def idealConeChart (u : realSpace F) : realSpace F :=
  u w₀ • expMapBasis (fun i => if i = w₀ then 0 else u i : realSpace F)

theorem ideal_cone_face {x : mixedSpace F} (hx : x ∈ frontier (idealConeBody F)) :
    ∃ u ∈ Set.Icc (0 : realSpace F) 1, (∃ i, u i = 0 ∨ u i = 1) ∧
      normAtAllPlaces x = idealConeChart u := by
  have hc : normAtAllPlaces x ∈ compactSet F := closure_normLeOne_subset F hx.1
  rw [compactSet_eq_union] at hc
  rcases hc with ⟨y, hy, he⟩ | hz
  · let u : realSpace F := fun i => if i = w₀ then Real.exp (y i) else y i
    rw [closure_paramSet, Set.mem_univ_pi] at hy
    have hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1 := by
      intro i
      by_cases hi : i = w₀
      · exact ⟨by simp [u, hi, (Real.exp_pos _).le],
          by simpa [u, hi] using hy w₀⟩
      · simpa [u, hi] using hy i
    refine ⟨u, ⟨fun i => (hu i).1, fun i => (hu i).2⟩, ?_, ?_⟩
    · by_contra! h
      apply hx.2
      apply subset_interior_normLeOne F
      refine ⟨y, ?_, he⟩
      rw [interior_paramSet, Set.mem_univ_pi]
      intro i
      have hi := Set.mem_Ioo.mpr (show 0 < u i ∧ u i < 1 from
        ⟨lt_of_le_of_ne (hu i).1 (h i).1.symm, lt_of_le_of_ne (hu i).2 (h i).2⟩)
      split_ifs with e <;> simpa [u, e, Real.exp_pos] using hi
    · rw [← he, expMapBasis_apply'' y]
      simp [idealConeChart,u]
      congr 2
      funext i
      split_ifs <;> rfl
  · refine ⟨0, ⟨le_rfl,zero_le_one⟩, ⟨w₀, Or.inl rfl⟩, ?_⟩
    simpa [idealConeChart] using (show normAtAllPlaces x = 0 from hz)

theorem ideal_cone_lipschitz (F : Type) [Field F] [NumberField F] :
    ∃ L : ℝ≥0, LipschitzOnWith L idealConeChart (Set.Icc (0 : realSpace F) 1) := by
  have he : ContDiff ℝ 1 (expMapBasis : realSpace F → realSpace F) := by
    apply contDiff_pi.mpr
    intro i
    change ContDiff ℝ 1 (fun x : realSpace F =>
      Real.exp ((↑i.mult : ℝ)⁻¹ * (completeBasis F).equivFunL.symm x i))
    exact (contDiff_const.mul (contDiff_pi.mp (completeBasis F).equivFunL.symm.contDiff i)).exp
  have h : ContDiff ℝ 1 (idealConeChart : realSpace F → realSpace F) := by
    apply ContDiff.smul (by fun_prop)
    apply he.comp
    apply contDiff_pi.mpr
    intro i
    dsimp
    split_ifs <;> fun_prop
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0 : realSpace F)) (b := 1)).exists_bound_of_continuousOn
    (h.continuous_fderiv le_rfl).continuousOn
  refine ⟨⟨max C 0, le_max_right _ _⟩, Convex.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x _ => h.differentiable le_rfl x) ?_ (convex_Icc _ _)⟩
  intro x hx
  exact NNReal.coe_le_coe.mp ((hC x hx).trans (le_max_left _ _))

section Grid
variable {ι : Type} [Fintype ι] {N : ℕ}

abbrev idealFaceIndex (ι : Type) (N : ℕ) :=
  Σ i : ι, Bool × ({j : ι // j ≠ i} → Fin (N+1))

theorem ideal_face_card (ι : Type) [Fintype ι] (N : ℕ) :
    Fintype.card (idealFaceIndex ι N) =
      Fintype.card ι * (2 * (N+1) ^ (Fintype.card ι - 1)) := by
  unfold idealFaceIndex
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_subtype_compl, Fintype.card_ofSubsingleton]
  simp

def idealFaceGrid (p : idealFaceIndex ι N) (j : ι) : ℝ :=
  if h : j = p.1 then (if p.2.1 then 1 else 0)
    else ((p.2.2 ⟨j,h⟩).val : ℝ) / N

theorem ideal_face_grid (hN : 0 < N) {u : ι → ℝ} (hu : u ∈ Set.Icc 0 1)
    (hf : ∃ i, u i = 0 ∨ u i = 1) :
    ∃ p : idealFaceIndex ι N, idealFaceGrid p ∈ Set.Icc (0 : ι → ℝ) 1 ∧
      dist u (idealFaceGrid p) ≤ 1 / (N : ℝ) := by
  obtain ⟨i,hi⟩ := hf
  have hn : 0 < (N : ℝ) := by positivity
  have hb : ∃ b : Bool, u i = if b then 1 else 0 := by
    rcases hi with e | e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  obtain ⟨b,hb⟩ := hb
  have h (j : ι) : ⌊u j * N⌋₊ ≤ N :=
    Nat.floor_le_of_le (mul_le_of_le_one_left hn.le (hu.2 j))
  let p : idealFaceIndex ι N := ⟨i,b,fun j => ⟨_, Nat.lt_succ_of_le (h j)⟩⟩
  have hs (j : ι) : 0 ≤ idealFaceGrid p j ∧ idealFaceGrid p j ≤ u j ∧
      u j - idealFaceGrid p j ≤ 1 / (N : ℝ) := by
    by_cases e : j = i
    · have he : idealFaceGrid p j = u j := by simp [idealFaceGrid,p,e,hb]
      rw [he,sub_self]
      exact ⟨hu.1 j,le_rfl,by positivity⟩
    · have he : idealFaceGrid p j = (⌊u j * N⌋₊ : ℝ) / N := by simp [idealFaceGrid,p,e]
      rw [he]
      refine ⟨by positivity,(div_le_iff₀ hn).mpr (Nat.floor_le (mul_nonneg (hu.1 j) hn.le)),?_⟩
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn, add_comm]
      exact (Nat.lt_floor_add_one _).le
  refine ⟨p, ⟨fun j => (hs j).1,fun j => (hs j).2.1.trans (hu.2 j)⟩,
    (dist_pi_le_iff (by positivity)).mpr fun j => ?_⟩
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hs j).2.1)]
  exact (hs j).2.2

end Grid

def idealConeSigned (b : InfinitePlace F → Bool) (v : realSpace F) : mixedSpace F :=
  (fun w => if b w.val then v w.val else -v w.val, 0)

theorem ideal_cone_sign [IsTotallyReal F] (x : mixedSpace F) (v : realSpace F) :
    ∃ b : InfinitePlace F → Bool, dist x (idealConeSigned b v) ≤ dist (normAtAllPlaces x) v := by
  refine ⟨fun i => decide (0 ≤ x.1 ⟨i,IsTotallyReal.isReal i⟩), ?_⟩
  rw [Prod.dist_eq]
  apply max_le
  · refine (dist_pi_le_iff dist_nonneg).mpr fun w => ?_
    apply le_trans _ (dist_le_pi_dist (normAtAllPlaces x) v w.val)
    rw [normAtAllPlaces_apply, normAtPlace_apply_of_isReal w.property,Real.norm_eq_abs]
    change dist (x.1 w) (if decide (0 ≤ x.1 w) then v w.val else -v w.val) ≤
      dist |x.1 w| (v w.val)
    by_cases hw : 0 ≤ x.1 w
    · simp [hw,abs_of_nonneg hw]
    · simp [hw,abs_of_neg (lt_of_not_ge hw),Real.dist_eq,neg_sub_left]
      rw [← neg_add, abs_neg]
  · refine (dist_pi_le_iff dist_nonneg).mpr fun w => ?_
    have h : IsEmpty {w : InfinitePlace F // IsComplex w} :=
      Fintype.card_eq_zero_iff.mp (IsTotallyReal.nrComplexPlaces_eq_zero F)
    exact (h.false w).elim

open scoped Pointwise

/-- Uniform fixed-radius cover of the dilated boundary, in the same metric
as the ideal lattice. The grid has one fewer free coordinate than the degree. -/
theorem ideal_cone_boundary_cover (F : Type) [Field F] [NumberField F] [IsTotallyReal F] :
    ∃ R A : ℝ, 0 ≤ R ∧ 0 ≤ A ∧ ∀ t : ℝ, 1 ≤ t →
      ∃ S : Finset (mixedSpace F), (S.card : ℝ) ≤ A * t ^ (Module.finrank ℚ F - 1) ∧
        ∀ x ∈ frontier (t • idealConeBody F), ∃ z ∈ S, dist x z ≤ R := by
  obtain ⟨L,hL⟩ := ideal_cone_lipschitz F
  let D := Module.finrank ℚ F
  have hD : Fintype.card (InfinitePlace F) = D := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces,IsTotallyReal.nrComplexPlaces_eq_zero,
      add_zero,← IsTotallyReal.finrank]
  refine ⟨L, 2^D * ((D : ℝ) * (2 * 3^(D-1))), L.2, by positivity, ?_⟩
  intro t ht
  have ht' : 0 < t := zero_lt_one.trans_le ht
  let N := ⌈t⌉₊
  have hNt : t ≤ N := Nat.le_ceil t
  have hN : 0 < N := Nat.cast_pos.mp (ht'.trans_le hNt)
  let I := (InfinitePlace F → Bool) × idealFaceIndex (InfinitePlace F) N
  let f : I → mixedSpace F := fun a =>
    t • idealConeSigned a.1 (idealConeChart (idealFaceGrid a.2))
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · apply (Nat.cast_le.mpr (Finset.card_image_le (f := f) (s := Finset.univ))).trans
    rw [Finset.card_univ]
    unfold I
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,ideal_face_card,hD]
    push_cast
    have hNt' : (N : ℝ) + 1 ≤ 3*t := by
      have : (N : ℝ) < t + 1 := Nat.ceil_lt_add_one ht'.le
      linarith
    calc
      _ ≤ 2^D * ((D : ℝ) * (2 * (3*t)^(D-1))) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  · intro x hx
    have h : t • frontier (idealConeBody F) = frontier (t • idealConeBody F) :=
      (Homeomorph.smulOfNeZero t ht'.ne').image_frontier _
    rw [← h] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    obtain ⟨u,hu,hf,he⟩ := ideal_cone_face hy
    obtain ⟨p,hp,hd⟩ := ideal_face_grid hN hu hf
    obtain ⟨b,hb⟩ := ideal_cone_sign y (idealConeChart (idealFaceGrid p))
    rw [he] at hb
    refine ⟨f (b,p),Finset.mem_image.mpr ⟨(b,p),Finset.mem_univ _,rfl⟩,?_⟩
    dsimp only [f]
    rw [dist_smul₀,Real.norm_of_nonneg ht'.le]
    calc
      _ ≤ t * (L * (1 / (N : ℝ))) :=
        mul_le_mul_of_nonneg_left (hb.trans ((hL.dist_le_mul _ hu _ hp).trans
          (mul_le_mul_of_nonneg_left hd L.2))) ht'.le
      _ = L * (t / (N : ℝ)) := by ring
      _ ≤ L := mul_le_of_le_one_right L.2 ((div_le_one (by positivity)).mpr hNt)

open MeasureTheory Metric

/-- Every error region within a fixed distance of the frontier has the
required volume bound. This allows the width to depend on the lattice. -/
theorem ideal_cone_boundary_volume (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
    (r : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 1 ≤ t → ∀ E : Set (mixedSpace F),
      (∀ x ∈ E, ∃ y ∈ frontier (t • idealConeBody F), dist x y ≤ r) →
      volume E ≠ ⊤ ∧ volume.real E ≤ B * t^(Module.finrank ℚ F - 1) := by
  obtain ⟨R,A,_,hA,h⟩ := ideal_cone_boundary_cover F
  let V := volume.real (closedBall (0 : mixedSpace F) (r+R))
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨A*V,mul_nonneg hA hV,?_⟩
  intro t ht E hE
  obtain ⟨S,hS,hs⟩ := h t ht
  let U := fun z : mixedSpace F => closedBall z (r+R)
  have hc : IsCompact (⋃ z ∈ S, U z) := S.isCompact_biUnion fun z _ => isCompact_closedBall _ _
  have he : E ⊆ ⋃ z ∈ S, U z := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := hE x hx
    obtain ⟨z,hz,hyz⟩ := hs y hy
    exact Set.mem_iUnion₂.mpr ⟨z,hz,(dist_triangle x y z).trans (add_le_add hxy hyz)⟩
  refine ⟨(measure_mono he |>.trans_lt hc.measure_lt_top).ne,?_⟩
  apply (measureReal_mono he hc.measure_lt_top.ne).trans
  apply (measureReal_biUnion_finset_le S U).trans
  have hv (z : mixedSpace F) : volume.real (U z) = V :=
    Measure.addHaar_real_closedBall_center volume z _
  simp_rw [hv,Finset.sum_const,nsmul_eq_mul]
  rw [mul_right_comm A V]
  exact mul_le_mul_of_nonneg_right hS hV

end QuadraticTwists.Hilbert.Hecke
