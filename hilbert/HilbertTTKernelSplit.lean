import HilbertTTRegularTruncation
import HilbertMixedSpectralEstimate
import HilbertMixedCells

/-! §26, lines 5782–5794 and 5843–5862. Split the rational kernel at a
fixed pair of idèles, before taking any integrals. In the open Bruhat
chart [a,ab-d;1,b] the cases b = 0, a = 0 with b ≠ 0, and d = ab
are the upper Weyl, lower Weyl and lower identity cells. The remaining
parameter is t = 1 - d/(ab), as in the torus representatives of Wei,
Yang and Zhao (2.11) cited in §26. The upper identity cell is the
closed Bruhat chart. Use w = [0,-1;1,0]. -/

noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Matrix
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {F : Type} [Field F]
local notation "B" => {t : F // t ≠ 0 ∧ t ≠ 1}
local notation "J" => ((Fˣ × F) ⊕ (Fˣ × Fˣ))
local notation "R" => (B × Fˣ × Fˣ)

def ttChart : (R ⊕ J ⊕ J) → BruhatIndex F
  | .inl (t,a,b) => .inr (a*b*Units.mk0 (1-t.val) (sub_ne_zero.mpr t.property.2.symm),-(a:F),(b:F))
  | .inr (.inl (.inl (r,z))) => .inl (r,-z)
  | .inr (.inl (.inr (a,b))) => .inr (a*b,-(a:F),(b:F))
  | .inr (.inr (.inl (r,z))) => .inr (r,-z,0)
  | .inr (.inr (.inr (r,b))) => .inr (r,0,(b:F))

theorem tt_chart_inj : Function.Injective (ttChart (F:=F)) := by
  have h (t : B) : Units.mk0 (1-t.val) (sub_ne_zero.mpr t.property.2.symm) ≠ 1 := by
    intro e
    exact t.property.1 (by simpa using congrArg Units.val e)
  rintro (⟨t,a,b⟩|((⟨r,z⟩|⟨a,b⟩)|(⟨r,z⟩|⟨r,b⟩)))
    (⟨t',a',b'⟩|((⟨r',z'⟩|⟨a',b'⟩)|(⟨r',z'⟩|⟨r',b'⟩))) he <;>
    simp [ttChart,Units.ext_iff.symm] at he ⊢
  · obtain ⟨hd,rfl,rfl⟩ := he
    exact ⟨Subtype.ext (by simpa using congrArg Units.val (mul_left_cancel hd)),rfl,rfl⟩
  · obtain ⟨hd,rfl,rfl⟩ := he
    exact h t (mul_left_cancel (hd.trans (mul_one _).symm)) |>.elim
  · exact he
  · obtain ⟨hd,rfl,rfl⟩ := he
    exact h t' (mul_left_cancel (hd.symm.trans (mul_one _).symm)) |>.elim
  · exact he.2
  all_goals first | exact he | exact b'.ne_zero he.2.2.symm

theorem tt_chart_surj : Function.Surjective (ttChart (F:=F)) := by
  rintro (⟨r,z⟩|⟨d,x,y⟩)
  · exact ⟨.inr (.inl (.inl (r,-z))),by simp [ttChart]⟩
  by_cases hy : y = 0
  · exact ⟨.inr (.inr (.inl (d,-x))),by simp [ttChart,hy]⟩
  let b := Units.mk0 y hy
  by_cases hx : x = 0
  · exact ⟨.inr (.inr (.inr (d,b))),by simp [ttChart,hx,b]⟩
  let a := Units.mk0 (-x) (neg_ne_zero.mpr hx)
  by_cases hd : d = a*b
  · exact ⟨.inr (.inl (.inr (a,b))),by simp [ttChart,hd,a,b]⟩
  let c := (a*b)⁻¹*d
  have hc : (c:F) ≠ 1 := by
    intro e
    exact hd (inv_mul_eq_one.mp (Units.ext e : (a*b)⁻¹*d = 1)).symm
  let t : B := ⟨1-(c:F),sub_ne_zero.mpr hc.symm,by simp⟩
  refine ⟨.inl (t,a,b),?_⟩
  have h : Units.mk0 (1-t.val) (sub_ne_zero.mpr t.property.2.symm) = c :=
    Units.ext (by simp [t])
  rw [ttChart,h,show a*b*c = d from mul_inv_cancel_left _ _]
  simp [a,b]

def ttChartEquiv : (R ⊕ J ⊕ J) ≃ RationalPGL F :=
  (Equiv.ofBijective ttChart ⟨tt_chart_inj,tt_chart_surj⟩).trans bruhatEquiv


def ttTriangular (weyl : Bool) : J → Matrix (Fin 2) (Fin 2) F
  | .inl (r,z) => !![(r:F),z;0,1] * (if weyl then mixed 0 else 1)
  | .inr (r,z) => !![(r:F),0;(z:F)*r,1] * (if weyl then mixed 0 else 1)

def ttLowerEquiv : Bool → (Fˣ × Fˣ) ≃ (Fˣ × Fˣ)
  | false =>
    { toFun := fun p => (p.1/p.2,p.1⁻¹)
      invFun := fun p => (p.2⁻¹,p.2⁻¹/p.1)
      left_inv := by rintro ⟨a,b⟩; simp
      right_inv := by rintro ⟨a,b⟩; simp }
  | true =>
    { toFun := fun p => (p.1,-p.2/p.1)
      invFun := fun p => (p.1,-p.2*p.1)
      left_inv := by rintro ⟨a,b⟩; simp
      right_inv := by rintro ⟨a,b⟩; simp }

def ttTriEquiv (w : Bool) : J ≃ J := Equiv.sumCongr (Equiv.refl _) (ttLowerEquiv w)

def ttSingIndex (w : Bool) (j : J) : R ⊕ J ⊕ J :=
  if w then .inr (.inr j) else .inr (.inl j)

theorem tt_tri_chart (w : Bool) (j : J) :
    ∃ c : Fˣ, (bruhatRep (ttChart (ttSingIndex w j))).val =
      (c:F) • ttTriangular w (ttTriEquiv w j) := by
  cases w <;> rcases j with (⟨r,z⟩|⟨a,b⟩)
  · exact ⟨1,by simp [ttSingIndex,ttChart,bruhatRep,upperRep,ttTriEquiv,ttTriangular]⟩
  · refine ⟨b,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ttSingIndex,ttChart,bruhatRep,cell,ttTriEquiv,ttLowerEquiv,ttTriangular] <;>
      field_simp
  · refine ⟨1,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ttSingIndex,ttChart,bruhatRep,cell,ttTriEquiv,ttTriangular,mixed,
        Matrix.mul_apply,Fin.sum_univ_two]
  · refine ⟨1,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ttSingIndex,ttChart,bruhatRep,cell,ttTriEquiv,ttLowerEquiv,ttTriangular,
        mixed,Matrix.mul_apply,Fin.sum_univ_two]

theorem tt_reg_chart (t : B) (a b : Fˣ) :
    (bruhatRep (ttChart (.inl (t,a,b)))).val =
      (b:F) • ttRegularMatrix t.val (a,b⁻¹) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ttChart,bruhatRep,cell,ttRegularMatrix] <;> (try field_simp)
  ring

variable [NumberField F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "U" => (AdeleRing (𝓞 F) F)ˣ
local notation "ι" => algebraMap F A
local notation "G" => (Additive Fˣ × Additive Fˣ)
attribute [local instance] mixedTorusAction mixedTorusVAdd ttDomainAction

def ttShift (p : U × U) (m : Matrix (Fin 2) (Fin 2) F) :=
  !![(↑(p.1⁻¹):A),0;0,1] * (ι).mapMatrix m * !![(p.2:A),0;0,1]

def ttRegEquiv : R ≃ B × G :=
  Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr ((Equiv.inv Fˣ).trans Additive.ofMul)
      ((Equiv.inv Fˣ).trans Additive.ofMul))

theorem tt_shift_regular (f : Matrix (Fin 2) (Fin 2) A → ℂ) (p : U × U)
    (t : B) (a b : Fˣ) :
    f (ttShift p (ttRegularMatrix t.val (a,b⁻¹))) =
      ttDomainRegular f t ((ttRegEquiv (t,a,b)).2 +ᵥ p) := by
  change _ = f (ttRegularMatrix (ι t.val)
    ((Units.map (ι).toMonoidHom a⁻¹ * p.1)⁻¹, Units.map (ι).toMonoidHom b⁻¹ * p.2))
  rw [_root_.mul_inv_rev,← map_inv, inv_inv]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ttShift,ttRegularMatrix,RingHom.mapMatrix_apply,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] <;> ring

variable [IsTotallyReal F]
variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (S : Set (Ideal (𝓞 F))) (K : ℝ) (I : Ideal (𝓞 F))
  (n : InfinitePlace F → ℕ) (even : ∀ j, Even (n j+1))
local notation "rI" => heckeExponents (S:=S) (K:=K) I
local notation "Φ" => wwGroupTest E τ L rI n even
local notation "Ψ" => eulerTest n rI E (originalTests E τ L)

set_option maxHeartbeats 3600000 in
theorem tt_packet_term (p : U × U) (m : GLRep F) :
    Φ ((mellinRepresentative p.1)⁻¹ *
      ((diagonalEquiv F (Quotient.mk (rationalRel F) m)).val * mellinRepresentative p.2)) =
    Ψ (ttShift p m.val) := by
  have h (y : U) : !![y.val,0;0,1] = (!![1,0;0,1] : Matrix (Fin 2) (Fin 2) A) *
      !![y.val,0;0,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  have he : ttShift p m.val = mixedOrbitMatrix (algebraMap F A) p.1 m.val 0 p.2 := by
    unfold ttShift mixedOrbitMatrix
    rw [mul_assoc _ !![1,0;0,1] _,← h]
  rw [he]
  refine congrArg₂ (· * ·) ?_ ?_
  · let t := fun w => unitDet (mixedAxisLift (finiteAxisCoord w) (finiteEmbedding w) p.1 p.2 0 m)
    refine Eq.trans (finite_hecke_lifts (S:=S) (K:=K) I E (originalTests E τ L)
      ((mellinFinite p.1)⁻¹ * (finiteDiagonal F (localClass (detUnit m)) *
        mellinFinite p.2)) t ?_) ?_
    · intro w
      change (mellinFinite p.1 w)⁻¹ * (finiteDiagonal F (localClass (detUnit m)) w *
        mellinFinite p.2 w) = _
      dsimp only [t]
      have hz : axisUnit (finiteAxisCoord w (0:A)) = 1 := by
        rw [map_zero]
        apply Units.ext
        ext i j
        fin_cases i <;> fin_cases j <;> simp [axisUnit]
      rw [pglAt_lift,detUnit_unitDet,mixedAxisLift,hz,one_mul,map_mul,map_inv,map_mul]
      rfl
    exact finprod_congr fun w => congrArg (finiteTest rI E (originalTests E τ L) w)
      (mixed_axis_lift_val (finiteAxisCoord w) (finiteEmbedding w) (fun _ => rfl) p.1 p.2 0 m)
  refine Finset.prod_congr rfl fun v _ => ?_
  refine Eq.trans (congrArg (realTestPGL (n v) (even v)) (show _ =
    localClass (mixedAxisLift (realAxisCoord v) (realEmbedding v) p.1 p.2 0 m) from ?_)) ?_
  · have hz : axisUnit (realAxisCoord v (0:A)) = 1 := by
      rw [map_zero]
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [axisUnit]
    rw [mixedAxisLift,hz,one_mul,map_mul,map_inv,map_mul]
    rfl
  exact (realTest_lift _ _ _).trans (congrArg (realProjector (n v))
    (mixed_axis_lift_val (realAxisCoord v) (realEmbedding v)
      (InfinitePlace.Completion.extensionEmbedding_of_isReal_coe (IsTotallyReal.isReal v)) p.1 p.2 0 m))

def ttPacketSummand (p : U × U) (q : RationalPGL F) : ℂ :=
  Φ ((mellinRepresentative p.1)⁻¹ * ((diagonalEquiv F q).val * mellinRepresentative p.2))

local notation "T₀" => ttPacketSummand E τ L S K I n even

theorem tt_packet_chart (p : U × U) (j : R ⊕ J ⊕ J)
    (m : Matrix (Fin 2) (Fin 2) F) (c : Fˣ)
    (he : (bruhatRep (ttChart j)).val = (c:F) • m) :
    T₀ p (ttChartEquiv j) = Ψ (ttShift p m) := by
  have hm : m.det ≠ 0 := by
    intro e
    apply (bruhatRep (ttChart j)).property
    rw [he,Matrix.det_smul,e,mul_zero]
  have hq : ttChartEquiv j = Quotient.mk (rationalRel F) ⟨m,hm⟩ :=
    Eq.symm (Quotient.sound ⟨c,he.symm⟩)
  rw [hq]
  exact tt_packet_term E τ L S K I n even p ⟨m,hm⟩

def ttPeriodSingular (f : Matrix (Fin 2) (Fin 2) A → ℂ) (w : Bool) (p : U × U) : ℂ :=
  ∑' j : J, f (ttShift p (ttTriangular w j))

theorem tt_kernel_split (p : U × U)
    (hr : Summable fun r : B × G => ttDomainRegular Ψ r.1 (r.2 +ᵥ p))
    (hs : ∀ w : Bool, Summable fun j : J => Ψ (ttShift p (ttTriangular w j))) :
    Summable (T₀ p) ∧
    spectralAxisTT (packetSeries Φ) ((p.1 : mellinClass F),(p.2 : mellinClass F)) =
      ttPeriodRegular Ψ p + (ttPeriodSingular Ψ false p + ttPeriodSingular Ψ true p) := by
  let g := T₀ p ∘ ttChartEquiv
  have ereg : (g ∘ Sum.inl) =
      (fun r : B × G => ttDomainRegular Ψ r.1 (r.2 +ᵥ p)) ∘ ttRegEquiv := by
    funext ⟨t,a,b⟩
    exact (tt_packet_chart E τ L S K I n even p _ _ _ (tt_reg_chart t a b)).trans
      (tt_shift_regular Ψ p t a b)
  have esing (w : Bool) : (g ∘ ttSingIndex w) =
      (fun j : J => Ψ (ttShift p (ttTriangular w j))) ∘ ttTriEquiv w := by
    funext j
    obtain ⟨c,hc⟩ := tt_tri_chart w j
    exact tt_packet_chart E τ L S K I n even p _ _ c hc
  have hreg : Summable (g ∘ Sum.inl) := ereg.symm ▸ ttRegEquiv.summable_iff.mpr hr
  have hsing (w : Bool) : Summable (g ∘ ttSingIndex w) :=
    (esing w).symm ▸ (ttTriEquiv w).summable_iff.mpr (hs w)
  have hu : Summable ((g ∘ Sum.inr) ∘ Sum.inl) := hsing false
  have hv : Summable ((g ∘ Sum.inr) ∘ Sum.inr) := hsing true
  have hrest : Summable (g ∘ Sum.inr) := Summable.sum (g ∘ Sum.inr) hu hv
  refine ⟨ttChartEquiv.summable_iff.mp (Summable.sum g hreg hrest),?_⟩
  change packetSeries Φ (leftProjection (diagonalPGL F).range (mellinRepresentative p.1))
    (leftProjection (diagonalPGL F).range (mellinRepresentative p.2)) = _
  rw [mixed_packet_lifts]
  refine (ttChartEquiv.tsum_eq (T₀ p)).symm.trans ((Summable.tsum_sum hreg hrest).trans ?_)
  have hsum (w : Bool) : ∑' j, (g ∘ ttSingIndex w) j = ttPeriodSingular Ψ w p := by
    rw [esing]
    exact (ttTriEquiv w).tsum_eq (fun j : J => Ψ (ttShift p (ttTriangular w j)))
  refine congrArg₂ (· + ·) ?_ ((Summable.tsum_sum hu hv).trans
    (congrArg₂ (· + ·) (hsum false) (hsum true)))
  change (∑' j, (g ∘ Sum.inl) j) = _
  rw [ereg]
  exact ttRegEquiv.tsum_eq (fun r : B × G => ttDomainRegular Ψ r.1 (r.2 +ᵥ p))


open MeasureTheory Filter Topology
open scoped ComplexConjugate
attribute [local instance] mixedIdeleMeas mixedIdeleBorel
local notation "Y" => mellinClass F

/-- Use only the finite-window absolute summability of the two
triangular families. The limiting correction is joint. -/
theorem tt_paired_packet_limit [Countable F] {β : Type}
    (v : InfinitePlace F)
    (compact : IsCompact {y : Y | mellinClassNorm (F:=F) y = 1})
    (ξ : Measure U) [ξ.IsHaarMeasure] (u : Set U)
    (hu : IsAddFundamentalDomain (Additive Fˣ) u ξ)
    (hi : ∀ t : B, Integrable (ttRegdef Ψ t) (ξ.prod ξ))
    (hm : Summable fun t : B => ∫ p, ‖ttRegdef Ψ t p‖ ∂ξ.prod ξ)
    (hn : ∀ j, 3 ≤ n j) (l : Finset β) (ρ c lam : β → ℂ)
    (φ : β → TraceQuotient F → ℂ)
    (hk : ∀ x y, packetSeries Φ x y = ∑ i ∈ l, c i * lam i * (φ i x * conj (φ i y)))
    (hc : ∀ i ∈ l, Continuous (φ i))
    (decay : ∀ i ∈ l, ∃ D : ℝ, 0 ≤ D ∧ ∀ y : Y,
      let t := mellinClassNorm (F:=F) y
      ‖φ i (mellinPoint (F:=F) y)‖ * max t t⁻¹ ≤ D)
    (C : β → ℂ) (hC : ∀ i ∈ l, conj (C i) = C i) :
    let dm := (ξ.restrict u).map (fun y : U => (y : Y))
    let k := fun j => (n j + 1) / 2
    let D := (↑(spectralDen E n * spectralGamma k ^ 2) : ℂ)
    let ν := fun T => ((ξ.prod ξ).restrict (u ×ˢ u)).restrict (ttWindowLift (F:=F) T)
    let P := fun p => ttPeriodSingular Ψ false p + ttPeriodSingular Ψ true p
    (∀ i ∈ l, (∫ y, φ i (mellinPoint (F:=F) y) ∂dm) = ρ i * (spectralGamma k : ℂ) * C i) →
    (∀ T, ∀ᵐ p ∂ν T, ∀ w : Bool, Summable fun j : J => Ψ (ttShift p (ttTriangular w j))) →
    (∀ T, Integrable P (ν T)) ∧
    Tendsto (fun T => (∫ p, P p ∂ν T) / D)
      atTop (𝓝 (spectralSum E n l ρ c (fun i => lam i * C i ^ 2) -
        (∑' t : B, ∫ p, ttRegdef Ψ t p ∂ξ.prod ξ) / D)) := by
  intro dm k D ν P hT hs
  obtain ⟨hwin,hlim⟩ := tt_spectral_truncation v compact ξ u hu E n hn l ρ c lam φ
    (packetSeries Φ) hk hc decay C hC hT
  refine tt_window_comparison ξ u hu Ψ hi hm (spectralAxisTT (packetSeries Φ))
    (ttPeriodSingular Ψ false) (ttPeriodSingular Ψ true) D _
    (fun T => (hwin T).1) hlim ?_
  intro T
  have hreg := (tt_regular_truncation ξ u hu Ψ hi hm).1
  filter_upwards [ae_restrict_of_ae hreg,hs T] with p hp hq
  exact (tt_kernel_split E τ L S K I n even p hp hq).2

end QuadraticTwists.Hilbert.Hecke
