import HilbertHarmonicActualSigns
import HilbertHarmonicPatternDistribution

/-! §30, lines 7047–7055. The valuation parity twist interchanges
the entire sign events at conductor one. Use Plancherel inversion
on the transported approximants, without a singleton assumption. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 350000
local notation "P" => FinitePlace ℚ
section
variable (w : P) (L : TracePlace w (mixedTraceChar w)
    (localExponent (differentIdeal ℤ (𝓞 ℚ)) w)) (A : MixedFamily w L)
local notation "K" => fieldAt w
variable (exh : harmonicExhaustiveTemperedDual w L)
    (fell : ∀ i, harmonicFell L.D i)
    (irr : ∀ i, harmonicHilbertIrred L.D i)
    (sep : ∀ σ π, ∀ U : L.D.X σ ≃ₗᵢ[ℂ] L.D.X π,
      (∀ g v, L.D.ρ π g (U v) = U (L.D.ρ σ g v)) → σ = π)

include exh fell irr sep in
theorem harmonic_parity_mass (b : Bool) :
    L.pl.real {i | A.label i = (1,!b)} = L.pl.real {i | A.label i = (1,b)} := by
  let χ : Kˣ →* ℂ := (harmonicRatUnram w (-1)).toMonoidHom.comp (Units.coeHom K)
  have sq (x : Kˣ) : χ x ^ 2 = 1 := (harmonic_rat_unram w (-1)).1 _ x.ne_zero
  have unit (x : Kˣ) (hx : ‖x.val‖ = 1) : χ x = 1 :=
    (harmonic_rat_unram w (-1)).2.1 _ hx
  have hc : Continuous χ := harmonic_ray_cont w 0 χ (fun x hx => unit x hx.1)
  obtain ⟨t,U,_,act,_,_,_,test⟩ := harmonic_relative_tests w L A χ sq sep hc exh fell irr 0
    (fun i j V h => le_trans (harmonic_unramified_projective w L A i j V χ sq unit h).1.le
      (le_max_left _ _))
  have hχ (i : L.D.Ω) : χ (Units.mk0 A.family.a A.family.ne) = -1 := by
    change harmonicRatUnram w (-1) A.family.a = -1
    have h := (harmonic_rat_unram w (-1)).2.2 A.family.a (by
      rw [← A.family.common i]
      exact (A.family.fricke i).norm)
    simpa using h
  have flip (i) : A.label (t i) = (1,b) ↔ A.label i = (1,!b) := by
    obtain ⟨he,hs⟩ := harmonic_unramified_projective w L A i _ (U i) χ sq unit (act i)
    simp only [Prod.ext_iff,he]
    by_cases h : (A.label i).1 = 1
    · rw [h,pow_one,hχ i] at hs
      cases h₁ : (A.label i).2 <;> cases h₂ : (A.label (t i)).2 <;> cases b <;>
        norm_num [h,h₁,h₂,labelSign] at hs ⊢
    simp [h]
  let ξ := (harmonicLocalDet χ sq).comp (originalEquiv w L).symm.toMulEquiv.toMonoidHom
  have hl : IsLocallyConstant ξ := (harmonic_sign_lc _ (harmonic_local_cont_det χ sq hc)
    (harmonic_local_square χ sq)).comp_continuous (originalEquiv w L).symm.continuous
  have inter (i g v) : L.D.ρ (t i) g (U i v) = ξ g • U i (L.D.ρ i g v) := by
    obtain ⟨x,rfl⟩ := (originalEquiv w L).surjective g
    rw [act]
    change _ = harmonicLocalDet χ sq ((originalEquiv w L).symm (originalEquiv w L x)) • _
    rw [ContinuousMulEquiv.symm_apply_apply]
  let δ : ℕ → ℝ := fun n => (1/2:ℝ)^n
  have hd : Tendsto δ atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have pos (n) : 0 < δ n := by unfold δ; positivity
  have approx (c : Bool) := harmonic_local_limits w L A (mixed_trace_exact w) t 0 1
    (fun p => p.1 = (1,c)) δ (fun n => (pos n).le) hd
    (fun n => (test 1 _ (fun p h => Or.inl (congrArg Prod.fst h))).1 _ (pos n))
  obtain ⟨B,_,_,_,err,lim,_⟩ := approx b
  obtain ⟨_,meas,_,_,_⟩ := approx (!b)
  let S := {i | A.label i = (1,!b)}
  let T := {i | (A.label (t i)).1 ≤ 2}
  have hs : NullMeasurableSet S L.pl := meas
  have ht := twist_support_finite w L A (mixed_trace_exact w) ξ hl (map_one ξ) t U inter
  have sub : S ⊆ T := by
    intro i hi
    change (A.label (t i)).1 ≤ 2
    rw [(flip i).mpr hi]
    exact Nat.le_succ 1
  apply tendsto_nhds_unique _ lim
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [((hd.mul_const (L.pl.real T)).eventually_lt_const
    (by simpa : 0 * L.pl.real T < ε))] with n hn
  obtain ⟨hi,eq⟩ := twist_plancherel_mass L.D L.h ξ hl t U inter
    L.pl L.H.unit L.hp (map_one ξ) (B n)
  have bound := harmonic_local_error hs sub ht hi 1 (δ n) (pos n).le
    (fun i h => (err n (t i)).2.1 h) (fun i => by
      have key : t i ∈ {x | A.label x = (1,b)} ↔ i ∈ S := flip i
      rw [← key]
      exact (err n (t i)).2.2)
  rw [one_mul,eq] at bound
  exact bound.trans_lt hn

variable (e : ℤˣ) (t : L.D.Ω → L.D.Ω)
    (V : ∀ i, L.D.X i ≃ₗᵢ[ℂ] L.D.X (t i))
    (act : ∀ i m z, L.D.ρ (t i) (L.H.e (projAt w m)) (V i z) =
      harmonicRatUnram w e m.val.det • V i (L.D.ρ i (L.H.e (projAt w m)) z))

include act in
theorem harmonic_residual_event (u : ℤˣ) :
    let σ := squarefreeBool (e*u)
    let ρ := squarefreeBool u
    {i | (twistPair A.label t i).2.1 = 1 ∧ (twistPair A.label t i).1.2 = σ} =
      {i | twistPair A.label t i = ((1,σ),(1,ρ))} ∧
    {i | twistPair A.label t i = ((1,σ),(1,ρ))} = {i | A.label i = (1,σ)} := by
  intro σ ρ
  have key (i) : (A.label (t i)).1 = (A.label i).1 ∧
      ((A.label i).1 = 1 → (A.label i).2 = σ → (A.label (t i)).2 = ρ) := by
    obtain ⟨hc,hs,_⟩ := harmonic_unramified_translates w L A i _ (harmonicRatUnram w e)
      (harmonic_rat_unram w e).2.1 (V i) (act i)
    refine ⟨hc,fun h hb => ?_⟩
    have ha := (harmonic_rat_unram w e).2.2 A.family.a (by
      rw [← A.family.common i]
      exact (A.family.fricke i).norm)
    rw [ha,h,pow_one,hb] at hs
    dsimp [σ,ρ] at hs ⊢
    rcases Int.units_eq_one_or e with rfl|rfl <;>
      rcases Int.units_eq_one_or u with rfl|rfl <;>
      cases ht : (A.label (t i)).2 <;>
      norm_num [ht,squarefreeBool,labelSign] at hs ⊢
  constructor <;> ext i <;>
    simp only [Set.mem_setOf_eq,twistPair,Prod.ext_iff,(key i).1]
  · exact ⟨fun h => ⟨h,h.1,(key i).2 h.1 h.2⟩,fun h => h.1⟩
  exact ⟨fun h => h.1,fun h => ⟨h,h.1,(key i).2 h.1 h.2⟩⟩

include act exh fell irr sep in
theorem harmonic_residual_mass (u : ℤˣ) :
    let S := fun a : ℤˣ => {i | (twistPair A.label t i).2.1 = 1 ∧
      (twistPair A.label t i).1.2 = squarefreeBool (e*a)}
    L.pl.real (S (-u)) = L.pl.real (S u) := by
  intro S
  have eq (a : ℤˣ) : S a = {i | A.label i = (1,squarefreeBool (e*a))} :=
    (harmonic_residual_event w L A e t V act a).1.trans
      (harmonic_residual_event w L A e t V act a).2
  have flip : squarefreeBool (e*(-u)) = !(squarefreeBool (e*u)) := by
    rw [mul_neg]
    rcases Int.units_eq_one_or (e*u) with h|h <;> rw [h] <;> decide
  rw [eq,eq,flip]
  exact harmonic_parity_mass w L A exh fell irr sep _

end


/-- The entire product in the squarefree count is independent of the
pattern, including the factors outside the residual primes. -/
theorem harmonic_residual_product {S : Type} [Fintype S]
    (E : Finset P) (l : P → ℕ) (w : S → P) (inj : Function.Injective w)
    (inside : ∀ p, w p ∈ E) (level : ∀ p, l (w p) = 1)
    (σ : P → ℤˣ)
    (M : ∀ v : P, TracePlace v (mixedTraceChar v) (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (A : ∀ v, MixedFamily v (M v)) (t : ∀ v, (M v).D.Ω → (M v).D.Ω)
    (exh : ∀ p, harmonicExhaustiveTemperedDual (w p) (M (w p)))
    (fell : ∀ p i, harmonicFell (M (w p)).D i)
    (irr : ∀ p i, harmonicHilbertIrred (M (w p)).D i)
    (sep : ∀ p i j, ∀ U : (M (w p)).D.X i ≃ₗᵢ[ℂ] (M (w p)).D.X j,
      (∀ g v, (M (w p)).D.ρ j g (U v) = U ((M (w p)).D.ρ i g v)) → i = j)
    (V : ∀ p i, (M (w p)).D.X i ≃ₗᵢ[ℂ] (M (w p)).D.X (t (w p) i))
    (act : ∀ p i m z, (M (w p)).D.ρ (t (w p) i) ((M (w p)).H.e (projAt (w p) m)) (V p i z) =
      harmonicRatUnram (w p) (σ (w p)) m.val.det •
        V p i ((M (w p)).D.ρ i ((M (w p)).H.e (projAt (w p) m)) z)) :
    let b := fun e => ∏ u ∈ E, (M u).pl.real {z |
      harmonicJointRule E l (squarefreeSigns w σ e) (fun _ => none) (fun _ => none) u
        (twistPair (A u).label (t u) z)}
    ∀ e, b e = b 1 := by
  intro b
  refine fun e => harmonic_pattern_constant b ?_ e
  intro p e
  refine prod_congr rfl fun u hu => ?_
  by_cases h : u = w p
  · subst u
    have eq (a : S → ℤˣ) : squarefreeSigns w σ a (w p) = squarefreeBool (σ (w p)*a p) := by
      rw [squarefreeSigns,inj.extend_apply]
    simp only [harmonicJointRule,if_pos (inside p),harmonicPrescribe,level p,eq,
      Function.update_self,reduceCtorEq,false_implies,implies_true,and_true]
    exact harmonic_residual_mass (w p) (M (w p)) (A (w p)) (exh p) (fell p) (irr p) (sep p)
      (σ (w p)) (t (w p)) (V p) (act p) (e p)
  have eq : squarefreeSigns w σ (Function.update e p (-e p)) u = squarefreeSigns w σ e u := by
    unfold squarefreeSigns
    by_cases h' : u ∈ Set.range w
    · obtain ⟨j,rfl⟩ := h'
      rw [inj.extend_apply,inj.extend_apply,Function.update_of_ne (fun he => h (congrArg w he))]
    rw [Function.extend_apply' _ _ _ h',Function.extend_apply' _ _ _ h']
  simp only [harmonicJointRule,if_pos hu,harmonicPrescribe,eq]

end QuadraticTwists.Hilbert.Hecke

