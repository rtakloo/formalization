import HilbertHarmonicEulerRay

/-!
# §28, v1 lines 6682–6686. Constructing all incomplete functions from one full ray

The product over the good places converges independently by WW-F302.
Splitting off the finite product therefore identifies the cleared function
on the ray without an input incomplete L-function. The same construction
works simultaneously after deleting any additional finite set of places.
-/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter Finset
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable (E : Finset (FinitePlace F)) {a d : FinitePlace F → ℂ}
  {α : FinitePlace F → ℂˣ} {Z : ℂ → ℂ}

def harmonicIncomplete (a d : P → ℂ) (Z : ℂ → ℂ) (s : ℂ) :=
  Z s * ∏ w ∈ E, harmonicEulerPoly w (a w) (d w) s

theorem harmonic_incomplete_entire (a d : P → ℂ) (hz : Differentiable ℂ Z) :
    Differentiable ℂ (harmonicIncomplete E a d Z) :=
  hz.mul (Differentiable.finset_prod (fun w _ => harmonic_poly_entire w _ _))

theorem harmonic_complete_prod
    (hg : ∀ w ∉ E, a w + d w = (α w:ℂ)+(α w:ℂ)⁻¹ ∧ a w * d w = 1)
    {s z : ℂ}
    (hp : HasProd (fun w : {w : P // w ∉ E} =>
      goodEuler w.val (α w.val) (α w.val:ℂ)⁻¹ s) z) :
    HasProd (fun w => goodEuler w (a w) (d w) s)
      (z * ∏ w ∈ E, goodEuler w (a w) (d w) s) := by
  let f := fun w : P => goodEuler w (a w) (d w) s
  have hc : HasProd (fun w : {w : P // w ∉ E} => f w.val) z := by
    refine hp.congr_fun fun w => ?_
    exact harmonic_euler_roots w.val (hg _ w.property).1
      ((hg _ w.property).2.trans (mul_inv_cancel₀ (α w.val).ne_zero).symm) s
  exact HasProd.compl_mul (s:=(E : Set P)) (f:=f) hc (E.hasProd f)

/-- Construct the incomplete ray even before using analyticity of Z. -/
theorem harmonic_incomplete_ray
    (ha : ∀ w ∉ E, ‖(α w:ℂ)‖ = 1)
    (hg : ∀ w ∉ E, a w + d w = (α w:ℂ)+(α w:ℂ)⁻¹ ∧ a w * d w = 1)
    (ht : ∀ w ∈ E, ‖a w‖ ≤ 1 ∧ ‖d w‖ ≤ 1)
    (rz : harmonicFullRay a d Z) :
    MixedEulerRay E α (harmonicIncomplete E a d Z) := by
  obtain ⟨B,hB⟩ := rz
  refine ⟨max B 1,?_⟩
  intro x hx
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hx
  obtain ⟨z,_,hp⟩ := (good_euler_product E (fun w => (α w.val:ℂ))
    (fun w => ha _ w.property) (x:ℂ) h2).2
  unfold harmonicIncomplete
  rw [hB x h1,(harmonic_complete_prod E hg hp).tprod_eq,hp.tprod_eq]
  simp_rw [harmonic_poly_inv]
  rw [prod_inv_distrib,mul_assoc,mul_inv_cancel₀
    (harmonic_local_euler_ne E ht x (zero_lt_one.trans h2)),mul_one]

/-- After construction, the incomplete continuation identifies the full
product throughout the right half-plane. -/
theorem harmonic_full_product
    (ha : ∀ w ∉ E, ‖(α w:ℂ)‖ = 1)
    (hg : ∀ w ∉ E, a w + d w = (α w:ℂ)+(α w:ℂ)⁻¹ ∧ a w * d w = 1)
    (ht : ∀ w ∈ E, ‖a w‖ ≤ 1 ∧ ‖d w‖ ≤ 1)
    (hz : Differentiable ℂ Z) (rz : harmonicFullRay a d Z)
    (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun w => goodEuler w (a w) (d w) s) (Z s) ∧ Z s ≠ 0 := by
  have hr := harmonic_incomplete_ray E ha hg ht rz
  have hd := harmonic_incomplete_entire E a d hz
  have hp := mixed_ray_product E α ha _ hd hr s hs
  obtain ⟨z,hn,hp'⟩ := (good_euler_product E (fun w => (α w.val:ℂ))
    (fun w => ha _ w.property) s hs).2
  have hs' := zero_lt_one.trans hs
  rw [harmonic_restore_euler E ha hg ht hd hr hz rz s hs']
  exact ⟨harmonic_complete_prod E hg hp,
    mul_ne_zero ((hp.unique hp').trans_ne hn) (harmonic_local_euler_ne E ht s hs')⟩

theorem harmonic_good_root_norm {b c : ℂ} {u : ℂˣ}
    (hu : ‖(u:ℂ)‖ = 1) (hs : b+c = (u:ℂ)+(u:ℂ)⁻¹) (hp : b*c = 1) :
    ‖b‖ = 1 ∧ ‖c‖ = 1 := by
  have h : (b - (u:ℂ)) * (b - (u:ℂ)⁻¹) = 0 := by
    linear_combination b * hs - hp + mul_inv_cancel₀ u.ne_zero
  have hb : ‖b‖ = 1 := by
    rcases mul_eq_zero.mp h with h | h
    · rw [sub_eq_zero.mp h,hu]
    · rw [sub_eq_zero.mp h,norm_inv,hu,inv_one]
  refine ⟨hb,?_⟩
  have hc := congrArg norm hp
  rwa [norm_mul,hb,one_mul,norm_one] at hc

theorem harmonic_incomplete_enlarge
    (hg : ∀ w ∉ E, a w + d w = (α w:ℂ)+(α w:ℂ)⁻¹ ∧ a w * d w = 1)
    (Z : ℂ → ℂ) {T : Finset P} (h : E ⊆ T) (s : ℂ) :
    harmonicIncomplete T a d Z s = harmonicIncomplete E a d Z s *
      ∏ w ∈ T \ E, harmonicEulerPoly w (α w) (α w:ℂ)⁻¹ s := by
  unfold harmonicIncomplete
  rw [← prod_sdiff h,mul_comm (∏ w ∈ T \ E, _),← mul_assoc]
  congr 1
  refine prod_congr rfl fun w hw => ?_
  obtain ⟨ht,hp⟩ := hg w (mem_sdiff.mp hw).2
  simp only [harmonicEulerPoly,ht,hp,mul_inv_cancel₀ (α w).ne_zero]

/-- No further temperedness hypotheses are needed when enlarging E. -/
theorem harmonic_incomplete_data
    (ha : ∀ w ∉ E, ‖(α w:ℂ)‖ = 1)
    (hg : ∀ w ∉ E, a w + d w = (α w:ℂ)+(α w:ℂ)⁻¹ ∧ a w * d w = 1)
    (ht : ∀ w ∈ E, ‖a w‖ ≤ 1 ∧ ‖d w‖ ≤ 1)
    (hz : Differentiable ℂ Z) (rz : harmonicFullRay a d Z)
    (T : Finset P) (h : E ⊆ T) :
    let L := harmonicIncomplete T a d Z
    Differentiable ℂ L ∧ MixedEulerRay T α L ∧
    (∀ w ∉ T, ‖(α w:ℂ)‖ = 1) ∧
    (∀ w ∈ T, ‖a w‖ ≤ 1 ∧ ‖d w‖ ≤ 1) ∧
    (∀ x : ℝ, ((L x).re : ℂ) = L x) ∧
    (∀ s : ℂ, 0 < s.re → Z s = L s * ∏ w ∈ T, goodEuler w (a w) (d w) s) := by
  intro L
  have ht' : ∀ w ∈ T, ‖a w‖ ≤ 1 ∧ ‖d w‖ ≤ 1 := by
    intro w _
    by_cases hw : w ∈ E
    · exact ht w hw
    obtain ⟨hb,hc⟩ := harmonic_good_root_norm (ha w hw) (hg w hw).1 (hg w hw).2
    exact ⟨hb.le,hc.le⟩
  have ha' : ∀ w ∉ T, ‖(α w:ℂ)‖ = 1 := fun w hw => ha w (mt (@h w) hw)
  have hg' : ∀ w ∉ T, a w + d w = (α w:ℂ)+(α w:ℂ)⁻¹ ∧ a w * d w = 1 :=
    fun w hw => hg w (mt (@h w) hw)
  have hd := harmonic_incomplete_entire T a d hz
  have hr := harmonic_incomplete_ray T ha' hg' ht' rz
  exact ⟨hd,hr,ha',ht',fun x => Complex.conj_eq_iff_re.mp (mixed_ray_real T α ha' L hd hr x),
    harmonic_restore_euler T ha' hg' ht' hd hr hz rz⟩

/-- Choose a single family for all enlargements, with the complex center
used in harmonic_packet_rows and the real center used in omittedEulerLaw.
The eventual threshold in the conclusion is independent of T and U. -/
theorem harmonic_incomplete_family {ι : Type} (Ω : ℕ → Finset ι)
    (u : ℕ → ι → P → ℂˣ) (W : ℕ → ι → ℂ)
    (unit : ∀ᶠ k in atTop, ∀ i ∈ Ω k, ∀ w ∉ E, ‖(u k i w:ℂ)‖ = 1)
    (fullRay : ∀ᶠ k in atTop, ∀ i ∈ Ω k, ∃ (M : ℂ → ℂ) (b c : P → ℂ),
      Differentiable ℂ M ∧ harmonicFullRay b c M ∧ W k i = M (1/2) ∧
      (∀ w ∉ E, b w + c w = (u k i w:ℂ)+(u k i w:ℂ)⁻¹ ∧ b w * c w = 1) ∧
      (∀ w ∈ E, ‖b w‖ ≤ 1 ∧ ‖c w‖ ≤ 1)) :
    ∃ L : Finset P → ℕ → ι → ℂ → ℂ, ∀ᶠ k in atTop, ∀ i ∈ Ω k,
      ∀ T : Finset P, E ⊆ T →
      (Differentiable ℂ (L T k i) ∧ MixedEulerRay T (u k i) (L T k i) ∧
        ∀ w ∉ T, ‖(u k i w:ℂ)‖ = 1) ∧
      (∃ b c : P → ℂ, (∀ w ∈ T, ‖b w‖ ≤ 1 ∧ ‖c w‖ ≤ 1) ∧
        W k i = L T k i (1/2) * ∏ w ∈ T, goodEuler w (b w) (c w) (1/2)) ∧
      omittedEulerLaw T (L T k i (1/2)).re (W k i) ∧
      ∀ U : Finset P, T ⊆ U → ∀ s : ℂ, L U k i s = L T k i s *
        ∏ w ∈ U \ T, harmonicEulerPoly w (u k i w) (u k i w:ℂ)⁻¹ s := by
  obtain ⟨k₀,h⟩ := eventually_atTop.1 fullRay
  choose! M b c hm using h
  refine ⟨fun T k i => harmonicIncomplete T (b k i) (c k i) (M k i),?_⟩
  filter_upwards [eventually_ge_atTop k₀,unit] with k hk hu
  intro i hi T hT
  obtain ⟨hz,rz,hw,hg,ht⟩ := hm k hk i hi
  obtain ⟨hd,hr,ha,ht',hreal,hrestore⟩ :=
    harmonic_incomplete_data E (hu i hi) hg ht hz rz T hT
  have hc := hw.trans (hrestore (1/2) (by norm_num))
  refine ⟨⟨hd,hr,ha⟩,⟨b k i,c k i,ht',hc⟩,⟨b k i,c k i,ht',?_⟩,?_⟩
  · have he := hreal (1/2)
    simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at he
    rw [he]
    exact hc
  · intro U hU s
    exact harmonic_incomplete_enlarge T (α:=u k i) (a:=b k i) (d:=c k i)
      (fun w hw => hg w (mt (@hT w) hw)) (M k i) hU s

end QuadraticTwists.Hilbert.Hecke
