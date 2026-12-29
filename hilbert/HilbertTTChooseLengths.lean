import HilbertTTLengthSplit
import HilbertTTLengthReduce

/-! §27, v1 lines 6275–6322. Choose both shift vectors on a retained
dyadic box using an explicit threshold on the product of the weights.
The two-sided control of L refers to the actual local lengths. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Oscillation Boxes Real
open scoped Classical nonZeroDivisors
set_option maxHeartbeats 1000000

theorem tt_length_threshold {K G B a V L τ : ℝ} (hk : 1 ≤ K) (hB : 1 ≤ B)
    (ha : 0 < a) (ht : 0 < τ) (hg : K^τ < G)
    (hv : G^4 ≤ B*V) (hl : a*G^4 ≤ L)
    (hlarge : (max B a⁻¹)^τ⁻¹ ≤ K) :
    let δ := K^(-τ)
    let C := max B a⁻¹
    1 < min L (δ*V) ∧ δ*G^4 ≤ C*min L (δ*V) := by
  intro δ C
  have hk0 := zero_lt_one.trans_le hk
  have hτ := one_le_rpow hk ht.le
  have hg0 := zero_lt_one.trans_le (hτ.trans hg.le)
  have hd : 0 < δ := rpow_pos_of_pos hk0 _
  have hd1 : δ ≤ 1 := rpow_le_one_of_one_le_of_nonpos hk (neg_nonpos.mpr ht.le)
  have hc : 1 ≤ C := hB.trans (le_max_left _ _)
  have hc0 := zero_lt_one.trans_le hc
  have hck : C ≤ K^τ := by
    have he := rpow_le_rpow (rpow_nonneg hc0.le τ⁻¹) hlarge ht.le
    rwa [rpow_inv_rpow hc0.le ht.ne'] at he
  have hlt : C < δ*G^4 := by
    unfold δ
    rw [rpow_neg hk0.le,lt_inv_mul_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left hck (by positivity)).trans_lt ?_
    rw [← sq]
    exact (pow_lt_pow_left₀ hg (by positivity) (by decide : 2 ≠ 0)).trans_le
      (pow_le_pow_right₀ (hτ.trans hg.le) (by decide))
  have he : δ*G^4 ≤ C*min L (δ*V) := by
    rw [mul_min_of_nonneg _ _ hc0.le]
    have hv0 := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity : 0 < G^4) hv)
      (zero_le_one.trans hB)
    have hl0 := lt_of_lt_of_le (by positivity : 0 < a*G^4) hl
    exact le_min ((mul_le_of_le_one_left (by positivity) hd1).trans
      (((le_inv_mul_iff₀ ha).mpr hl).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hl0.le)))
      ((mul_le_mul_of_nonneg_left hv hd.le).trans
        (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  exact ⟨lt_of_mul_lt_mul_left (by rw [mul_one]; exact hlt.trans_le he) hc0.le,he⟩

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "d" => Fintype.card (InfinitePlace F)
local notation "a₀" => arch IsTotallyReal.isReal

theorem tt_choose_lengths (I : FractionalIdeal (𝓞 F)⁰ F) (p : F × F)
    (h : V → ℕ) (hh : ∀ v, 2 ≤ h v) (T R c τ : ℝ)
    (ht : 1 ≤ T) (hR : 1 ≤ R) (hc : 0 < c) (hc' : c ≤ 1) (htau : 0 < τ)
    (hz : p.1 ∈ groupOf I) (hw : p.2 ∈ groupOf I) (hz0 : p.1 ≠ 0) (hw0 : p.2 ≠ 0)
    (ha : ∀ v, T^(1/(d:ℝ))/R ≤ a₀ (p.1+p.2) v) :
    let k := fun v => 2*(h v:ℝ)
    let K := ∏ v, k v
    let U := fun v => side ((ttSignedIndex p.1).1 v)
    let W := fun v => side ((ttSignedIndex p.2).1 v)
    let m := fun v => min (U v) (W v)
    let r := fun v => m v/max (U v) (W v)
    let ρ := ∏ v, r v
    let G := ttLengthGain K T ρ
    let A := ttActiveSet p
    let B := (4*R)^d
    let C := max B ((c^2)^d)⁻¹
    let δ := K^(-τ)
    T ≤ K^((2:ℝ)/3) → ¬ttBadInactive h K p → C^τ⁻¹ ≤ K → K^τ < G →
    A.Nonempty ∧ ∃ H J : V → ℝ,
      (∀ v, 0 < H v ∧ H v ≤ c*m v ∧ 0 < J v ∧ J v ≤ c*U v) ∧
      c^d*G^2 ≤ B^2*(∏ v, H v) ∧ c^d*(δ*G^4) ≤ B*(∏ v, J v) ∧
      (c^d)^2*(δ*G^6) ≤ B^3*((∏ v, H v)*(∏ v, J v)) ∧
      let L := ∏ v ∈ A, max 1 (k v*√(r v)*(H v*J v)/(m v*U v))
      L = min (ttLengthMax A k r c) (δ*(∏ v, W v)) ∧
      1 < L ∧ δ*G^4 ≤ C*L ∧ L ≤ δ*(∏ v, W v) := by
  intro k K U W m r ρ G A B C δ htu hi hlarge hg
  obtain ⟨_,_,hgeo⟩ := tt_dyadic_geometry I
  obtain ⟨hl,_,hM,hm,huv,_⟩ := hgeo T R U W _ _ _ ht hR ha hz hw hz0 hw0 rfl
    (fun v => ((tt_signed_index_iff _ hz0 _).mp rfl v).1)
    (fun v => ((tt_signed_index_iff _ hw0 _).mp rfl v).1)
  obtain ⟨_,hmax,_,h4L,h4,hu,hact⟩ := tt_length_retained p h hh T R c ht hR hc hc' htu hi hl
  have hk : 1 ≤ K := by
    simpa only [prod_const_one] using prod_le_prod (s:=univ) (f:=fun _ : V => (1:ℝ))
      (g:=k) (fun _ _ => zero_le_one) (fun v _ => by
        have hv : 2 ≤ (h v:ℝ) := by exact_mod_cast hh v
        change (1:ℝ) ≤ 2*(h v:ℝ)
        linarith)
  have hg1 := (one_le_rpow hk htau.le).trans_lt hg
  have hB : 1 ≤ B := one_le_pow₀ (by linarith)
  have hW := h4.trans (mul_le_mul_of_nonneg_left (le_min_iff.mp hu).2 (zero_le_one.trans hB))
  obtain ⟨hmin,hcost⟩ := tt_length_threshold hk hB (by positivity) htau hg hW h4L hlarge
  let L := min (ttLengthMax A k r c) (δ*(∏ v, W v))
  let q := fun v => c^2*(k v*√(r v))
  obtain ⟨s,hs,_,_,_,hL,hprod⟩ := tt_length_reduce A q L hmin.le (min_le_left _ _)
  have hm0 (v) : 0 < m v := lt_min (side_pos _) (side_pos _)
  have hu0 (v) : 0 < U v := side_pos _
  have hmax0 (v) : 0 < max (U v) (W v) := (hu0 v).trans_le (le_max_left _ _)
  have hr (v) : 0 < r v := div_pos (hm0 v) (hmax0 v)
  have hr1 : ρ ≤ 1 := prod_le_one (fun v _ => (hr v).le)
    (fun v _ => (div_le_one (hmax0 v)).mpr ((min_le_left _ _).trans (le_max_left _ _)))
  have hd : 0 < δ := rpow_pos_of_pos (zero_lt_one.trans_le hk) _
  have hd' : δ ≤ 1 := rpow_le_one_of_one_le_of_nonpos hk (neg_nonpos.mpr htau.le)
  have hD : 1 ≤ ttBoxStretch T U W := by
    unfold ttBoxStretch
    simpa only [prod_const_one] using prod_le_prod (s:=univ) (f:=fun _ : V => (1:ℝ))
      (g:=fun v => max 1 (max (U v) (W v) / T^(1/(d:ℝ))))
      (fun _ _ => zero_le_one) (fun _ _ => le_max_left _ _)
  have h6 := (tt_length_product hk ht htu (prod_pos fun v _ => hr v) hr1 hB
    ((le_mul_of_one_le_right (zero_le_one.trans ht) hD).trans hM) hm
    (le_min_iff.mp hu).1 huv (zero_lt_one.trans (hmin.trans_le (min_le_left _ _)))
    hmax hd hd' hg1.le).2.2
  obtain ⟨b,_,hb,hp⟩ := tt_length_split m U s c B δ G hm0 (fun v => min_le_left _ _) hs
    hc hB hd hd' hg1.le h4 (by rw [hprod]; exact h6)
  let H := fun v => c*m v*s v^b
  let J := fun v => c*U v*s v^(1-b)
  refine ⟨hact hg1,H,J,fun v => ⟨(hb v).1,(hb v).2.1,(hb v).2.2.1,(hb v).2.2.2.1⟩,
    hp.2.2.1,hp.2.2.2.1,hp.2.1,?_⟩
  have he : (∏ v ∈ A, max 1 (k v*√(r v)*(H v*J v)/(m v*U v))) = L := by
    refine (prod_congr rfl ?_).trans hL
    intro v _
    have hv : H v*J v = c^2*(m v*U v)*s v := (hb v).2.2.2.2
    rw [hv]
    congr 1
    unfold q
    apply (div_eq_iff (mul_pos (hm0 v) (hu0 v)).ne').mpr
    ring
  exact ⟨he,he.symm ▸ hmin,by rw [he]; exact hcost,he.le.trans (min_le_right _ _)⟩

end QuadraticTwists.Hilbert.Hecke
