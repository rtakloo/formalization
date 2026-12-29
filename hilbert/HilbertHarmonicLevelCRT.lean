import HilbertHarmonicComponentCover
import HilbertHarmonicIdeleCharacter
import Mathlib.Data.Nat.ChineseRemainder

/-! §30, v1 lines 7022–7025. Two simultaneous integral shears put
integral invertible representatives in the requested finite level. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain.HeightOneSpectrum
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
local notation "P" => FinitePlace ℚ
local notation "q" => harmonicRatNorm

theorem harmonic_crt_local (w : P) (r : ℕ) (z : fieldAt w) (hz : ‖z‖ ≤ 1) :
    ∃ b : ℕ, ∀ n : ℕ, n ≡ b [MOD q w ^ r] → ‖(n:fieldAt w) - z‖ ≤ ((q w:ℝ)^r)⁻¹ := by
  suffices ∀ p : ℕ, p.Prime → ∀ x : fieldAt (harmonicRatPlace p), ‖x‖ ≤ 1 →
      ∃ b : ℕ, ∀ n : ℕ, n ≡ b [MOD p ^ r] →
        ‖(n:fieldAt (harmonicRatPlace p)) - x‖ ≤ ((p:ℝ)^r)⁻¹ by
    have h := this (q w) (harmonic_rat_prime w)
    rw [harmonic_rat_inverse] at h
    exact h z hz
  intro p hp x hx
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨e,he⟩ := harmonic_completion (p:=p)
  let y : ℤ_[p] := ⟨e x, by rw [he]; exact hx⟩
  letI : NeZero (p^r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine ⟨(PadicInt.toZModPow r y).val,?_⟩
  intro n hn
  have h : ‖(n:ℤ_[p]) - y‖ ≤ (p:ℝ)^(-(r:ℤ)) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow,← PadicInt.ker_toZModPow,RingHom.mem_ker,
      map_sub,map_natCast,sub_eq_zero,(ZMod.natCast_eq_natCast_iff ..).mpr hn,ZMod.natCast_zmod_val]
  rw [← he,map_sub,map_natCast]
  simpa only [PadicInt.norm_def,PadicInt.coe_sub,PadicInt.coe_natCast,y,zpow_neg,zpow_natCast] using h

theorem harmonic_crt_simultaneous (E : Finset P) (r : P → ℕ)
    (x : ∀ w : P, fieldAt w) (hx : ∀ w ∈ E, ‖x w‖ ≤ 1) :
    ∃ n : ℕ, ∀ w ∈ E, ‖(n:fieldAt w)-x w‖ ≤ ((q w:ℝ)^(r w))⁻¹ := by
  choose! a ha using fun w hw => harmonic_crt_local w (r w) (x w) (hx w hw)
  obtain ⟨n,hn⟩ := Nat.chineseRemainderOfFinset a (fun w => q w ^ r w) E
    (fun w _ => pow_ne_zero _ (harmonic_rat_prime w).ne_zero) (by
      intro i _ j _ hij
      apply Nat.coprime_pow_primes _ _ (harmonic_rat_prime i) (harmonic_rat_prime j)
      intro h
      apply hij
      exact (harmonic_rat_inverse i).symm.trans
        ((congrArg harmonicRatPlace h).trans (harmonic_rat_inverse j)))
  exact ⟨n,fun w hw => ha w hw n (hn w hw)⟩

theorem harmonic_crt_nat (w : P) (n : ℕ) : ‖(n:fieldAt w)‖ ≤ 1 := by
  rw [completion_le,← map_natCast (algebraMap (𝓞 ℚ) (fieldAt w)),
    valuedAdicCompletion_eq_valuation]
  exact w.maximalIdeal.valuation_le_one _

theorem harmonic_crt_unit (w : P) (x y : fieldAt w) (hx : ‖x‖ = 1) (hy : ‖y‖ < 1) :
    ‖x+y‖ = 1 := by
  apply le_antisymm ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx.le hy.le))
  by_contra! h
  have e := (IsUltrametricDist.norm_add_le_max (x+y) (-y)).trans_lt
    (max_lt h (by rwa [norm_neg]))
  simp [hx] at e

theorem harmonic_crt_shears (E : Finset P) (r : P → ℕ) (away : ∀ w ∉ E, r w = 0)
    (m : ∀ w : P, InvertibleAt w) (hm : ∀ w, levelRep w 0 (m w)) :
    ∃ u v : ℕ, ∀ w, ‖(v:fieldAt w) * ((m w).val 0 0 + u * (m w).val 1 0) +
      (m w).val 1 0‖ ≤ ((q w:ℝ)^(r w))⁻¹ := by
  let a := fun w => (m w).val 0 0
  let c := fun w => (m w).val 1 0
  have ha (w) : ‖a w‖ ≤ 1 := (hm w).2.1
  have hc (w) : ‖c w‖ ≤ 1 := by simpa using (hm w).2.2.2.1
  let t := fun w => if ‖a w‖ = 1 then (0:fieldAt w) else 1
  obtain ⟨u,hu⟩ := harmonic_crt_simultaneous E (fun _ => 1) t (by
    intro w _
    unfold t
    split <;> simp)
  let b := fun w => a w + u * c w
  have hb (w) : ‖b w‖ ≤ 1 := by
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_mul]
    exact max_le (ha w) ((mul_le_of_le_one_left (norm_nonneg _) (harmonic_crt_nat w u)).trans (hc w))
  have hunit (w) (hw : w ∈ E) : ‖b w‖ = 1 := by
    have he := hu w hw
    rw [pow_one] at he
    have hq : 1 < (q w:ℝ) := by exact_mod_cast (harmonic_rat_prime w).one_lt
    have ht := he.trans_lt (inv_lt_one_of_one_lt₀ hq)
    unfold t at ht
    unfold b
    split at ht
    · rename_i e
      rw [sub_zero] at ht
      apply harmonic_crt_unit w _ _ e
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hc w)).trans_lt ht
    rename_i e
    have hn := lt_of_le_of_ne (ha w) e
    have hu' := harmonic_crt_unit w 1 _ (norm_one) ht
    rw [add_comm,sub_add_cancel] at hu'
    have hc' : ‖c w‖ = 1 := by
      by_contra h
      have bad := lt_of_le_of_ne (hc w) h
      obtain ⟨hd,_,h01,_,h11⟩ := hm w
      apply (lt_irrefl (1:ℝ))
      calc
        1 = ‖(m w).val.det‖ := hd.symm
        _ < 1 := by
          rw [Matrix.det_fin_two,sub_eq_add_neg]
          apply (IsUltrametricDist.norm_add_le_max _ _).trans_lt
          rw [norm_neg,norm_mul,norm_mul]
          exact max_lt ((mul_le_of_le_one_right (norm_nonneg _) h11).trans_lt hn)
            ((mul_le_of_le_one_left (norm_nonneg _) h01).trans_lt bad)
    rw [add_comm]
    exact harmonic_crt_unit w _ _ (by rw [norm_mul,hu',hc',one_mul]) hn
  obtain ⟨v,hv⟩ := harmonic_crt_simultaneous E r (fun w => -(c w) / b w) (by
    intro w hw
    rw [norm_div,norm_neg,hunit w hw,div_one]
    exact hc w)
  refine ⟨u,v,fun w => ?_⟩
  change ‖(v:fieldAt w)*b w+c w‖ ≤ _
  by_cases hw : w ∈ E
  · have hne := norm_ne_zero_iff.mp ((hunit w hw).trans_ne one_ne_zero)
    have he : (v:fieldAt w)*b w+c w = ((v:fieldAt w) - -c w / b w)*b w := by
      rw [sub_mul,div_mul_cancel₀ _ hne,sub_neg_eq_add]
    rw [he,norm_mul,hunit w hw,mul_one]
    exact hv w hw
  rw [away w hw,pow_zero,inv_one]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  rw [norm_mul]
  exact max_le ((mul_le_of_le_one_left (norm_nonneg _) (harmonic_crt_nat w v)).trans (hb w)) (hc w)

theorem harmonic_crt_row (w : P) (n : ℕ) (x y : fieldAt w)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + n*y‖ ≤ 1 := by
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  rw [norm_mul]
  exact max_le hx ((mul_le_of_le_one_left (norm_nonneg _) (harmonic_crt_nat w n)).trans hy)

theorem harmonic_crt_cover (N : Ideal (𝓞 ℚ)) (E : Finset P)
    (away : ∀ w ∉ E, localExponent N w = 0)
    (clear : ∀ a : FinitePGL ℚ, ∃ γ : LocalPGL ℚ,
      ∀ w : P, (finiteDiagonal ℚ γ * a) w ∈ kOneImage w 0) :
    harmonicComponentDense N := by
  apply harmonic_component_cover N
  intro a
  obtain ⟨γ,hγ⟩ := clear a
  simp_rw [kOneImage_eq,Set.mem_image] at hγ
  choose m hm he using hγ
  change ∀ w, levelRep w 0 (m w) at hm
  obtain ⟨u,v,huv⟩ := harmonic_crt_shears E (localExponent N) away m hm
  let A : (LocalMat ℚ)ˣ := Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![1,(u:ℚ);v,(v:ℚ)*u+1] (by rw [Matrix.det_fin_two]; simp; intro h; ring_nf at h; exact one_ne_zero h)
  refine ⟨localClass A * γ,?_⟩
  rw [map_mul,mul_assoc]
  intro w
  rw [kOneImage_eq]
  let M : LocalMat (fieldAt w) := !![1,(u:fieldAt w);v,(v:fieldAt w)*u+1]
  have hd : M.det = 1 := by simp [M,Matrix.det_fin_two]; ring
  let b : InvertibleAt w := ⟨M * (m w).val,by
    rw [Matrix.det_mul,hd,one_mul]
    exact (m w).property⟩
  refine ⟨b,?_,?_⟩
  · change levelRep w _ b
    obtain ⟨hdet,h00,h01,h10,h11⟩ := hm w
    rw [pow_zero,inv_one] at h10
    have c0 := harmonic_crt_row w u _ _ h00 h10
    have c1 := harmonic_crt_row w u _ _ h01 h11
    have e (j : Fin 2) : b.val 1 j =
        v * ((m w).val 0 j + u * (m w).val 1 j) + (m w).val 1 j := by
      simp [b,M,Matrix.mul_apply,Fin.sum_univ_two]
      ring
    refine ⟨?_,?_,?_,?_,?_⟩
    · change ‖(M * (m w).val).det‖ = 1
      rw [Matrix.det_mul,hd,one_mul,hdet]
    · simpa [b,M,Matrix.mul_apply,Fin.sum_univ_two] using c0
    · simpa [b,M,Matrix.mul_apply,Fin.sum_univ_two] using c1
    · rw [e]
      exact huv w
    · rw [e,add_comm]
      exact harmonic_crt_row w v _ _ h11 c1
  change localClass (detUnit b) = localClass (mapUnits₂ (finiteEmbedding w) A) *
    (finiteDiagonal ℚ γ * a) w
  have eq : localClass (detUnit (m w)) = (finiteDiagonal ℚ γ * a) w := he w
  rw [← eq,← map_mul]
  apply congrArg localClass
  apply Units.ext
  rw [Units.val_mul,mapUnits₂_val,detUnit_val,detUnit_val]
  change M * (m w).val = (finiteEmbedding w).mapMatrix !![1,(u:ℚ);v,(v:ℚ)*u+1] * (m w).val
  congr 1
  ext i j
  fin_cases i <;> fin_cases j
  · change (1 : fieldAt w) = finiteEmbedding w 1
    rw [map_one]
  · change (u : fieldAt w) = finiteEmbedding w (u:ℚ)
    rw [map_natCast]
  · change (v : fieldAt w) = finiteEmbedding w (v:ℚ)
    rw [map_natCast]
  · change (v:fieldAt w) * u + 1 = finiteEmbedding w ((v:ℚ)*u+1)
    rw [map_add,map_mul,map_natCast,map_natCast,map_one]

end QuadraticTwists.Hilbert.Hecke
