import HilbertLocalHaar

/-! §25. Unramified orbital bound on F_v². A determinant norm fixes
the order in the completed integer ring. No residue data are inputs. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain HeightOneSpectrum IsLocalRing MeasureTheory WithZeroMulInt
open NumberField.RingOfIntegers.HeightOneSpectrum
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "Kv" => v.adicCompletion F
local notation "Ov" => v.adicCompletionIntegers F
local notation "qv" => Ideal.absNorm v.asIdeal
local notation "inc" => algebraMap Ov Kv

theorem completion_power (p : Ov) (hp : Valued.v (p:Kv) = Multiplicative.ofAdd (-1:ℤ))
    (r : ℕ) : ‖inc (p^r)‖ = (qv:ℝ)^(-(r:ℝ)) := by
  rw [map_pow,norm_pow,Real.rpow_neg (by positivity),Real.rpow_natCast,← inv_pow]
  exact congrArg (fun t : ℝ => t^r) (prime_norm v p hp)

theorem determinant_lift (p : Ov) (hp : Valued.v (p:Kv) = Multiplicative.ofAdd (-1:ℤ))
    (r : ℕ) (z : Kv) (h : ‖z‖ = (qv:ℝ)^(-(r:ℝ))) :
    ∃ c : Ov, Associated c (p^r) ∧ inc c = z := by
  have he := h.trans (completion_power v p hp r).symm
  have hv : Valued.v z = Valued.v (inc (p^r)) := by
    apply (toNNReal_strictMono (one_lt_absNorm_nnreal v)).injective
    exact NNReal.coe_injective he
  obtain ⟨c,hc⟩ := (completion_integers v).exists_of_le_one
    (hv.le.trans ((completion_integers v).map_le_one _))
  rw [← hc] at hv
  exact ⟨c,associated_of_dvd_dvd ((completion_integers v).dvd_iff_le.mpr hv.ge)
    ((completion_integers v).dvd_iff_le.mpr hv.le),hc⟩

attribute [local instance] localMeas localBorel
local instance localProper : ProperSpace Kv := completion_proper v
local instance hHaar : (localHaar v).IsAddHaarMeasure := by unfold localHaar; infer_instance

theorem plane_id : plane inc = (Ov : Set Kv) ×ˢ (Ov : Set Kv) := by
  ext z
  constructor
  · rintro ⟨a,b,ha,hb⟩
    exact ⟨ha ▸ (show inc a ∈ Ov from a.property),hb ▸ (show inc b ∈ Ov from b.property)⟩
  · intro h
    exact ⟨⟨_,h.1⟩,⟨_,h.2⟩,rfl,rfl⟩

theorem integral_ball : (Ov : Set Kv) = Metric.closedBall (0:Kv) 1 := by
  ext x
  rw [Metric.mem_closedBall,dist_zero_right,completion_le]
  rfl

set_option maxHeartbeats 1500000 in
theorem completed_orbital (p : Ov) (hp : Valued.v (p:Kv) = Multiplicative.ofAdd (-1:ℤ))
    (r j : ℕ) (b : Kv) (hdet : ‖inc (p^j)‖^2 * ‖b‖ = (qv:ℝ)^(-(r:ℝ)))
    (f : Kv × Kv → ℂ) (hf : AEStronglyMeasurable f ((localHaar v).prod (localHaar v)))
    (hb : ∀ z, ‖f z‖ ≤ 1)
    (hs : ∀ z, f z ≠ 0 → ∀ i l, inc (p^j) * cell z.1 z.2 b i l ∈ Ov)
    (α : ℂ) (hα : ‖α‖ = (qv:ℝ)^(-(r:ℝ)/2)) :
    let μ := (localHaar v).prod (localHaar v)
    Integrable (fun z => α * f z) μ ∧
    massIntegral μ (fun z => α * f z) ≤ ((r:ℝ)+1)*Real.sqrt ‖b‖ := by
  letI := completion_dvr v
  have hir := completion_prime v p hp
  obtain ⟨c,hc,he⟩ := determinant_lift v p hp r (inc (p^j)^2*b)
    (by rw [norm_mul,norm_pow,hdet])
  intro μ
  refine dvr_good inc Subtype.coe_injective p hir r j qv (one_lt_absNorm v) ?_ c hc b he
    ?_ ?_ f hf hb (fun z hz i l => ⟨⟨_,hs z hz i l⟩,rfl⟩) (fun t => ‖t‖)
    (completion_power v p hp j) hdet α hα _ Filter.EventuallyEq.rfl
  · rw [← (IsDiscreteValuationRing.irreducible_iff_uniformizer p).mp hir,completion_card]
  · rw [plane_id,integral_ball]
    exact measurableSet_closedBall.prod measurableSet_closedBall
  · rw [plane_id,Measure.prod_prod,unit_mass,one_mul]

end QuadraticTwists.Hilbert.Hecke
