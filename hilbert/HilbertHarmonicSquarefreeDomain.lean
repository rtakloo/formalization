import HilbertHarmonicAtkinDomain
import HilbertHarmonicGammaNormalizer

/-! §22, 5091–92. Squarefree domains built from level one. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Set Matrix
open scoped Classical Pointwise
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℤ
attribute [local instance] harmonicGammaMeas harmonic_gamma_countable harmonic_gamma_singleton
  harmonic_gamma_action
set_option maxHeartbeats 3000000

theorem harmonic_squarefree_domain (μ : Measure ℂ)
    [∀ m, SMulInvariantMeasure (harmonicGamma m) ℂ μ]
    (pos : ∀ᵐ z ∂μ, 0 < z.im) (S : Set ℂ)
    (hs : IsFundamentalDomain (harmonicGamma 1) S μ) (N : ℕ) (hN : Squarefree N) :
    ∃ s, IsFundamentalDomain (harmonicGamma N) s μ ∧
      ∃ T : Finset Mat, (∀ A ∈ T, A.det = 1) ∧ s = ⋃ A ∈ T, harmonicGammaMap A '' S := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases one : N = 1
    · subst N
      refine ⟨S,hs,{1},by simp,?_⟩
      simp [show harmonicGammaMap 1 = id from funext harmonic_gamma_one]
    obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd one
    let m := N/p
    have mul : p*m = N := Nat.mul_div_cancel' dv
    have sm : Squarefree m := (show Squarefree (p*m) by rwa [mul]).of_mul_right
    have lt : m < N := Nat.div_lt_self (Nat.pos_of_ne_zero hN.ne_zero) hp.one_lt
    obtain ⟨s,dom,T,det,eq⟩ := ih m lt sm
    obtain ⟨b,d,bez,_⟩ := harmonic_atkin_matrix N p hN hp dv
    let R := harmonicTraceRep p m b d
    have hd (q) : (R q).det = 1 := (harmonic_trace_level p m b d bez q).1
    have domain := (harmonic_gamma_domain p m hp b d bez μ pos s dom).1
    rw [mul] at domain
    let U := Finset.univ.biUnion fun q => T.image (fun A => R q * A)
    refine ⟨_,domain,U,?_,?_⟩
    · intro B hb
      obtain ⟨q,_,hq⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hq
      rw [det_mul,hd,det A ha,one_mul]
    ext z
    constructor
    · intro hz
      obtain ⟨q,y,hy,rfl⟩ := Set.mem_iUnion.mp hz
      rw [eq] at hy
      obtain ⟨A,hA⟩ := Set.mem_iUnion.mp hy
      obtain ⟨ha,x,hx,rfl⟩ := Set.mem_iUnion.mp hA
      have inU : R q * A ∈ U := Finset.mem_biUnion.mpr
        ⟨q,Finset.mem_univ _,Finset.mem_image.mpr ⟨A,ha,rfl⟩⟩
      exact Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨inU,x,hx,harmonic_gamma_mul _ _ (det A ha) x⟩⟩
    intro hz
    obtain ⟨B,hB⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hb,x,hx,rfl⟩ := Set.mem_iUnion.mp hB
    obtain ⟨q,_,hq⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hq
    rw [harmonic_gamma_mul _ _ (det A ha),eq]
    exact Set.mem_iUnion.mpr ⟨q,_,Set.mem_iUnion.mpr ⟨A,Set.mem_iUnion.mpr ⟨ha,x,hx,rfl⟩⟩,rfl⟩

theorem harmonic_squarefree_domains_tiles (μ : Measure ℂ)
    (pos : ∀ᵐ z ∂μ, 0 < z.im)
    (pres : ∀ A : Mat, 0 < A.det → MeasurePreserving (harmonicGammaMap A) μ μ)
    (S : Set ℂ) (hs : IsFundamentalDomain (harmonicGamma 1) S μ)
    (N : ℕ) (hN : Squarefree N) :
    (∀ m, m ∣ N → ∃ s, IsFundamentalDomain (harmonicGamma m) s μ ∧
      ∃ T : Finset Mat, (∀ A ∈ T, A.det = 1) ∧ s = ⋃ A ∈ T, harmonicGammaMap A '' S) ∧
    ∀ p : ℕ, p.Prime → p ∣ N → harmonicPrimeTiling (harmonicGamma N) μ p (N/p) := by
  letI inv : ∀ m, SMulInvariantMeasure (harmonicGamma m) ℂ μ := by
    intro m
    constructor
    intro g s hs'
    obtain ⟨A,ha,_,act⟩ := g.property
    have h := pres A (by rw [ha]; exact one_pos)
    have eq : (fun z : ℂ => g • z) = harmonicGammaMap A := funext act
    rw [eq,← Measure.map_apply h.measurable hs',h.map_eq]
  have domains := fun m (dv : m ∣ N) =>
    harmonic_squarefree_domain μ pos S hs m (hN.squarefree_of_dvd dv)
  refine ⟨domains,harmonic_squarefree_tiling N hN μ pos ?_ ?_ ?_⟩
  · intro m dv
    obtain ⟨s,dom,_⟩ := domains m dv
    exact ⟨s,dom⟩
  · intro p m hp _ b d bez
    obtain ⟨W,fw,bw,act,_,norm⟩ := harmonic_gamma_normalizer p m hp.ne_zero b d bez
    exact ⟨W,fw,bw,act,norm⟩
  intro p m hp _ b d bez
  let A : Mat := !![p,b; (p:ℤ)*m,(p:ℤ)*d]
  have hd : A.det = p := by
    simp [A,det_fin_two]
    linear_combination (p:ℤ)*bez
  have h := pres A (by rw [hd]; exact_mod_cast hp.pos)
  refine Eq.trans (Measure.map_congr ?_) h.map_eq
  filter_upwards [pos] with z hz
  simp [harmonicGammaMap,harmonicMobius,harmonicAtkinPoint,A,hz]

end QuadraticTwists.Hilbert.Hecke
