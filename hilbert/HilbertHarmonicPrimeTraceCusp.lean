import HilbertHarmonicSlashDecay

/-! §30, 7030–7035. The prime trace on the full cusp space. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Matrix Filter
open scoped Classical Topology
local notation "Forms" => ({z : ℂ // 0 < Complex.im z} → ℂ)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℤ
local notation "extU" => harmonicUpperExtension
set_option maxHeartbeats 2500000

theorem harmonic_trace_right_permutation (p m : ℕ) (hp : p.Prime)
    (b d : ℤ) (bez : (p:ℤ)*d-m*b = 1) (A : Mat) (det : A.det = 1)
    (lev : (m:ℤ) ∣ A 1 0) :
    let R := harmonicTraceRep p m b d
    ∃ σ : Equiv.Perm (Option (Fin p)), ∀ q, ∃ B : Mat,
      B.det = 1 ∧ (p:ℤ)*m ∣ B 1 0 ∧ R q * A = B * R (σ q) := by
  let R := harmonicTraceRep p m b d
  have hr := harmonic_trace_level p m b d bez
  have mullev (k : ℤ) (X Y : Mat) (hx : k ∣ X 1 0) (hy : k ∣ Y 1 0) :
      k ∣ (X*Y) 1 0 := by
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_right hy _)
  choose σ B hd hl eq using fun q => (harmonic_trace_transversal p m hp b d bez
    (R q * A) (by rw [det_mul,det,(hr q).1,one_mul]) (mullev _ _ _ (hr q).2 lev)).exists
  have inj : Function.Injective σ := by
    intro q r h
    let C := B q * adjugate (B r)
    have dc : C.det = 1 := by simp [C,det_mul,det_adjugate,hd]
    have lc : (p:ℤ)*m ∣ C 1 0 :=
      mullev _ _ _ (hl q) (by simpa [adjugate_fin_two] using hl r)
    have e : R q * A = C * R r * A := by
      rw [eq q,h,Matrix.mul_assoc C,eq r]
      unfold C
      rw [← Matrix.mul_assoc,Matrix.mul_assoc (B q),adjugate_mul,hd,one_smul,mul_one]
    have e' := congrArg (fun X : Mat => X * adjugate A) e
    simp only [Matrix.mul_assoc,mul_adjugate,det,one_smul,Matrix.mul_one] at e'
    exact (harmonic_trace_transversal p m hp b d bez (R q) (hr q).1 (hr q).2).unique
      ⟨1,det_one,by simp,(one_mul _).symm⟩ ⟨C,dc,lc,e'⟩
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp inj),
    fun q => ⟨B q,hd q,hl q,eq q⟩⟩

def harmonicTraceSlash (n : ℕ) (f : ℂ → ℂ) (A : Mat) (z : ℂ) : ℂ :=
  f (harmonicMobius A z) / ((A 1 0:ℂ)*z+A 1 1)^(2*(n+2))

theorem harmonic_trace_slash_mul (n : ℕ) (f : ℂ → ℂ) (A B : Mat)
    (hb : B.det = 1) (z : ℂ) (hz : 0 < z.im) :
    harmonicTraceSlash n (harmonicTraceSlash n f A) B z =
    harmonicTraceSlash n f (A*B) z := by
  obtain ⟨ne,pos⟩ := harmonic_gamma_upper B hb z hz
  have eq := harmonic_gamma_mul A B hb z
  simp only [harmonicGammaMap,if_pos hz,if_pos pos] at eq
  have factor : ((A*B) 1 0:ℂ)*z+(A*B) 1 1 =
      ((A 1 0:ℂ)*harmonicMobius B z+A 1 1)*((B 1 0:ℂ)*z+B 1 1) := by
    rw [harmonicMobius]
    simp only [Matrix.mul_apply,Fin.sum_univ_two,Int.cast_add,Int.cast_mul]
    field_simp
    ring
  unfold harmonicTraceSlash
  rw [eq,factor,mul_pow]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem harmonic_prime_trace_cusp {N n : ℕ} {f : Forms}
    (hf : f ∈ harmonicCuspSubspace N n) (p : ℕ) (hp : p.Prime) (dv : p ∣ N)
    (b d : ℤ) (bez : (p:ℤ)*d-((N/p:ℕ):ℤ)*b = 1) :
    (fun z : {z : ℂ // 0 < z.im} =>
      harmonicPrimeTrace p (N/p) (n+1) b d (extU f) z.val) ∈
        harmonicCuspSubspace (N/p) n := by
  let m := N/p
  let R := harmonicTraceRep p m b d
  let g : Forms := fun z => harmonicPrimeTrace p m (n+1) b d (extU f) z.val
  have hr (q) : (R q).det = 1 := (harmonic_trace_level p m b d bez q).1
  have sum (z : ℂ) (hz : 0 < z.im) :
      extU g z = ∑ q, harmonicTraceSlash n (extU f) (R q) z := by
    rw [harmonicUpperExtension,dif_pos hz]
    exact (harmonic_trace_sum p m (n+1) b d (extU f) z).symm
  have slash (A : Mat) (det : A.det = 1) (z : ℂ) (hz : 0 < z.im) :
      harmonicTraceSlash n (extU g) A z =
        ∑ q, harmonicTraceSlash n (extU f) (R q * A) z := by
    rw [harmonicTraceSlash,sum _ (harmonic_gamma_upper A det z hz).2,Finset.sum_div]
    exact Finset.sum_congr rfl fun q _ => harmonic_trace_slash_mul n (extU f) (R q) A det z hz
  change g ∈ harmonicCuspSubspace m n
  refine ⟨?_,?_,?_⟩
  · have hol : DifferentiableOn ℂ (fun z => ∑ q, harmonicCuspTransform n f (R q) z)
        {z : ℂ | 0 < z.im} := by
      apply DifferentiableOn.sum
      intro q _ z hz
      exact (harmonic_transform_holomorphic N n f hf (R q) (hr q) z hz).differentiableWithinAt
    apply hol.congr
    intro z hz
    change 0 < z.im at hz
    rw [sum z hz]
    exact Finset.sum_congr rfl fun _ _ => (if_pos hz).symm
  · intro A det lev z hz
    obtain ⟨σ,hσ⟩ := harmonic_trace_right_permutation p m hp b d bez A det lev
    have h : harmonicTraceSlash n (extU g) A z = extU g z := by
      rw [slash A det z hz]
      refine Eq.trans ?_ ((Equiv.sum_comp σ
        (fun q => harmonicTraceSlash n (extU f) (R q) z)).trans (sum z hz).symm)
      refine Finset.sum_congr rfl fun q _ => ?_
      obtain ⟨B,hd,hl,he⟩ := hσ q
      change R q * A = B * R (σ q) at he
      rw [he,← harmonic_trace_slash_mul n (extU f) B _ (hr _) z hz]
      have eq : (p:ℤ)*m = N := by exact_mod_cast Nat.mul_div_cancel' dv
      rw [eq] at hl
      have pos := (harmonic_gamma_upper _ (hr (σ q)) z hz).2
      unfold harmonicTraceSlash
      rw [hf.2.1 B hd hl _ pos,mul_div_cancel_left₀ _ (pow_ne_zero _ (harmonic_gamma_upper B hd _ pos).1)]
    exact ((div_eq_iff (pow_ne_zero _ (harmonic_gamma_upper A det z hz).1)).mp h).trans
      (mul_comm _ _)
  · intro A det
    have ht (q) : Tendsto (harmonicTraceSlash n (extU f) (R q * A))
        (comap Complex.im atTop) (𝓝 0) :=
      hf.2.2 _ (by rw [det_mul,hr,det,one_mul])
    have h : Tendsto (fun z => ∑ q, harmonicTraceSlash n (extU f) (R q * A) z)
        (comap Complex.im atTop) (𝓝 0) := by
      simpa using tendsto_finset_sum Finset.univ (fun q _ => ht q)
    have pos : ∀ᶠ z in comap Complex.im atTop, 0 < z.im := by
      apply eventually_comap.mpr
      filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy z hz
      exact hz.symm ▸ hy
    apply h.congr'
    filter_upwards [pos] with z hz
    exact (slash A det z hz).symm

end QuadraticTwists.Hilbert.Hecke
