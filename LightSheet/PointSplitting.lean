import LightSheet.Vacuum

/-!
# Point probes with a common, positive frequency regulator

Split the Poisson test at frequency zero. Its vacuum projection is
the negative-frequency half, including the normalization and sign.
-/
namespace LightSheet.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open FourierTransform
open NullFermion (H sea vacuum)
open scoped SchwartzMap

open Classical in
def asVec (k : ℝ → ℂ) : H :=
  if h : MemLp k 2 volume then h.toLp k else 0

theorem asVec_ae {k : ℝ → ℂ} (hk : MemLp k 2 volume) :
    ⇑(asVec k) =ᵐ[volume] k := by
  rw [asVec,dif_pos hk]
  exact hk.coeFn_toLp

def coeff (a s : ℝ) : ℂ := ((2*π:ℝ):ℂ) * (a + s * Complex.I)
def part (S : Set ℝ) (z : ℂ) := S.indicator (fun ξ : ℝ => Complex.exp (z*ξ))
def left (a s : ℝ) := part (Iic 0) (coeff a (-s))
def right (a s : ℝ) := part (Ioi 0) (coeff (-a) (-s))
def probe (a s : ℝ) : H := 𝓕⁻ (asVec (left a s) + asVec (right a s))

theorem part_lp {S : Set ℝ} (hs : MeasurableSet S) {z : ℂ}
    (hi : IntegrableOn (fun ξ : ℝ => Complex.exp (z*ξ)) S)
    (hj : IntegrableOn (fun ξ : ℝ => exp (2*z.re*ξ)) S) :
    Integrable (part S z) ∧ MemLp (part S z) 2 volume := by
  have hk := (integrable_indicator_iff hs).mpr hi
  refine ⟨hk,(memLp_two_iff_integrable_sq_norm hk.aestronglyMeasurable).mpr ?_⟩
  apply ((integrable_indicator_iff hs).mpr hj).congr
  filter_upwards with ξ
  by_cases h : ξ ∈ S
  · simp only [indicator_of_mem h,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero,sq,← Real.exp_add]
    ring_nf
  simp [indicator_of_notMem h]

variable {a : ℝ}

theorem coeff_pos (ha : 0 < a) (s : ℝ) : 0 < (coeff a s).re := by
  simp [coeff]
  positivity

theorem coeff_neg (ha : 0 < a) (s : ℝ) : (coeff (-a) s).re < 0 := by
  simpa [coeff] using coeff_pos ha s

theorem left_lp (ha : 0 < a) (s : ℝ) :
    Integrable (left a s) ∧ MemLp (left a s) 2 volume :=
  part_lp measurableSet_Iic (integrableOn_exp_mul_complex_Iic (coeff_pos ha _) _)
    (integrableOn_exp_mul_Iic (mul_pos two_pos (coeff_pos ha _)) _)

theorem right_lp (ha : 0 < a) (s : ℝ) :
    Integrable (right a s) ∧ MemLp (right a s) 2 volume :=
  part_lp measurableSet_Ioi (integrableOn_exp_mul_complex_Ioi (coeff_neg ha _) _)
    (integrableOn_exp_mul_Ioi (mul_neg_of_pos_of_neg two_pos (coeff_neg ha _)) _)

theorem project_probe (ha : 0 < a) (s : ℝ) :
    filled (probe a s) = 𝓕⁻ (asVec (left a s)) := by
  rw [filled,probe,fourier_fourierInv_eq]
  congr 1
  apply Lp.ext
  filter_upwards [NullFermion.sea_ae (asVec (left a s)+asVec (right a s)),
    Lp.coeFn_add (asVec (left a s)) (asVec (right a s)),asVec_ae (left_lp ha s).2,
    asVec_ae (right_lp ha s).2] with ξ hc hd hl hr
  rw [hc]
  by_cases h : ξ ≤ 0
  · rw [indicator_of_mem (show ξ ∈ Iic (0:ℝ) from h),hd,Pi.add_apply,hr]
    simp [right,part,not_lt.mpr h]
  rw [indicator_of_notMem (show ξ ∉ Iic (0:ℝ) from h),hl]
  simp [left,part,h]

theorem wave_part {S : Set ℝ} (hs : MeasurableSet S) (a s y : ℝ) :
    NullFermion.wave (part S (coeff a (-s))) y =
      ∫ ξ : ℝ in S, Complex.exp (coeff a (y-s) * ξ) := by
  rw [NullFermion.wave,Real.fourierInv_eq,← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with ξ
  by_cases h : ξ ∈ S
  · simp only [part,indicator_of_mem h,Circle.smul_def,smul_eq_mul,Real.fourierChar_apply,
      Real.inner_apply,← Complex.exp_add,coeff]
    push_cast
    congr 1
    ring
  simp [part,indicator_of_notMem h]

theorem sea_eq (ha : 0 < a) (z : ℝ) : minusSea a z = 1 / coeff a z := by
  change (∫ ξ : ℝ in Iic 0, Complex.exp (coeff a z * ξ)) = _
  rw [integral_exp_mul_complex_Iic (coeff_pos ha z)]
  simp

theorem flip_sea (ha : 0 < a) (s y : ℝ) :
    conj (minusSea a (y-s)) = minusSea a (s-y) := by
  simp [sea_eq ha,coeff,map_ofNat]
  ring_nf

theorem half_ae (ha : 0 < a) (s : ℝ) :
    ⇑(filled (probe a s)) =ᵐ[volume] fun y => minusSea a (y-s) := by
  rw [project_probe ha]
  apply (inverse_ae (left_lp ha s).1 (asVec_ae (left_lp ha s).2)).trans
  exact Eventually.of_forall fun y => wave_part measurableSet_Iic a s y

def poisson (a u : ℝ) := a/(π*(a^2+u^2))

theorem poisson_eq (ha : 0 < a) (z : ℝ) :
    2*(minusSea a z).re = poisson a z := by
  simp [sea_eq ha,coeff,Complex.normSq_apply,poisson]
  have hp : 0 < a^2+z^2 := by positivity
  field_simp

theorem probe_ae (ha : 0 < a) (s : ℝ) :
    ⇑(probe a s) =ᵐ[volume] fun y => (poisson a (y-s) : ℂ) := by
  have h₁ := half_ae ha s
  rw [project_probe ha] at h₁
  have he : probe a s = 𝓕⁻ (asVec (left a s)) + (𝓕⁻ (asVec (right a s)) : H) := by
    simp [probe]
  rw [he]
  filter_upwards [Lp.coeFn_add (𝓕⁻ (asVec (left a s))) (𝓕⁻ (asVec (right a s))),
    h₁,inverse_ae (right_lp ha s).1 (asVec_ae (right_lp ha s).2)] with y hy hl hr
  have ht : NullFermion.wave (right a s) y = conj (minusSea a (y-s)) := by
    rw [right,wave_part measurableSet_Ioi,integral_exp_mul_complex_Ioi (coeff_neg ha _),
      flip_sea ha,sea_eq ha]
    have ha' : coeff (-a) (y-s) = -coeff a (s-y) := by unfold coeff; push_cast; ring
    simp [ha']
  rw [hy,Pi.add_apply,hl,hr,ht,Complex.add_conj,poisson_eq ha]

end
end LightSheet.LocalReset

/-!
# The mode is a unit vector and the Poisson probes sample it

Both statements hold in position space on the whole real line.
The mode is continuous across both cuts.
-/
namespace LightSheet.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open FourierTransform
open NullFermion (H sea vacuum)
open scoped SchwartzMap

def orbital (R : ℝ) : H := asVec fun y => (localMode R y : ℂ)
def sample (R a s : ℝ) := ∫ y : ℝ, localMode R y * poisson a (y-s)

variable {R a : ℝ}

theorem mode_cont (hr : 0 < R) : Continuous (localMode R) := by
  have he := chart_x hr 0
  have hf := chart_x hr 1
  rw [(ends hr).1] at he
  rw [(ends hr).2] at hf
  apply continuous_indicator
  · rw [frontier_Icc zero_le_one]
    rintro s (rfl|hs)
    · simp [envelope,he,pulse,q]
    · rw [mem_singleton_iff] at hs
      simp [envelope,hs,hf,pulse,q]
  rw [isClosed_Icc.closure_eq]
  have hc : ContinuousOn (chart R) (Icc (0:ℝ) 1) := fun s hs =>
    (chart_rate hr hs).continuousAt.continuousWithinAt
  exact (pulse_cont.comp_continuousOn hc).div
    (continuousOn_const.mul ((J_cont R).comp_continuousOn hc)).sqrt
    (fun s _ => (sqrt_pos.mpr (mul_pos mass_pos (positive hr _))).ne')

theorem mode_compact (R : ℝ) : HasCompactSupport (localMode R) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc support_indicator_subset

theorem orbital_ae (hr : 0 < R) :
    ⇑(orbital R) =ᵐ[volume] fun y => (localMode R y : ℂ) :=
  asVec_ae ((Complex.continuous_ofReal.comp (mode_cont hr)).memLp_of_hasCompactSupport
    ((mode_compact R).comp_left (show ((0:ℝ):ℂ) = 0 by simp)))

theorem on_slab {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (h : ∀ y ∉ Icc (0:ℝ) 1, f y = 0) :
    (∫ y, f y) = ∫ y in (0:ℝ)..1, f y := by
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero h]

theorem orbital_unit (hr : 0 < R) : ⟪orbital R,orbital R⟫_ℂ = 1 := by
  rw [L2.inner_def]
  trans ∫ y, ((localMode R y ^ 2 : ℝ) : ℂ)
  · apply integral_congr_ae
    filter_upwards [orbital_ae hr] with y hy
    rw [hy,RCLike.inner_apply,Complex.conj_ofReal,sq,Complex.ofReal_mul]
  have hh (y : ℝ) (hy : y ∉ Icc (0:ℝ) 1) : localMode R y ^ 2 = 0 := by
    simp [localMode,hy]
  rw [integral_complex_ofReal,on_slab hh,normalized hr]
  simp

theorem sample_inner (hr : 0 < R) (ha : 0 < a) (s : ℝ) :
    ⟪probe a s,orbital R⟫_ℂ = (sample R a s : ℂ) := by
  rw [sample,L2.inner_def,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [orbital_ae hr,probe_ae ha s] with y hf hk
  simp [RCLike.inner_apply,hf,hk]

theorem sample_scale (R : ℝ) (ha : 0 < a) (s : ℝ) :
    sample R a s = (∫ t, localMode R (s+a*t) * (1+t^2)⁻¹) / π := by
  let F := fun y => localMode R y * poisson a (y-s)
  have h := Measure.integral_comp_mul_left (fun t => F (s+t)) a
  rw [integral_add_left_eq_self,abs_of_pos (inv_pos.mpr ha),smul_eq_mul] at h
  have he (t : ℝ) : localMode R (s+a*t)*(1+t^2)⁻¹ = (a*π)*F (s+a*t) := by
    unfold F poisson
    rw [add_sub_cancel_left]
    have hp : 0 < a^2 + (a*t)^2 := by positivity
    field_simp
  simp_rw [he]
  change (∫ y, F y) = _
  rw [integral_const_mul,h]
  field_simp

theorem sample_limit (hr : 0 < R) (s : ℝ) :
    Tendsto (fun a => sample R a s) (𝓝[>] 0) (𝓝 (localMode R s)) := by
  obtain ⟨C,hC⟩ := (mode_compact R).exists_bound_of_continuous (mode_cont hr)
  have h : Tendsto (fun a => ∫ t : ℝ, localMode R (s+a*t)*(1+t^2)⁻¹)
      (𝓝[>] 0) (𝓝 (∫ t : ℝ, localMode R s*(1+t^2)⁻¹)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => C * (1+t^2)⁻¹)
    · filter_upwards with a
      exact (((mode_cont hr).comp (show Continuous (fun t : ℝ => s+a*t) by fun_prop)).mul
        (show Continuous (fun t : ℝ => (1+t^2)⁻¹) from (show Continuous (fun t : ℝ => 1+t^2) by fun_prop).inv₀ (fun t => by dsimp; positivity))).aestronglyMeasurable
    · filter_upwards with a
      filter_upwards with t
      rw [norm_mul,Real.norm_eq_abs (1+t^2)⁻¹,abs_of_nonneg (by positivity : 0 ≤ (1+t^2)⁻¹)]
      exact mul_le_mul_of_nonneg_right (hC _) (by positivity)
    · exact integrable_inv_one_add_sq.const_mul _
    · filter_upwards with t
      have hc : Continuous (fun a : ℝ => localMode R (s+a*t)*(1+t^2)⁻¹) :=
        ((mode_cont hr).comp (by fun_prop)).mul continuous_const
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have ht := h.div_const π
  rw [integral_const_mul,integral_univ_inv_one_add_sq,mul_div_cancel_right₀ _ pi_pos.ne'] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact (sample_scale R hd s).symm

end
end LightSheet.LocalReset

/-!
# Computing the vacuum contraction used in the stress

Evaluate the imaginary part on the actual normalized mode and a
Poisson test. The calculation uses the L² projection, including at
points on either side of a cut.
-/
namespace LightSheet.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open FourierTransform
open NullFermion (H sea vacuum)
open scoped SchwartzMap

def legIm (R a s : ℝ) := (⟪probe a s,filled (orbital R)⟫_ℂ).im
def jac (R v : ℝ) := √(J R v) * √mass

variable {a R v : ℝ}

theorem mode_value (hr : 0 < R) (v : ℝ) :
    localMode R (x R v) = pulse v / jac R v := by
  by_cases hv : v ∈ Icc (0:ℝ) 1
  · have hp := positive hr v
    rw [jac,mul_comm,div_mul_eq_div_div]
    exact (eq_div_iff (sqrt_pos.mpr hp).ne').mpr (same_mode hr hv)
  have ht : x R v ∉ Icc (0:ℝ) 1 := fun h => hv (by
    simpa only [chart_x hr] using chart_maps hr h)
  simp [localMode,ht,(support hv).1]

theorem leg_integral (hr : 0 < R) (ha : 0 < a) (s : ℝ) :
    legIm R a s = ∫ y in (0:ℝ)..1, localMode R y * (minusSea a (s-y)).im := by
  rw [legIm,← filled_sym,L2.inner_def]
  have hi := L2.integrable_inner (𝕜 := ℂ) (filled (probe a s)) (orbital R)
  refine (Complex.imCLM.integral_comp_comm hi).symm.trans ?_
  rw [← on_slab (f := fun y => localMode R y * (minusSea a (s-y)).im)
    (fun y hy => by simp [localMode,hy])]
  apply integral_congr_ae
  filter_upwards [orbital_ae hr,half_ae ha s] with y hf hk
  rw [hk,hf,RCLike.inner_apply,flip_sea ha]
  simp

theorem leg_scale (hr : 0 < R) (ha : 0 < a) (v : ℝ) :
    legIm R a (x R v) * jac R v = -affineSea R a v := by
  let F := fun y => localMode R y * (minusSea a (x R v-y)).im
  have hc : Continuous F := by
    apply (mode_cont hr).mul
    simp_rw [imaginary ha]
    exact (show Continuous (fun y => -(x R v-y)) by fun_prop).div (by fun_prop)
      (fun y => by dsimp; positivity)
  have he := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1)
    (fun w _ => x_rate R w) (J_cont R).continuousOn hc
  rw [(ends hr).1,(ends hr).2] at he
  rw [leg_integral hr ha]
  change (∫ y in (0:ℝ)..1, F y) * _ = _
  rw [← he,← intervalIntegral.integral_mul_const,affineSea,← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro w _
  dsimp only [Function.comp_apply,F]
  rw [mode_value hr,jac,jac,Real.sqrt_mul (positive hr v).le]
  have hj := positive hr w
  have hm := mass_pos
  have hw := sq_sqrt hj.le
  field_simp
  nlinarith [congrArg (fun r => r * (minusSea a (x R v - x R w)).im *
    pulse w * √(J R v)) hw]

theorem leg_limit (hr : 0 < R) (hv : v ∈ Ioo (-1:ℝ) 2) :
    Tendsto (fun a => legIm R a (x R v)) (𝓝[>] 0)
      (𝓝 (-principal (pv R) pulse v / jac R v)) := by
  apply ((affine_vacuum hr hv).neg.div_const (jac R v)).congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have h : 0 < jac R v := mul_pos (sqrt_pos.mpr (positive hr _)) (sqrt_pos.mpr mass_pos)
  exact ((eq_div_iff h.ne').mpr (leg_scale hr ha v)).symm

end
end LightSheet.LocalReset

/-!
# Vacuum subtraction on the prepared state

Take both arguments of the same post-channel two-point form on
Poisson probes. The real occupation term drops out of the imaginary
part. No assumptions on the correlations of these probes are needed.
-/
namespace LightSheet.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open FourierTransform
open NullFermion (H sea vacuum)
open scoped SchwartzMap

def oddProbe (Q : Form) (a s t : ℝ) :=
  (Q (probe a s) (probe a t) - vacuumPair (probe a s) (probe a t)).im

def point (Q : Form) (s t : ℝ) := limUnder (𝓝[>] 0) (fun a => oddProbe Q a (s+t/2) (s-t/2))

def stressOf (Q : Form) (ℏ s : ℝ) := ℏ * deriv (point Q s) 0

def mixture (f : H) : Form := fun u v =>
  (prepared f false u v + prepared f true u v)/2

theorem occupied (f : H) (hn : ⟪f,f⟫_ℂ = 1) (b : Bool) :
    prepared f b f f = if b then 1 else 0 := by
  have h : rest f f = 0 := by rw [rest,hn,one_smul,sub_self]
  simp only [prepared,h,hn,vacuumPair,inner_zero_left,one_mul,zero_add]

theorem vacuum_conj (u v : H) :
    conj (vacuumPair u v) = vacuumPair v u := by
  rw [vacuumPair,vacuumPair,inner_conj_symm,filled_sym]

theorem vacuum_real (f : H) : (vacuumPair f f).im = 0 := by
  have he := congrArg Complex.im (vacuum_conj f f)
  rw [Complex.conj_im] at he
  linarith

theorem compression (f : H) (b : Bool) (u v : H) :
    prepared f b u v - vacuumPair u v =
      (vacuumPair f f + (if b then 1 else 0)) * ⟪u,f⟫_ℂ * ⟪f,v⟫_ℂ -
      ⟪u,f⟫_ℂ * conj (vacuumPair v f) - vacuumPair u f * ⟪f,v⟫_ℂ := by
  rw [vacuum_conj]
  have hs (x y : H) : filled (x-y) = filled x - filled y := map_sub projection x y
  simp only [prepared,vacuumPair,rest,hs,filled_smul,inner_sub_left,inner_sub_right,
    inner_smul_left,inner_smul_right,inner_conj_symm]
  ring

variable {R a s : ℝ}

theorem odd_exact (hr : 0 < R) (ha : 0 < a) (b : Bool) (s t : ℝ) :
    oddProbe (prepared (orbital R) b) a s t =
      sample R a s * legIm R a t - legIm R a s * sample R a t := by
  have he : ⟪orbital R,probe a t⟫_ℂ = (sample R a t : ℂ) := by
    rw [← inner_conj_symm,sample_inner hr ha,Complex.conj_ofReal]
  rw [oddProbe,compression,sample_inner hr ha,he]
  have he' (x : ℝ) : (vacuumPair (probe a x) (orbital R)).im = legIm R a x := rfl
  cases b <;> simp [Complex.mul_im,Complex.mul_re,vacuum_real,he']

theorem odd_mean (hr : 0 < R) (ha : 0 < a) (s t : ℝ) :
    oddProbe (mixture (orbital R)) a s t =
      oddProbe (prepared (orbital R) false) a s t := by
  have h := (odd_exact hr ha true s t).trans (odd_exact hr ha false s t).symm
  simp only [oddProbe,mixture,Complex.sub_im,Complex.div_ofNat_im,Complex.add_im] at h ⊢
  linarith

def Pattern (R : ℝ) (Q : Form) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ s t, oddProbe Q a s t =
    sample R a s * legIm R a t - legIm R a s * sample R a t

theorem mean_pattern (hr : 0 < R) : Pattern R (mixture (orbital R)) :=
  fun _ ha s t => (odd_mean hr ha s t).trans (odd_exact hr ha false s t)

theorem point_limit {Q : Form} (hr : 0 < R) (hq : Pattern R Q)
    {v w : ℝ} (hv : v ∈ Ioo (-1:ℝ) 2) (hw : w ∈ Ioo (-1:ℝ) 2) :
    Tendsto (fun a => oddProbe Q a (x R v) (x R w)) (𝓝[>] 0)
      (𝓝 (((principal (pv R) pulse v * pulse w - pulse v * principal (pv R) pulse w) / mass) /
        √(J R v * J R w))) := by
  have hc := ((sample_limit hr (x R v)).mul (leg_limit hr hw)).sub
    ((leg_limit hr hv).mul (sample_limit hr (x R w)))
  have he : localMode R (x R v) * (-principal (pv R) pulse w / jac R w) -
      (-principal (pv R) pulse v / jac R v) * localMode R (x R w) =
      ((principal (pv R) pulse v * pulse w - pulse v * principal (pv R) pulse w)/mass) /
        √(J R v * J R w) := by
    have hj := positive hr v
    have hk := positive hr w
    have hm := mass_pos
    rw [mode_value hr,mode_value hr,jac,jac,Real.sqrt_mul hj.le]
    field_simp
    simp only [sq_sqrt hm.le]
    ring
  rw [he] at hc
  apply hc.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (hq _ ha _ _).symm

theorem chart_near (hr : 0 < R) (hs : s ∈ Icc (0:ℝ) 1) :
    ∀ᶠ u in 𝓝 s, chart R u ∈ Ioo (-1:ℝ) 2 ∧ x R (chart R u) = u := by
  have hm := chart_maps hr hs
  have ho : chart R s ∈ Ioo (-1:ℝ) 2 := ⟨by linarith [hm.1],by linarith [hm.2]⟩
  have ha := (exp_pos _).trans_le (chart_arg hr hs).1
  have hc : Continuous (fun u : ℝ => 1-span R*u) := by fun_prop
  filter_upwards [(chart_rate hr hs).continuousAt (isOpen_Ioo.mem_nhds ho),
    (hc.tendsto s) (lt_mem_nhds ha)] with u hu hp
  refine ⟨hu,?_⟩
  change 0 < 1-span R*u at hp
  rw [x,chart,neg_mul,mul_div_cancel₀ _ hr.ne',neg_neg,exp_log hp,sub_sub_cancel,
    mul_div_cancel_left₀ _ (span_pos hr).ne']

theorem sourced {Q : Form} (hr : 0 < R) (hq : Pattern R Q) (hs : s ∈ Icc (0:ℝ) 1)
    (G ℏ : ℝ) :
    HasDerivAt (point Q s) (flux R (chart R s) / J R (chart R s)^2) 0 ∧
    stressOf Q ℏ s = (solution G ℏ R).T s := by
  have he : point Q s =ᶠ[𝓝 0] split R (principal (pv R) pulse) s := by
    have hp : Tendsto (fun t : ℝ => s+t/2) (𝓝 0) (𝓝 s) := by
      simpa using ((show Continuous (fun t : ℝ => s+t/2) by fun_prop).tendsto 0)
    have hm : Tendsto (fun t : ℝ => s-t/2) (𝓝 0) (𝓝 s) := by
      simpa using ((show Continuous (fun t : ℝ => s-t/2) by fun_prop).tendsto 0)
    filter_upwards [hp.eventually (chart_near hr hs),hm.eventually (chart_near hr hs)]
      with t ht hu
    have hl := point_limit hr hq ht.1 hu.1
    rw [ht.2,hu.2] at hl
    exact hl.limUnder_eq
  exact ⟨(principal_affine hr hs).congr_of_eventuallyEq he,by
    rw [stressOf,he.deriv_eq]
    exact affine_pv hr hs⟩

end
end LightSheet.LocalReset
