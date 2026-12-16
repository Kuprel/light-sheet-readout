import LightSheet.Mode

/-!
# Pullback of the free chiral vacuum

The negative-frequency projection has imaginary kernel
−1/(2π(x−y)) off the diagonal. The mode transforms as a half-density.
The delta part of the covariance is real and will cancel from the
antisymmetric derivative in the stress.
-/
namespace LightSheet.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

def atten (t : ℝ) := (dslope sinh 0 t)⁻¹

theorem atten_zero : atten 0 = 1 := by simp [atten]

theorem atten_eq {t : ℝ} (ht : t ≠ 0) : atten t = t / sinh t := by
  rw [atten,dslope_of_ne _ ht,slope_def_field,sinh_zero,sub_zero,sub_zero,inv_div]

theorem atten_bounds (t : ℝ) : 0 < atten t ∧ atten t ≤ 1 := by
  rcases lt_trichotomy t 0 with h|rfl|h
  · rw [atten_eq h.ne]
    have hn := sinh_neg_iff.mpr h
    exact ⟨div_pos_of_neg_of_neg h hn,(div_le_one_of_neg hn).mpr (sinh_le_self_iff.mpr h.le)⟩
  · simp [atten_zero]
  · rw [atten_eq h.ne']
    have hp := sinh_pos_iff.mpr h
    exact ⟨div_pos h hp,(div_le_one hp).mpr (self_le_sinh_iff.mpr h.le)⟩

theorem atten_cont : Continuous atten := by
  have hc : Continuous (dslope sinh 0) := continuousOn_univ.mp
    ((continuousOn_dslope univ_mem).mpr ⟨continuous_sinh.continuousOn,differentiableAt_sinh⟩)
  refine hc.inv₀ (fun t h => (atten_bounds t).1.ne' ?_)
  rw [atten,h,inv_zero]

def pv (R u : ℝ) := atten (R*u/2) / (2*π*u)

theorem difference (R : ℝ) (v w : ℝ) :
    x R v - x R w = (2 * exp (-R*(v+w)/2) * sinh (R*(v-w)/2)) / span R := by
  rw [x,x,← sub_div,sinh_eq]
  have h₁ := exp_add (-R*(v+w)/2) (R*(v-w)/2)
  have h₂ := exp_add (-R*(v+w)/2) (-(R*(v-w)/2))
  rw [show -R*(v+w)/2 + R*(v-w)/2 = -R*w by ring] at h₁
  rw [show -R*(v+w)/2 + -(R*(v-w)/2) = -R*v by ring] at h₂
  rw [h₁,h₂]
  ring

theorem half_density {R : ℝ} (hr : 0 < R) (v w : ℝ) :
    √(J R v * J R w) = R * exp (-R*(v+w)/2) / span R := by
  have hp := span_pos hr
  apply (sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr
  rw [J,J]
  have h : exp (-R*(v+w)/2) * exp (-R*(v+w)/2) = exp (-R*v) * exp (-R*w) := by
    rw [← exp_add,← exp_add]
    congr 1
    ring
  field_simp
  simp only [neg_mul,neg_div] at h
  linear_combination h

theorem pullback {R v w : ℝ} (hr : 0 < R) (hn : v ≠ w) :
    √(J R v * J R w) / (2*π*(x R v-x R w)) = pv R (v-w) := by
  have hs := span_pos hr
  have hu := sub_ne_zero.mpr hn
  have hq : R*(v-w)/2 ≠ 0 := by positivity
  have hh := sinh_ne_zero.mpr hq
  rw [pv,atten_eq hq,difference R,half_density hr]
  field_simp

/-- Damped negative-frequency integral in the affine coordinate.
Use the divided difference of x to express the short-distance
regulator d in units of v. -/
def minusSea (a u : ℝ) : ℂ :=
  ∫ ξ : ℝ in Iic 0, Complex.exp (((2*π:ℝ) : ℂ) * (a + u * Complex.I) * ξ)

theorem imaginary {a : ℝ} (ha : 0 < a) (u : ℝ) :
    (minusSea a u).im = -u / (2*π*(a^2+u^2)) := by
  have hr : 0 < (((2*π:ℝ) : ℂ) * (a + u * Complex.I)).re := by
    simp
    positivity
  rw [minusSea,integral_exp_mul_complex_Iic hr]
  simp [Complex.normSq_apply]
  have hp : 0 < a^2+u^2 := by positivity
  field_simp

def regular (R d t : ℝ) := atten (R*t/2) * t / (2*π*(t^2+d^2))

theorem regulated {R d v w : ℝ} (hr : 0 < R) (hd : 0 < d) (hn : v ≠ w) :
    let u := x R v-x R w
    √(J R v * J R w) * (minusSea (d*(u/(v-w))) u).im = -regular R d (v-w) := by
  have hm : StrictMono (x R) := strictMono_of_deriv_pos fun v => by
    rw [(x_rate R v).deriv]
    exact positive hr v
  have hu := sub_ne_zero.mpr (hm.injective.ne hn)
  have ht := sub_ne_zero.mpr hn
  have hp : 0 < (x R v-x R w)/(v-w) := by
    rcases lt_or_gt_of_ne hn with h|h
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (hm h)) (sub_neg.mpr h)
    · exact div_pos (sub_pos.mpr (hm h)) (sub_pos.mpr h)
  dsimp only
  rw [imaginary (mul_pos hd hp),regular]
  have he := pullback hr hn
  rw [pv,div_eq_div_iff (by positivity) (by positivity)] at he
  have he' : √(J R v * J R w) =
      atten (R*(v-w)/2) * (x R v - x R w) / (v-w) := by
    apply (eq_div_iff ht).mpr
    apply mul_left_cancel₀ (show 2*π ≠ 0 by positivity)
    linear_combination he
  rw [he']
  field_simp
  ring

end
end LightSheet.LocalReset

/-!
# Differentiating the vacuum smeared against a local mode

The regulator can be any continuous convolution kernel. Transfer the
derivative to the mode. Compact support and the two vanishing boundary
values are important here.
-/
namespace LightSheet.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

def smear (K f : ℝ → ℝ) (v : ℝ) := ∫ w in (0:ℝ)..1, K (v-w)*f w

theorem shift {v : ℝ} (hv : v ∈ Ioo (-1:ℝ) 2) (K : ℝ → ℝ)
    {f : ℝ → ℝ} (hf : ∀ w ∉ Ioc (0:ℝ) 1, f w = 0) :
    smear K f v = ∫ t in (-2:ℝ)..2, K t*f (v-t) := by
  let A := fun w => K (v-w)*f w
  have hs : Function.support A ⊆ Ioc (0:ℝ) 1 := by
    intro w hw
    by_contra hn
    exact hw (by simp [A,hf w hn])
  have ht : Function.support A ⊆ Ioc (v-2) (v-(-2)) :=
    hs.trans (Ioc_subset_Ioc (by linarith [hv.2]) (by linarith [hv.1]))
  have eq := intervalIntegral.integral_comp_sub_left (a := (-2:ℝ)) (b := 2) A v
  simp only [A,sub_sub_cancel] at eq
  change (∫ w in (0:ℝ)..1, A w) = _
  rw [eq,intervalIntegral.integral_eq_integral_of_support_subset hs,
    intervalIntegral.integral_eq_integral_of_support_subset ht]

theorem smear_deriv {K : ℝ → ℝ} (hk : Continuous K) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    HasDerivAt (smear K pulse) (smear K rate v) v := by
  let F := fun x t => K t * pulse (x-t)
  let D := fun x t => K t * rate (x-t)
  have hc (x : ℝ) : Continuous (F x) := hk.mul
    (pulse_cont.comp (continuous_const.sub continuous_id))
  have he : Continuous (D v) := hk.mul (rate_cont.comp (continuous_const.sub continuous_id))
  have h₁ : v ∈ Ioo (-1:ℝ) 2 := ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have hf (w : ℝ) (hw : w ∉ Ioc (0:ℝ) 1) : pulse w = 0 ∧ rate w = 0 := by
    by_cases he : w = 0
    · simp [he,pulse,q,rate]
    exact support (fun h => hw ⟨lt_of_le_of_ne h.1 (Ne.symm he),h.2⟩)
  have ha := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := (-2:ℝ)) (b := 2) (μ := volume) (x₀ := v) (F := F) (F' := D)
    (bound := fun t => ‖K t‖ * 2) univ_mem
    (Eventually.of_forall fun x => (hc x).aestronglyMeasurable)
    ((hc v).intervalIntegrable _ _) he.aestronglyMeasurable
    (Eventually.of_forall fun t _ x _ => by
      rw [show D x t = _ from rfl,norm_mul]
      exact mul_le_mul_of_nonneg_left (rate_bound _) (norm_nonneg _))
    ((hk.norm.mul continuous_const).intervalIntegrable _ _)
    (Eventually.of_forall fun t _ x _ => by
      simpa [F,D] using! ((pulse_rate (x-t)).comp x ((hasDerivAt_id' x).sub_const t)).const_mul (K t))
  rw [shift h₁ K (fun w hw => (hf w hw).2)]
  apply ha.2.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds h₁] with x hx
  exact shift hx K (fun w hw => (hf w hw).1)

end
end LightSheet.LocalReset

/-!
# Removing the short-distance regulator in the local reset stress

At coincident arguments the two derivatives combine to a removable
singularity. Prove both the sign and a bound uniform in the range R.
-/
namespace LightSheet.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

def integrand (R v w : ℝ) :=
  atten (R*(v-w)/2) * quotient v w / (2*π)

def flux (R v : ℝ) := (∫ w in (0:ℝ)..1, integrand R v w) / mass

theorem regular_cont (R : ℝ) {d : ℝ} (hd : 0 < d) : Continuous (regular R d) := by
  unfold regular
  refine Continuous.div ((atten_cont.comp ?_).mul continuous_id) (by fun_prop) (fun t => ?_)
  · fun_prop
  · positivity

theorem integrand_cont (R : ℝ) : Continuous (Function.uncurry (integrand R)) := by
  unfold Function.uncurry integrand quotient
  exact ((atten_cont.comp (by fun_prop)).mul (by fun_prop)).div_const _

theorem section_cont (R v : ℝ) : Continuous (integrand R v) :=
  (integrand_cont R).comp (continuous_const.prodMk continuous_id)

theorem flux_cont (R : ℝ) : Continuous (flux R) :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (integrand_cont R) 0 1).div_const mass

theorem limits (R : ℝ) {v w : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) :
    0 ≤ integrand R v w ∧ integrand R v w ≤ 1/π := by
  have ht := atten_bounds (R*(v-w)/2)
  have hq := quotient_bounds hv hw
  unfold integrand
  refine ⟨div_nonneg (mul_nonneg ht.1.le hq.1) (by positivity),?_⟩
  have ha : atten (R*(v-w)/2) * quotient v w ≤ 2 :=
    (mul_le_of_le_one_left hq.1 ht.2).trans hq.2
  field_simp
  linarith

theorem flux_bounds (R : ℝ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    0 ≤ flux R v ∧ flux R v ≤ 1/π/mass := by
  refine ⟨div_nonneg (intervalIntegral.integral_nonneg zero_le_one
    (fun w hw => (limits R hv hw).1)) mass_pos.le,
    div_le_div_of_nonneg_right ?_ mass_pos.le⟩
  have he := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((section_cont R v).intervalIntegrable 0 1)
    (intervalIntegrable_const (c := 1/π)) (fun w hw => (limits R hv hw).2)
  simpa using he

theorem damped (R : ℝ) {v w : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) (d : ℝ) :
    regular R d (v-w) * wedge v w =
      integrand R v w * ((v-w)^2 / ((v-w)^2 + d^2)) := by
  rw [regular,factor hv hw,integrand,div_mul_eq_div_div]
  ring

theorem remove (R : ℝ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    Tendsto (fun d => (∫ w in (0:ℝ)..1, regular R d (v-w)*wedge v w) / mass)
      (𝓝[>] 0) (𝓝 (flux R v)) := by
  apply Tendsto.div_const
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1/π)
  · filter_upwards [self_mem_nhdsWithin] with d hd
    have hc : Continuous (fun w => regular R d (v-w)*wedge v w) :=
      ((regular_cont R hd).comp (continuous_const.sub continuous_id)).mul
        ((continuous_const.mul rate_cont).sub (continuous_const.mul pulse_cont))
    exact hc.aestronglyMeasurable
  · filter_upwards with d
    filter_upwards with w hw
    rw [uIoc_of_le zero_le_one] at hw
    have hc := Ioc_subset_Icc_self hw
    have ht := limits R hv hc
    rw [damped R hv hc,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ht.1 (by positivity))]
    exact (mul_le_of_le_one_right ht.1 (div_le_one_of_le₀
      (le_add_of_nonneg_right (sq_nonneg _)) (by positivity))).trans ht.2
  · exact intervalIntegrable_const
  · have ha : ∀ᵐ w : ℝ ∂volume, w ≠ v := by simp [ae_iff]
    filter_upwards [ha] with w hn hw
    rw [uIoc_of_le zero_le_one] at hw
    simp_rw [damped R hv (Ioc_subset_Icc_self hw)]
    have hp := pow_ne_zero 2 (sub_ne_zero.mpr hn.symm)
    have hc : ContinuousAt (fun d : ℝ =>
        integrand R v w * ((v-w)^2/((v-w)^2+d^2))) 0 := by
      exact continuousAt_const.mul (continuousAt_const.div
        (continuousAt_const.add (continuousAt_id.pow _)) (by simpa using hp))
    simpa [hp] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

end
end LightSheet.LocalReset

/-!
# From replacing one occupation to its point-split stress

If p projects onto the normalized pulse, the new covariance is
(1−p) P (1−p) + b p. Subtracting P gives two cross terms and a
real multiple of p. Leave the real part of P applied to the pulse
arbitrary. It cancels before either differentiation or taking limits.
-/
namespace LightSheet.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

def seaPulse (K r : ℝ → ℝ) (v : ℝ) : ℂ :=
  r v - (smear K pulse v : ℂ) * Complex.I

/-- r is the real part of P times the unnormalized mode and c is
the vacuum occupation in that mode. -/
def changeKernel (K r : ℝ → ℝ) (c b v w : ℝ) : ℂ :=
  ((↑(c+b) : ℂ) * pulse v * pulse w -
    pulse v * conj (seaPulse K r w) - seaPulse K r v * pulse w) / mass

theorem odd_part (K r : ℝ → ℝ) (c b v w : ℝ) :
    (changeKernel K r c b v w).im =
      (smear K pulse v * pulse w - pulse v * smear K pulse w) / mass := by
  simp [changeKernel,seaPulse]
  ring

def stress (K r : ℝ → ℝ) (c b v : ℝ) :=
  deriv (fun t => (changeKernel K r c b (v+t/2) (v-t/2)).im) 0

theorem differentiated {K : ℝ → ℝ} (hk : Continuous K) (r : ℝ → ℝ)
    (c b : ℝ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun t => (changeKernel K r c b (v+t/2) (v-t/2)).im)
      ((smear K rate v * pulse v - rate v * smear K pulse v) / mass) 0 := by
  have hi := (hasDerivAt_id' (0:ℝ)).div_const 2
  have hp : HasDerivAt (fun t => v+t/2) (1/2) 0 := hi.const_add v
  have hm : HasDerivAt (fun t => v-t/2) (-(1/2)) 0 := hi.const_sub v
  have hap : HasDerivAt (smear K pulse) (smear K rate v) (v+0/2) := by
    simpa using smear_deriv hk hv
  have ham : HasDerivAt (smear K pulse) (smear K rate v) (v-0/2) := by
    simpa using smear_deriv hk hv
  have hfp : HasDerivAt pulse (rate v) (v+0/2) := by simpa using pulse_rate v
  have hfm : HasDerivAt pulse (rate v) (v-0/2) := by simpa using pulse_rate v
  simp_rw [odd_part]
  apply ((((hap.comp 0 hp).mul (hfm.comp 0 hm)).sub
    ((hfp.comp 0 hp).mul (ham.comp 0 hm))).div_const mass).congr_deriv
  simp only [Function.comp_apply,zero_div,add_zero,sub_zero]
  ring

theorem stress_formula {K : ℝ → ℝ} (hk : Continuous K) (r : ℝ → ℝ)
    (c b : ℝ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    stress K r c b v = (∫ w in (0:ℝ)..1, K (v-w) * wedge v w) / mass := by
  have hc : Continuous (fun w => K (v-w)) := hk.comp (continuous_const.sub continuous_id)
  have ha : Continuous (fun w => K (v-w)*rate w*pulse v) :=
    (hc.mul rate_cont).mul continuous_const
  have hb : Continuous (fun w => rate v*(K (v-w)*pulse w)) :=
    continuous_const.mul (hc.mul pulse_cont)
  rw [stress,(differentiated hk r c b hv).deriv,smear,smear,
    ← intervalIntegral.integral_mul_const,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _)]
  congr 1
  apply intervalIntegral.integral_congr
  intro w _
  dsimp only [wedge,Pi.sub_apply]
  ring

/-- For every occupation, including a mixture of the two messages,
the regulated stress tends to the same continuous function. -/
theorem reset_limit (R : ℝ) (r : ℝ → ℝ → ℝ) (c : ℝ → ℝ) (b : ℝ) {v : ℝ}
    (hv : v ∈ Icc (0:ℝ) 1) :
    Tendsto (fun d => stress (regular R d) (r d) (c d) b v) (𝓝[>] 0) (𝓝 (flux R v)) := by
  apply (remove R hv).congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact (stress_formula (regular_cont R hd) (r d) (c d) b hv).symm

end
end LightSheet.LocalReset

/-!
# Removing the regulator before taking the stress derivative

Use the symmetric principal value. Since the vacuum kernel is odd,
subtracting the central value on a symmetric integration interval
does not affect any symmetric cutoff. Both the pulse and its first
derivative are Lipschitz on the required compact set.
-/
namespace LightSheet.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

def centered (K f : ℝ → ℝ) (v t : ℝ) := K t * (f (v-t) - f v)

def principal (K f : ℝ → ℝ) (v : ℝ) := ∫ t in (-2:ℝ)..2, centered K f v t

def Controlled (f : ℝ → ℝ) : Prop :=
  ∀ v ∈ Ioo (-1:ℝ) 2, ∀ t ∈ Icc (-2:ℝ) 2, |f (v-t) - f v| ≤ 100*|t|

theorem q_bounds (v : ℝ) : 0 ≤ q v ∧ q v ≤ 1 := by
  unfold q
  exact ⟨le_max_left _ _,max_le zero_le_one (by nlinarith [sq_nonneg (v-1/2)])⟩

theorem q_change {v t : ℝ} (hv : v ∈ Ioo (-1:ℝ) 2) (ht : t ∈ Icc (-2:ℝ) 2) :
    |q (v-t) - q v| ≤ 5*|t| := by
  rw [q,q,max_comm 0,max_comm 0]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [show (v-t)*(1-(v-t))-v*(1-v) = (2*v-1-t)*t by ring,abs_mul]
  exact mul_le_mul_of_nonneg_right
    (abs_le.mpr (by constructor <;> linarith [hv.1,hv.2,ht.1,ht.2])) (abs_nonneg _)

theorem pulse_control : Controlled pulse := by
  intro v hv t ht
  have ha := q_bounds (v-t)
  have hb := q_bounds v
  rw [pulse,pulse,sq_sub_sq]
  rw [abs_mul,abs_of_nonneg (add_nonneg ha.1 hb.1)]
  nlinarith [mul_le_mul (q_change hv ht) (add_le_add ha.2 hb.2)
    (add_nonneg ha.1 hb.1) (by positivity),abs_nonneg t]

theorem rate_control : Controlled rate := by
  intro v hv t ht
  have hq := q_change hv ht
  have hb : |1-2*(v-t)| ≤ 7 := abs_le.mpr (by
    constructor <;> linarith [hv.1,hv.2,ht.1,ht.2])
  rw [show rate (v-t)-rate v =
      2*(q (v-t)-q v)*(1-2*(v-t)) + 4*q v*t by unfold rate; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (q_bounds v).1]
  norm_num
  nlinarith [mul_le_mul hq hb (abs_nonneg _) (by positivity),
    mul_le_mul_of_nonneg_right (q_bounds v).2 (abs_nonneg t),abs_nonneg t]

theorem pv_meas (R : ℝ) : Measurable (pv R) := by
  unfold pv
  exact (atten_cont.measurable.comp (by fun_prop)).div (by fun_prop)

theorem pv_bound (R t : ℝ) : |pv R t| * (100*|t|) ≤ 100 / (2*π) := by
  have ht := atten_bounds (R*t/2)
  rw [pv,abs_div,abs_mul,abs_of_pos ht.1,abs_of_pos (by positivity : 0 < 2*π)]
  by_cases h : t = 0
  · subst t
    simp
    positivity
  · have he := abs_pos.mpr h
    field_simp
    linarith [ht.2]

theorem centered_meas {K f : ℝ → ℝ} (hk : Measurable K) (hf : Continuous f) (v : ℝ) :
    Measurable (centered K f v) :=
  hk.mul ((hf.comp (continuous_const.sub continuous_id)).sub continuous_const).measurable

theorem centered_bound {f : ℝ → ℝ} (hf : Controlled f) (R : ℝ)
    {v t : ℝ} (hv : v ∈ Ioo (-1:ℝ) 2) (ht : t ∈ uIoc (-2:ℝ) 2) :
    ‖centered (pv R) f v t‖ ≤ 100 / (2*π) := by
  rw [uIoc_of_le (by norm_num : (-2:ℝ) ≤ 2)] at ht
  rw [centered,Real.norm_eq_abs,abs_mul]
  exact (mul_le_mul_of_nonneg_left (hf v hv t (Ioc_subset_Icc_self ht)) (abs_nonneg _)).trans
    (pv_bound R t)

theorem principal_deriv (R : ℝ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    HasDerivAt (principal (pv R) pulse) (principal (pv R) rate v) v := by
  have h₁ : v ∈ Ioo (-1:ℝ) 2 := ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have hm (x) := (centered_meas (pv_meas R) pulse_cont x)
  have hi : IntervalIntegrable (centered (pv R) pulse v) volume (-2) 2 :=
    (intervalIntegrable_const (c := 100/(2*π))).mono_fun' (hm v).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
          exact centered_bound pulse_control R h₁ ht)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := (-2:ℝ)) (b := 2) (μ := volume) (x₀ := v)
    (F := centered (pv R) pulse) (F' := centered (pv R) rate)
    (bound := fun _ => 100/(2*π)) (isOpen_Ioo.mem_nhds h₁)
    (Eventually.of_forall fun x => (hm x).aestronglyMeasurable) hi
    (centered_meas (pv_meas R) rate_cont v).aestronglyMeasurable
    (Eventually.of_forall fun t ht _ hx => centered_bound rate_control R hx ht)
    intervalIntegrable_const
    (Eventually.of_forall fun t _ x _ => by
      simpa [centered] using! (((pulse_rate (x-t)).comp x
        ((hasDerivAt_id' x).sub_const t)).fun_sub (pulse_rate x)).const_mul (pv R t))).2

theorem regular_odd (R d t : ℝ) : regular R d (-t) = -regular R d t := by
  have he (z : ℝ) : atten (-z) = atten z := by
    by_cases h : z = 0
    · simp [h]
    rw [atten_eq (neg_ne_zero.mpr h),atten_eq h,sinh_neg,neg_div_neg_eq]
  simp only [regular,mul_neg,neg_div,he,neg_sq]

theorem center_regular (R : ℝ) {d : ℝ} (hd : 0 < d)
    {f : ℝ → ℝ} (hf : Continuous f) (hs : ∀ w ∉ Ioc (0:ℝ) 1, f w = 0)
    {v : ℝ} (hv : v ∈ Ioo (-1:ℝ) 2) :
    principal (regular R d) f v = smear (regular R d) f v := by
  have hc := regular_cont R hd
  have hz := intervalIntegral.integral_comp_sub_left (a := (-2:ℝ)) (b := 2) (regular R d) 0
  simp only [zero_sub,neg_neg,regular_odd,intervalIntegral.integral_neg] at hz
  have h₀ : (∫ t in (-2:ℝ)..2, regular R d t) = 0 := by linarith
  rw [shift hv _ hs,principal]
  simp only [centered,mul_sub]
  have h₁ : Continuous (fun t => regular R d t * f (v-t)) := hc.mul (hf.comp (continuous_const.sub continuous_id))
  have h₂ : Continuous (fun t => regular R d t * f v) := hc.mul continuous_const
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const,h₀,zero_mul,sub_zero]

theorem principal_limit (R : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (hb : Controlled f)
    (hs : ∀ w ∉ Ioc (0:ℝ) 1, f w = 0) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    Tendsto (fun d => smear (regular R d) f v) (𝓝[>] 0) (𝓝 (principal (pv R) f v)) := by
  have hx : v ∈ Ioo (-1:ℝ) 2 := ⟨by linarith [hv.1],by linarith [hv.2]⟩
  suffices h : Tendsto (fun d => principal (regular R d) f v)
      (𝓝[>] 0) (𝓝 (principal (pv R) f v)) by
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact center_regular R hd hf hs hx
  have he (d t : ℝ) : centered (regular R d) f v t =
      centered (pv R) f v t * (t^2 / (t^2+d^2)) := by
    by_cases ht : t = 0
    · simp [centered,ht]
    have hp : 0 < t^2+d^2 := by positivity
    unfold centered regular pv
    field_simp
  unfold principal
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 100/(2*π))
  · filter_upwards [self_mem_nhdsWithin] with d hd
    exact (centered_meas (regular_cont R hd).measurable hf v).aestronglyMeasurable
  · filter_upwards with d
    filter_upwards with t ht
    rw [he,norm_mul,Real.norm_eq_abs (t^2 / _),abs_of_nonneg (by positivity : 0 ≤ t^2/(t^2+d^2))]
    exact (mul_le_of_le_one_right (norm_nonneg _) (div_le_one_of_le₀
      (le_add_of_nonneg_right (sq_nonneg _)) (by positivity))).trans (centered_bound hb R hx ht)
  · exact intervalIntegrable_const
  · filter_upwards with t _
    by_cases ht : t = 0
    · simp [ht,centered]
    simp_rw [he]
    have hp := pow_ne_zero 2 ht
    have hc : ContinuousAt (fun d : ℝ => centered (pv R) f v t * (t^2 / (t^2+d^2))) 0 :=
      continuousAt_const.mul (continuousAt_const.div
        (continuousAt_const.add (continuousAt_id.pow _)) (by simpa using hp))
    simpa [hp] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

theorem principal_flux (R : ℝ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    (principal (pv R) rate v * pulse v - rate v * principal (pv R) pulse v) / mass =
      flux R v := by
  have hf (w : ℝ) (hw : w ∉ Ioc (0:ℝ) 1) : pulse w = 0 ∧ rate w = 0 := by
    by_cases he : w = 0
    · simp [he,pulse,q,rate]
    exact support (fun h => hw ⟨lt_of_le_of_ne h.1 (Ne.symm he),h.2⟩)
  have ht := principal_limit R rate_cont rate_control (fun w hw => (hf w hw).2) hv
  have hp := principal_limit R pulse_cont pulse_control (fun w hw => (hf w hw).1) hv
  apply tendsto_nhds_unique _ (reset_limit R (fun _ _ => 0) (fun _ => 0) 0 hv)
  apply (((ht.mul_const (pulse v)).sub (hp.const_mul (rate v))).div_const mass).congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact (differentiated (regular_cont R hd) (fun _ => 0) 0 0 hv).deriv.symm

end
end LightSheet.LocalReset
