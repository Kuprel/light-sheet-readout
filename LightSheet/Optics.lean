import LightSheet.Kernel
import LightSheet.NullSlab

/-!
# Using one common frequency cutoff in the affine coordinate

The constant affine regulator breaks translation invariance after
the change of coordinate. Pair positive and negative displacements
to bound the resulting asymmetric term.
-/
namespace LightSheet.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

def gap (R v t : ℝ) := x R v - x R (v-t)
def ratio (a u : ℝ) := u^2 / (u^2 + a^2)

theorem ratio_bounds (a u : ℝ) : ratio a u ∈ Icc (0:ℝ) 1 :=
  ⟨by unfold ratio; positivity,div_le_one_of_le₀
    (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)⟩

theorem reverse_gap (R v t : ℝ) : gap R v (-t) = -exp (-R*t) * gap R v t := by
  unfold gap x
  rw [show -R*(v-t) = -R*v+R*t by ring,show -R*(v- -t) = -R*v + -R*t by ring,
    exp_add,exp_add,neg_mul R t,exp_neg]
  have h := exp_pos (R*t)
  simp only [div_eq_mul_inv]
  field_simp
  ring

theorem ratio_change {a R t : ℝ} (ha : 0 < a) (hr : 0 < R) (ht : 0 ≤ t) (v : ℝ) :
    |ratio a (gap R v t) - ratio a (gap R v (-t))| ≤ 2*R*t := by
  let u := gap R v t
  let e := exp (-R*t)
  have he : e ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have hp : 0 < e := exp_pos _
  have he' : e^2 ≤ 1 := by nlinarith
  rw [reverse_gap]
  change |ratio a u - ratio a (-e*u)| ≤ _
  have h₁ : ratio a (-e*u) ≤ ratio a u := by
    unfold ratio
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr he') (sq_nonneg (u*a))]
  have h₂ : e^2 * ratio a u ≤ ratio a (-e*u) := by
    rw [ratio,ratio,← mul_div_assoc,mul_pow,neg_sq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (add_le_add_left (mul_le_of_le_one_left (sq_nonneg _) he') _)
  have h₃ : 1-e^2 ≤ 2*R*t := by
    have he₁ : -R*t+1 ≤ e := add_one_le_exp _
    nlinarith [sq_nonneg (e-1)]
  rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
  nlinarith [mul_le_of_le_one_right (sub_nonneg.mpr he') (ratio_bounds a u).2]

def damp (R a v t : ℝ) := pv R t * ratio a (gap R v t)

theorem affine_kernel {R a t : ℝ} (hr : 0 < R) (ha : 0 < a) (v : ℝ) :
    √(J R v * J R (v-t)) * (minusSea a (gap R v t)).im = -damp R a v t := by
  rw [imaginary ha,damp]
  by_cases ht : t = 0
  · simp [ht,ratio,gap]
  have hm : StrictMono (x R) := strictMono_of_deriv_pos fun w => by
    rw [(x_rate R w).deriv]
    exact positive hr w
  have hn : v ≠ v-t := fun h => ht (by linarith)
  have hu : gap R v t ≠ 0 := sub_ne_zero.mpr (hm.injective.ne hn)
  have he := pullback hr hn
  rw [sub_sub_cancel] at he
  change _ / (2*π*gap R v t) = _ at he
  rw [← he,ratio]
  field_simp
  ring

theorem damp_cont {R a : ℝ} (hr : 0 < R) (ha : 0 < a) (v : ℝ) :
    Continuous (damp R a v) := by
  have he : damp R a v = fun t =>
      -(√(J R v*J R (v-t)) * (-gap R v t / (2*π*(a^2 + gap R v t ^ 2)))) := by
    funext t
    have hh := affine_kernel (t := t) hr ha v
    rw [imaginary ha] at hh
    exact (neg_eq_iff_eq_neg.mp hh.symm)
  rw [he]
  have hj : Continuous (J R) := by unfold J; fun_prop
  have hx : Continuous (gap R v) := by unfold gap x; fun_prop
  exact (Continuous.mul (Continuous.sqrt (continuous_const.mul
    (hj.comp (continuous_const.sub continuous_id)))) (hx.neg.div
      (continuous_const.mul (continuous_const.add (hx.pow 2))) (fun t => by
        change 2*π*(a^2+gap R v t^2) ≠ 0
        positivity))).neg

theorem pv_odd (R t : ℝ) : pv R (-t) = -pv R t := by
  have he (z : ℝ) : atten (-z) = atten z := by
    by_cases h : z = 0
    · simp [h]
    rw [atten_eq (neg_ne_zero.mpr h),atten_eq h,sinh_neg,neg_div_neg_eq]
  simp only [pv,mul_neg,neg_div,he,div_neg]

theorem ratio_limit {R t : ℝ} (hr : 0 < R) (ht : t ≠ 0) (v : ℝ) :
    Tendsto (fun a => ratio a (gap R v t)) (𝓝[>] 0) (𝓝 1) := by
  have hm : StrictMono (x R) := strictMono_of_deriv_pos fun w => by
    rw [(x_rate R w).deriv]
    exact positive hr w
  have hp : gap R v t ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr
    (hm.injective.ne (show v ≠ v-t from fun h => ht (by linarith))))
  have hc : ContinuousAt (fun a : ℝ => ratio a (gap R v t)) 0 :=
    continuousAt_const.div (continuousAt_const.add (continuousAt_id.pow _)) (by simpa using hp)
  simpa [ratio,hp] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

theorem asymmetric_limit {R : ℝ} (hr : 0 < R) (v : ℝ) :
    Tendsto (fun a => ∫ t in (-2:ℝ)..2, damp R a v t) (𝓝[>] 0) (𝓝 0) := by
  let D (a : ℝ) := damp R a v
  have he (a : ℝ) (ha : 0 < a) :
      (∫ t in (-2:ℝ)..2, D a t) = ∫ t in (0:ℝ)..2, D a t + D a (-t) := by
    have hc : Continuous (D a) := damp_cont hr ha v
    have hn : Continuous (fun t => D a (-t)) := hc.comp continuous_neg
    have ht := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 2) (D a) 0
    simp only [zero_sub,neg_zero] at ht
    rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hn.intervalIntegrable _ _),
      ht,add_comm,intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  suffices h : Tendsto (fun a => ∫ t in (0:ℝ)..2, D a t + D a (-t)) (𝓝[>] 0)
      (𝓝 (∫ _ in (0:ℝ)..2, (0:ℝ))) by
    simp only [intervalIntegral.integral_zero] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (he a ha).symm
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => R/π)
  · filter_upwards [self_mem_nhdsWithin] with a ha
    have hc := damp_cont hr ha v
    exact (hc.add (hc.comp continuous_neg)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with a ha
    filter_upwards with t ht
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 2)] at ht
    have hp := ht.1
    change ‖damp R a v t + damp R a v (-t)‖ ≤ _
    rw [damp,damp,pv_odd,neg_mul,← sub_eq_add_neg,← mul_sub,Real.norm_eq_abs,abs_mul]
    refine (mul_le_mul_of_nonneg_left (ratio_change ha hr hp.le v) (abs_nonneg _)).trans ?_
    have hb := pv_bound R t
    rw [abs_of_pos hp] at hb
    nlinarith [mul_le_mul_of_nonneg_right hb hr.le,show 100/(2*π)*R=50*(R/π) by ring]
  · exact intervalIntegrable_const
  · filter_upwards with t ht
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 2)] at ht
    simpa only [D,damp,mul_one,pv_odd,add_neg_cancel] using!
      ((ratio_limit hr ht.1.ne' v).const_mul (pv R t)).add
        ((ratio_limit hr (neg_ne_zero.mpr ht.1.ne') v).const_mul (pv R (-t)))

/-- The imaginary vacuum leg with one affine frequency cutoff a.
The minus sign extracts the positive-sign convolution used in seaPulse. -/
def affineSea (R a v : ℝ) := ∫ w in (0:ℝ)..1,
  -(√(J R v * J R w) * (minusSea a (x R v-x R w)).im) * pulse w

theorem affine_vacuum {R v : ℝ} (hr : 0 < R) (hv : v ∈ Ioo (-1:ℝ) 2) :
    Tendsto (fun a => affineSea R a v) (𝓝[>] 0) (𝓝 (principal (pv R) pulse v)) := by
  have hc : Tendsto (fun a => principal (damp R a v) pulse v)
      (𝓝[>] 0) (𝓝 (principal (pv R) pulse v)) := by
    unfold principal
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 100/(2*π))
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact (centered_meas (damp_cont hr ha v).measurable pulse_cont v).aestronglyMeasurable
    · filter_upwards with a
      filter_upwards with t ht
      have he : centered (damp R a v) pulse v t =
          centered (pv R) pulse v t * ratio a (gap R v t) := by unfold centered damp; ring
      rw [he,norm_mul,Real.norm_eq_abs (ratio _ _),abs_of_nonneg (ratio_bounds a _).1]
      exact (mul_le_of_le_one_right (norm_nonneg _) (ratio_bounds a _).2).trans
        (centered_bound pulse_control R hv ht)
    · exact intervalIntegrable_const
    · filter_upwards with t _
      by_cases ht : t = 0
      · simp [ht,centered]
      simpa only [centered,damp,mul_one] using!
        (((ratio_limit hr ht v).const_mul (pv R t)).mul_const (pulse (v-t)-pulse v))
  have he := hc.add ((asymmetric_limit hr v).mul_const (pulse v))
  rw [zero_mul,add_zero] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hd := damp_cont hr ha v
  have hs (w : ℝ) (hw : w ∉ Ioc (0:ℝ) 1) : pulse w = 0 := by
    by_cases h : w = 0
    · simp [h,pulse,q]
    exact (support (fun g => hw ⟨lt_of_le_of_ne g.1 (Ne.symm h),g.2⟩)).1
  have hi : Continuous (fun t => damp R a v t * pulse (v-t)) :=
    hd.mul (pulse_cont.comp (continuous_const.sub continuous_id))
  have hj : Continuous (fun t => damp R a v t * pulse v) := hd.mul continuous_const
  change principal (damp R a v) pulse v + _ = _
  unfold principal
  simp only [centered,mul_sub]
  rw [intervalIntegral.integral_sub (hi.intervalIntegrable _ _) (hj.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const,sub_add_cancel,← shift hv _ hs]
  apply intervalIntegral.integral_congr
  intro w _
  have hk := affine_kernel (t := v-w) hr ha v
  simp only [gap,sub_sub_cancel] at hk
  simp only [hk,neg_neg]

end
end LightSheet.LocalReset

/-!
# Checking the stress directly in the affine coordinate

Take the two derivatives after transforming each leg of the
subtracted kernel back to the original coordinate. Derivatives of the
half-densities multiply the vanishing diagonal imaginary part.
-/
namespace LightSheet.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

def affineOdd (R : ℝ) (K r : ℝ → ℝ) (c b s t : ℝ) :=
  let y := chart R (s+t/2)
  let z := chart R (s-t/2)
  (changeKernel K r c b y z).im / √(J R y * J R z)

def split (R : ℝ) (F : ℝ → ℝ) (s t : ℝ) :=
  let y := chart R (s+t/2)
  let z := chart R (s-t/2)
  ((F y * pulse z - pulse y * F z) / mass) / √(J R y * J R z)

theorem split_deriv {F : ℝ → ℝ} {D R s : ℝ}
    (hr : 0 < R) (hs : s ∈ Icc (0:ℝ) 1) (ha : HasDerivAt F D (chart R s)) :
    HasDerivAt (split R F s)
      ((D * pulse (chart R s) - rate (chart R s) * F (chart R s)) / mass /
      J R (chart R s)^2) 0 := by
  let v := chart R s
  let y := fun t : ℝ => chart R (s+t/2)
  let z := fun t : ℝ => chart R (s-t/2)
  have hy : y 0 = v := by simp [y,v]
  have hz : z 0 = v := by simp [z,v]
  have hj := positive hr v
  have hi := (hasDerivAt_id' (0:ℝ)).div_const 2
  have hp : HasDerivAt y ((J R v)⁻¹*(1/2)) 0 := by
    have h : HasDerivAt (chart R) (J R v)⁻¹ (s+0/2) := by simpa using chart_rate hr hs
    exact h.comp 0 (hi.const_add s)
  have hm : HasDerivAt z ((J R v)⁻¹*(-(1/2))) 0 := by
    have h : HasDerivAt (chart R) (J R v)⁻¹ (s-0/2) := by simpa using chart_rate hr hs
    exact h.comp 0 (hi.const_sub s)
  have hap := (show HasDerivAt F D (y 0) by rwa [hy]).comp 0 hp
  have ham := (show HasDerivAt F D (z 0) by rwa [hz]).comp 0 hm
  have hfp := (show HasDerivAt pulse (rate v) (y 0) by rw [hy]; exact pulse_rate v).comp 0 hp
  have hfm := (show HasDerivAt pulse (rate v) (z 0) by rw [hz]; exact pulse_rate v).comp 0 hm
  have hnum := (((hap.fun_mul hfm).fun_sub (hfp.fun_mul ham)).div_const mass)
  have hd : Differentiable ℝ (J R) := by unfold J; fun_prop
  have hden := (((hd (y 0)).hasDerivAt.comp 0 hp).fun_mul
    ((hd (z 0)).hasDerivAt.comp 0 hm)).sqrt (by
      dsimp only [Function.comp_apply]
      rw [hy,hz]
      positivity)
  have hsqrt : √(J R (y 0) * J R (z 0)) = J R v := by
    rw [hy,hz,← sq,Real.sqrt_sq hj.le]
  have hratio := hnum.div hden (by
    dsimp only [Function.comp_apply]
    rw [hsqrt]
    exact hj.ne')
  unfold split
  apply hratio.congr_deriv
  dsimp only [Function.comp_apply]
  rw [hsqrt,hy,hz]
  change _ = (D * pulse v - rate v * F v) / mass / J R v^2
  have hn := mass_pos
  field_simp
  ring

theorem rescale {K : ℝ → ℝ} (hk : Continuous K) (r : ℝ → ℝ)
    (c b : ℝ) {R s : ℝ} (hr : 0 < R) (hs : s ∈ Icc (0:ℝ) 1) :
    HasDerivAt (affineOdd R K r c b s)
      (stress K r c b (chart R s) / J R (chart R s)^2) 0 := by
  rw [stress,(differentiated hk r c b (chart_maps hr hs)).deriv]
  have he : affineOdd R K r c b s = split R (smear K pulse) s := by
    funext t
    simp only [split,affineOdd,odd_part]
  rw [he]
  exact split_deriv hr hs (smear_deriv hk (chart_maps hr hs))

theorem principal_affine {R s : ℝ} (hr : 0 < R) (hs : s ∈ Icc (0:ℝ) 1) :
    HasDerivAt (split R (principal (pv R) pulse) s) (flux R (chart R s) / J R (chart R s)^2) 0 := by
  have h := split_deriv hr hs (principal_deriv R (chart_maps hr hs))
  rwa [principal_flux R (chart_maps hr hs)] at h

end
end LightSheet.LocalReset

/-!
# Identifying the kernel of the occupation reset

Evaluate the CAR identity in the input state. The two single-leg
contractions are P applied to the normalized mode and its adjoint.
The mode and the contractions carry the same normalization.
-/
namespace LightSheet.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

def ladder : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;0,0]

theorem concrete : Mode ladder := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [ladder,Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply,Matrix.vecMul,dotProduct]

def amplitude (v : ℝ) : ℂ := (pulse v : ℂ) / (√mass : ℝ)

theorem kernel {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {a : A}
    (h : Mode a) (ω : A →ₗ[ℂ] ℂ) (hω : ω 1 = 1) (b : Bool)
    (K r : ℝ → ℝ) (c v w : ℝ) (X Y : A) (hx : apart a X) (hy : apart a Y)
    (hc : ω (star a*a) = c)
    (hl : ω ((X + amplitude w • star a)*a) = conj (seaPulse K r w) / (√mass : ℝ))
    (hr : ω (star a*(Y + amplitude v • a)) = seaPulse K r v / (√mass : ℝ)) :
    let Z := (X + amplitude w • star a)*(Y + amplitude v • a)
    ω (reset a b Z) - ω Z = changeKernel K r c (if b then 1 else 0) v w := by
  dsimp only
  rw [h.covariance b X Y hx hy]
  have he : ((√mass : ℝ) : ℂ)^2 = (mass : ℂ) := by
    rw [← Complex.ofReal_pow,sq_sqrt mass_pos.le]
  have hp : ((√mass : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr mass_pos).ne'
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,map_add,map_smul,
    smul_eq_mul,hc,amplitude] at hl hr ⊢
  rw [eq_sub_of_add_eq hl,eq_sub_of_add_eq hr]
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte,hω,map_zero,changeKernel,
    Complex.ofReal_add,Complex.ofReal_zero,Complex.ofReal_one,← he] <;> field_simp <;> ring

end
end LightSheet.LocalReset

/-!
# Solving the linearized optical equations for the reset

Start with unit area and zero expansion. In affine coordinates
T(x(v)) = ℏ flux(v) / J(v)². Integrate the two equations with the
actual source. The area estimate uses its first moment about the
final cut, not its unweighted integral.
-/
namespace LightSheet.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open NullSlab

def integrated (R : ℝ) (f : ℝ → ℝ) (s : ℝ) := ∫ v in (0:ℝ)..chart R s, f v
def source (R ℏ v : ℝ) := ℏ * flux R v / J R v
def solution (G ℏ R : ℝ) : Pencil where
  A s := 1 - 8*π*G*(s*integrated R (source R ℏ) s -
    integrated R (fun v => x R v*source R ℏ v) s)
  θ s := -(8*π*G) * integrated R (source R ℏ) s
  T s := source R ℏ (chart R s) / J R (chart R s)

variable {G ℏ R s : ℝ}

theorem x_cont (R : ℝ) : Continuous (x R) :=
  continuous_iff_continuousAt.mpr fun v => (x_rate R v).continuousAt

theorem J_cont (R : ℝ) : Continuous (J R) := by unfold J; fun_prop

theorem source_cont (hr : 0 < R) (ℏ : ℝ) : Continuous (source R ℏ) :=
  (continuous_const.mul (flux_cont R)).div (J_cont R) (fun v => (positive hr v).ne')

theorem integrated_rate (hr : 0 < R) (hs : s ∈ Icc (0:ℝ) 1)
    {f : ℝ → ℝ} (h : Continuous f) :
    HasDerivAt (integrated R f) (f (chart R s) * (J R (chart R s))⁻¹) s :=
  (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt).comp s (chart_rate hr hs)

theorem T_cont (G ℏ : ℝ) (hr : 0 < R) :
    ContinuousOn (solution G ℏ R).T (Icc (0:ℝ) 1) := by
  have hc : ContinuousOn (chart R) (Icc (0:ℝ) 1) := fun s hs =>
    (chart_rate hr hs).continuousAt.continuousWithinAt
  exact ((source_cont hr ℏ).comp_continuousOn hc).div
    ((J_cont R).comp_continuousOn hc) (fun s _ => (positive hr _).ne')

theorem focus (hg : 0 < G) (hh : 0 < ℏ) (hr : 0 < R) :
    Focusing G (solution G ℏ R) where
  area s hs := by
    have h₀ := integrated_rate hr hs (source_cont hr ℏ)
    have h₁ := integrated_rate hr hs ((x_cont R).mul (source_cont hr ℏ))
    apply (((((hasDerivAt_id' s).fun_mul h₀).fun_sub h₁).const_mul (8*π*G)).const_sub 1).congr_deriv
    simp only [solution,Pi.mul_apply,x_chart hr hs]
    ring
  ray s hs := by
    simpa only [solution,div_eq_mul_inv] using!
      (integrated_rate hr hs (source_cont hr ℏ)).const_mul (-(8*π*G))
  stress := ContinuousOn.intervalIntegrable (by
    rw [uIcc_of_le zero_le_one]
    exact T_cont G ℏ hr)
  contracting s hs := by
    have hc := chart_maps hr hs
    apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
    refine intervalIntegral.integral_nonneg hc.1 (fun v hv => ?_)
    exact div_nonneg (mul_nonneg hh.le (flux_bounds R ⟨hv.1,hv.2.trans hc.2⟩).1)
      (positive hr v).le

theorem initial (G ℏ : ℝ) (hr : 0 < R) :
    (solution G ℏ R).A 0 = 1 ∧ (solution G ℏ R).θ 0 = 0 := by
  have he := chart_x hr 0
  rw [(ends hr).1] at he
  simp [solution,integrated,he]

def bill (G ℏ R : ℝ) :=
  ((solution G ℏ R).A 0 - (solution G ℏ R).A 1) / (4*G*ℏ)

theorem cost (hg : 0 < G) (hh : 0 < ℏ) (hr : 0 < R) :
    bill G ℏ R ≤ 2 / (R*mass) := by
  let f := source R ℏ
  have hc : Continuous f := source_cont hr ℏ
  have hc' : Continuous (fun v => x R v * f v) := (x_cont R).mul hc
  have hi : (∫ v in (0:ℝ)..1, f v - x R v*f v) ≤ ℏ*(1/R)*(1/π/mass) := by
    have hb := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((hc.sub hc').intervalIntegrable 0 1)
      (intervalIntegrable_const (c := ℏ*(1/R)*(1/π/mass))) (fun v hv => by
        change f v - x R v*f v ≤ _
        calc
          _ = ℏ*((1-x R v)/J R v)*flux R v := by unfold f source; ring
          _ ≤ ℏ*(1/R)*flux R v := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (weight hr v) hh.le) (flux_bounds R hv).1
          _ ≤ _ := mul_le_mul_of_nonneg_left (flux_bounds R hv).2 (by positivity))
    simpa using hb
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _)] at hi
  have he := chart_x hr 1
  rw [(ends hr).2] at he
  rw [bill,(initial G ℏ hr).1]
  simp only [solution,integrated,he,one_mul,sub_sub_cancel]
  refine (div_le_iff₀ (by positivity)).mpr ((mul_le_mul_of_nonneg_left hi
    (by positivity : 0 ≤ 8*π*G)).trans ?_)
  have hp := mass_pos
  apply le_of_eq
  field_simp
  ring

end
end LightSheet.LocalReset

/-!
# A uniform weak-field regime

Choose the mode first. For this fixed mode all three quantities in
the weak-field estimate are bounded on the closed interval, including
near the final cut where the mode changes most rapidly.
-/
namespace LightSheet.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open NullSlab

def size (G ℏ R s : ℝ) :=
  let P := solution G ℏ R
  |8*π*G*P.T s| + |P.θ s| + |1-P.A s|

theorem scaling {G : ℝ} (hg : 0 < G) (ℏ R s : ℝ) :
    size G ℏ R s = G * size 1 ℏ R s := by
  simp only [size,solution,sub_sub_cancel,abs_mul,abs_neg,abs_of_pos hg,abs_one]
  ring

theorem weak {ℏ R η : ℝ} (hh : 0 < ℏ) (hr : 0 < R) (he : 0 < η) :
    ∃ G : ℝ, 0 < G ∧ ∀ s ∈ Icc (0:ℝ) 1, size G ℏ R s < η ∧ 0 < (solution G ℏ R).A s := by
  have hf := focus one_pos hh hr
  have hθ : ContinuousOn (solution 1 ℏ R).θ (Icc (0:ℝ) 1) := fun s hs =>
    (hf.ray s hs).continuousAt.continuousWithinAt
  have ha : ContinuousOn (solution 1 ℏ R).A (Icc (0:ℝ) 1) := fun s hs =>
    (hf.area s hs).continuousAt.continuousWithinAt
  have hc : ContinuousOn (size 1 ℏ R) (Icc (0:ℝ) 1) :=
    ((continuousOn_const.mul (T_cont 1 ℏ hr)).abs.add hθ.abs).add
      (continuousOn_const.sub ha).abs
  obtain ⟨C,hc'⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨G,hg,hG⟩ := exists_between (show 0 < min η 1 / (1+|C|) by positivity)
  refine ⟨G,hg,fun s hs => ?_⟩
  have h : size G ℏ R s < min η 1 := by
    rw [scaling hg]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hg.le)
      ((lt_div_iff₀ (by positivity : 0 < 1+|C|)).mp hG)
    have hi := hc' s hs
    rw [Real.norm_eq_abs] at hi
    linarith [le_abs_self (size 1 ℏ R s),le_abs_self C]
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  refine ⟨h₁,?_⟩
  simp only [size] at h₂
  linarith [le_abs_self (1-(solution G ℏ R).A s),
    abs_nonneg (8*π*G*(solution G ℏ R).T s),abs_nonneg ((solution G ℏ R).θ s)]

theorem flux_mid (R : ℝ) : 0 < flux R (1/2) := by
  apply div_pos _ mass_pos
  apply intervalIntegral.integral_pos zero_lt_one
  · exact (section_cont R _).continuousOn
  · exact fun w hw => (limits R (by norm_num : (1/2:ℝ) ∈ Icc 0 1) (Ioc_subset_Icc_self hw)).1
  · refine ⟨1/2,by norm_num,?_⟩
    norm_num [integrand,quotient,atten_zero]
    positivity

theorem cost_pos {G ℏ R : ℝ} (hg : 0 < G) (hh : 0 < ℏ) (hr : 0 < R) :
    0 < bill G ℏ R := by
  let f := source R ℏ
  have hc : Continuous f := source_cont hr ℏ
  have hc' : Continuous (fun v => x R v * f v) := (x_cont R).mul hc
  have hm : StrictMono (x R) := strictMono_of_deriv_pos fun v => by
    rw [(x_rate R v).deriv]
    exact positive hr v
  have h : 0 < ∫ v in (0:ℝ)..1, f v - x R v*f v := by
    apply intervalIntegral.integral_pos zero_lt_one
    · exact (hc.sub hc').continuousOn
    · intro v hv
      have ha := hm.monotone hv.2
      rw [(ends hr).2] at ha
      exact sub_nonneg.mpr (mul_le_of_le_one_left (div_nonneg
        (mul_nonneg hh.le (flux_bounds R (Ioc_subset_Icc_self hv)).1) (positive hr _).le) ha)
    · refine ⟨1/2,by norm_num,?_⟩
      have ha := hm (show (1/2:ℝ) < 1 by norm_num)
      rw [(ends hr).2] at ha
      exact sub_pos.mpr (mul_lt_of_lt_one_left (div_pos
        (mul_pos hh (flux_mid R)) (positive hr _)) ha)
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _)] at h
  have he := chart_x hr 1
  rw [(ends hr).2] at he
  rw [bill,(initial G ℏ hr).1]
  simp only [solution,integrated,he,one_mul,sub_sub_cancel]
  exact div_pos (mul_pos (by positivity) h) (by positivity)

end
end LightSheet.LocalReset

/-!
# No area-only bound for noisy readout after a local occupation reset

The light sheet sees only the outgoing field, with no extra term for
the sender's auxiliary system. Use the free chiral vacuum covariance,
one normalized mode and the first-order focusing equation. The field
stress is the same for either bit and for the uniform mixture.
-/
namespace LightSheet.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open NullSlab

theorem same_mode {R v : ℝ} (hr : 0 < R) (hv : v ∈ Icc (0:ℝ) 1) :
    localMode R (x R v) * √(J R v) = pulse v / √mass := by
  have hm : StrictMono (x R) := strictMono_of_deriv_pos fun t => by
    rw [(x_rate R t).deriv]
    exact positive hr t
  have hx : x R v ∈ Icc (0:ℝ) 1 :=
    ⟨(ends hr).1 ▸ hm.monotone hv.1,(ends hr).2 ▸ hm.monotone hv.2⟩
  rw [localMode,indicator_of_mem hx,envelope,chart_x hr,Real.sqrt_mul mass_pos.le]
  have hp := positive hr v
  have hn := mass_pos
  field_simp

variable {G ℏ R s : ℝ}

/-- Differentiate before removing the cutoff. This holds for every
real part of the contraction and every output occupation b. -/
theorem affine_limit (hr : 0 < R) (hs : s ∈ Icc (0:ℝ) 1)
    (r : ℝ → ℝ → ℝ) (c : ℝ → ℝ) (b : ℝ) :
    Tendsto (fun d => ℏ * deriv (affineOdd R (regular R d) (r d) (c d) b s) 0)
      (𝓝[>] 0) (𝓝 ((solution G ℏ R).T s)) := by
  have he : (solution G ℏ R).T s = ℏ * (flux R (chart R s) / J R (chart R s)^2) := by
    simp only [solution,source]
    ring
  rw [he]
  apply (((reset_limit R r c b (chart_maps hr hs)).div_const
    (J R (chart R s)^2)).const_mul ℏ).congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  rw [(rescale (regular_cont R hd) (r d) (c d) b hr hs).deriv]

/-- Remove the cutoff before differentiating. -/
theorem affine_pv (hr : 0 < R) (hs : s ∈ Icc (0:ℝ) 1) :
    ℏ * deriv (split R (principal (pv R) pulse) s) 0 = (solution G ℏ R).T s := by
  rw [(principal_affine hr hs).deriv]
  simp only [solution,source]
  ring

variable {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]

def loss (G ℏ R : ℝ) :=
  area μ (fun _ => solution G ℏ R) 0 - area μ (fun _ => solution G ℏ R) 1

theorem loss_eq (G ℏ R : ℝ) : loss μ G ℏ R / (4*G*ℏ) = bill G ℏ R := by
  simp [loss,area,bill]

structure Experiment (G ℏ R η : ℝ) : Prop where
  coupling : 0 < G
  range : 0 < R
  local_support : tsupport (localMode R) ⊆ Icc (0:ℝ) 1
  norm_one : ∫ s in (0:ℝ)..1, (localMode R s)^2 = 1
  pullback_mode : ∀ v ∈ Icc (0:ℝ) 1, localMode R (x R v) * √(J R v) = pulse v / √mass
  gate : ∀ b, star (swapGate ladder) * swapGate ladder = 1 ∧
    swapGate ladder * star (swapGate ladder) = 1 ∧ reduced ladder b = reset ladder b
  signal : ∀ b, reset ladder b ((1/4:ℂ) • 1 + (1/2:ℂ) • (star ladder*ladder)) =
    (click b : ℂ) • 1
  trials : (∀ b y, 0 ≤ response b y) ∧ (∀ b, ∑ y, response b y = 1)
  error : errorRate = 1/4
  information : 0 < advantage ∧ advantage ≤ info
  vacuum : ∀ v ∈ Ioo (-1:ℝ) 2, Tendsto (fun a => affineSea R a v) (𝓝[>] 0)
    (𝓝 (principal (pv R) pulse v))
  field : ∀ s ∈ Icc (0:ℝ) 1, ℏ * deriv (split R (principal (pv R) pulse) s) 0 =
    (solution G ℏ R).T s
  regulated_field : ∀ s ∈ Icc (0:ℝ) 1, ∀ (r : ℝ → ℝ → ℝ) (c : ℝ → ℝ) (b : ℝ),
    Tendsto (fun d => ℏ * deriv (affineOdd R (regular R d) (r d) (c d) b s) 0)
      (𝓝[>] 0) (𝓝 ((solution G ℏ R).T s))
  geometry : Sheet G ℏ μ (fun _ => solution G ℏ R)
  start : (solution G ℏ R).A 0 = 1 ∧ (solution G ℏ R).θ 0 = 0
  small : ∀ s ∈ Icc (0:ℝ) 1, size G ℏ R s < η ∧ 0 < (solution G ℏ R).A s
  violation : 0 < loss μ G ℏ R / (4*G*ℏ) ∧ loss μ G ℏ R / (4*G*ℏ) < info

/-- The error is fixed at 1/4. For any positive tolerance, all along
the sheet the weak-field quantities are smaller than the tolerance.
The area in entropy units is also below it and strictly positive. -/
theorem counterexample {η : ℝ} (hh : 0 < ℏ) (he : 0 < η) :
    ∃ R G, Experiment μ G ℏ R η ∧ loss μ G ℏ R / (4*G*ℏ) < η := by
  have h₁ := readout.1
  have h₂ := mass_pos
  have h₃ := lt_min h₁ he
  obtain ⟨R,hr⟩ := exists_gt (2 / (min advantage η * mass))
  have hR : 0 < R := lt_trans (by positivity) hr
  obtain ⟨G,hg,hw⟩ := weak hh hR he
  have hi : loss μ G ℏ R / (4*G*ℏ) < min advantage η := by
    rw [loss_eq]
    apply lt_of_le_of_lt (cost hg hh hR)
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hr
    linarith
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hi
  refine ⟨R,G,⟨hg,hR,confined R,normalized hR,fun _ hv => same_mode hR hv,
    dilation concrete,effect concrete,channel,noise,readout,
    fun _ hv => affine_vacuum hR hv,fun _ hs => affine_pv hR hs,
    fun _ hs => affine_limit hR hs,
    ⟨Eventually.of_forall (fun _ => focus hg hh hR),integrable_const _,
      integrable_const _,integrable_const _⟩,initial G ℏ hR,hw,
    ?_,ha.trans_le readout.2⟩,hb⟩
  rw [loss_eq]
  exact cost_pos hg hh hR

end
end LightSheet.LocalReset
