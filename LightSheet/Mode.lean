import LightSheet.Entropy

/-!
# Deterministically emptying or filling one fermionic mode

In the Heisenberg picture the reset has Kraus operators a and aa†
for an empty output, a† and a†a for a filled output. Both outcomes
are retained. Odd Kraus operators can exchange a fermion with an
auxiliary mode. The dual channels preserve all products of two
orthogonal-mode fields and kill their cross terms with this mode.
-/
namespace LightSheet.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

variable {A : Type*} [Ring A] [StarRing A] {a : A}

structure Mode (a : A) : Prop where
  square : a*a = 0
  car : a*star a + star a*a = 1

def erase (a X : A) := a*star a * X * (a*star a) + star a * X * a

def reset (a : A) (b : Bool) := if b then erase (star a) else erase a

def apart (a X : A) := a*X = -(X*a) ∧ star a*X = -(X*star a)

namespace Mode
variable (h : Mode a)
include h

theorem dual : Mode (star a) where
  square := by rw [← star_mul,h.square,star_zero]
  car := by rw [star_star,add_comm,h.car]

theorem sandwich : a*star a*a = a := by
  rw [eq_sub_of_add_eq h.car,sub_mul,mul_assoc (star a),h.square,mul_zero,one_mul,sub_zero]

theorem complete : star (a*star a) * (a*star a) + star a*a = 1 := by
  rw [star_mul,star_star,← mul_assoc,h.sandwich,h.car]

theorem keep : erase a 1 = 1 := by
  rw [erase,mul_one,mul_one,← mul_assoc,h.sandwich,h.car]

theorem occupied : erase a (star a*a) = 0 := by
  simp only [erase,← mul_assoc]
  rw [mul_assoc a (star a) (star a),h.dual.square]
  simp

theorem bit (b : Bool) :
    reset a b (star a*a) = if b then 1 else 0 := by
  cases b
  · exact h.occupied
  · change erase (star a) (star a*a) = 1
    have he := h.dual.sandwich
    rw [star_star] at he
    simp only [erase,star_star,← mul_assoc,he,h.sandwich]
    rw [add_comm,h.car]

omit h in
theorem preserve_aux (X Y : A) (hx : apart a X) (hy : apart a Y) :
    a*(X*Y) = X*Y*a ∧ star a*(X*Y) = X*Y*star a := by
  constructor
  · rw [← mul_assoc,hx.1,neg_mul,mul_assoc X,hy.1,mul_neg,neg_neg,mul_assoc]
  · rw [← mul_assoc,hx.2,neg_mul,mul_assoc X,hy.2,mul_neg,neg_neg,mul_assoc]

theorem preserve (Z : A) (hx : a*Z = Z*a) (hy : star a*Z = Z*star a) :
    erase a Z = Z := by
  rw [erase,mul_assoc a (star a) Z,hy,← mul_assoc a Z,hx]
  simp only [← mul_assoc]
  rw [mul_assoc Z a (star a),mul_assoc Z (a*star a) a,h.sandwich,
    mul_assoc Z a (star a),mul_assoc Z (star a) a,← mul_add,h.car,mul_one]

theorem cross (X : A) (hx : apart a X) :
    erase a (X*a) = 0 ∧ erase a (X*star a) = 0 := by
  constructor
  · simp only [erase,← mul_assoc]
    simp only [mul_assoc,h.square,mul_zero,zero_mul,add_zero]
  · rw [erase,mul_assoc a (star a),← mul_assoc (star a) X,hx.2,neg_mul,mul_assoc X,
      h.dual.square]
    simp

theorem unital (b : Bool) : reset a b 1 = 1 := by
  cases b
  · exact h.keep
  · exact h.dual.keep

omit h in
theorem flip {X : A} (hx : apart a X) : apart (star a) X := by
  simpa only [apart,star_star,and_comm] using hx

theorem mixed (b : Bool) (X Y : A) (hx : apart a X) (hy : apart a Y) :
    reset a b (X*Y) = X*Y ∧ reset a b (X*a) = 0 ∧ reset a b (star a*Y) = 0 := by
  obtain ⟨hf,hg⟩ := preserve_aux X Y hx hy
  have hm : ∀ Z : A, reset a b (-Z) = -reset a b Z := by
    intro Z
    cases b <;> simp [reset,erase,add_comm]
  rw [hy.2,hm]
  cases b
  · exact ⟨h.preserve _ hf hg,(h.cross X hx).1,by simpa only [neg_eq_zero] using! (h.cross Y hy).2⟩
  · have hx' := (h.dual.cross X (flip hx)).2
    rw [star_star] at hx'
    exact ⟨h.dual.preserve _ hg (by rwa [star_star]),hx',
      by simpa only [neg_eq_zero] using! (h.dual.cross Y (flip hy)).1⟩

variable [Algebra ℂ A]

/-- The Heisenberg two-point function keeps the compression to
the orthogonal complement and adds b times the mode projector. -/
theorem covariance (b : Bool) (X Y : A) (hx : apart a X) (hy : apart a Y) (u v : ℂ) :
    reset a b ((X + u • star a)*(Y + v • a)) =
      X*Y + (u*v) • (if b then (1:A) else 0) := by
  have h₁ (Z W : A) : reset a b (Z+W) = reset a b Z + reset a b W := by
    cases b <;> simp [reset,erase,mul_add,add_mul] <;> abel
  have h₂ (r : ℂ) (Z : A) : reset a b (r • Z) = r • reset a b Z := by
    cases b <;> simp [reset,erase,smul_add]
  obtain ⟨hp,hq,hr⟩ := h.mixed b X Y hx hy
  rw [add_mul,mul_add,mul_add,mul_smul_comm,smul_mul_assoc,smul_mul_smul_comm,
    h₁,h₁,h₁,h₂,h₂,h₂,h.bit,hp,hq,hr,smul_zero,smul_zero,add_zero,zero_add]
end Mode

end
end LightSheet.LocalReset

/-!
# Auxiliary-mode implementation

In the basis of the auxiliary empty and filled states, the diagonal
blocks of the gate are even and the off-diagonal blocks exchange a
fermion. Tracing out the auxiliary mode gives exactly the reset.
-/
namespace LightSheet.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

variable {A : Type*} [Ring A] [StarRing A] {a : A}

def swapGate (a : A) : Matrix (Fin 2) (Fin 2) A :=
  !![a*star a, star a; a, -(star a*a)]

theorem swap_adjoint (a : A) : star (swapGate a) = swapGate a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply,swapGate]

theorem swap_inverse (h : Mode a) : swapGate a * swapGate a = 1 := by
  have hd := h.dual.sandwich
  rw [star_star] at hd
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [swapGate,← mul_assoc,h.sandwich,hd, h.car]
  · rw [mul_assoc a,h.dual.square,mul_zero]
    simp
  · rw [mul_assoc (star a),h.square,mul_zero]
    simp

def reduced (a : A) (b : Bool) (Z : A) :=
  let U := swapGate a
  let j : Fin 2 := if b then 1 else 0
  ∑ i, star (U i j) * Z * U i j

theorem dilation (h : Mode a) (b : Bool) :
    star (swapGate a) * swapGate a = 1 ∧ swapGate a * star (swapGate a) = 1 ∧
    reduced a b = reset a b := by
  simp only [swap_adjoint,swap_inverse h,true_and]
  funext Z
  cases b <;> simp [reduced,Fin.sum_univ_two,swapGate,reset,erase,add_comm]

end
end LightSheet.LocalReset

/-!
# A compact mode and the sign of its stress integrand

Extend the squared quadratic by zero. Both value and first derivative
vanish at the cuts. Its logarithmic derivative is decreasing inside.
-/
namespace LightSheet.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

def q (v : ℝ) := max 0 (v*(1-v))
def pulse (v : ℝ) := (q v)^2
def rate (v : ℝ) := 2*q v*(1-2*v)

theorem on_interval {v : ℝ} (h : v ∈ Icc (0:ℝ) 1) : q v = v*(1-v) :=
  max_eq_right (mul_nonneg h.1 (sub_nonneg.mpr h.2))

theorem off_interval {v : ℝ} (h : v ∉ Icc (0:ℝ) 1) : q v = 0 := by
  apply max_eq_left
  rw [mem_Icc,not_and_or] at h
  rcases h with h|h <;> linarith [sq_nonneg v,sq_nonneg (v-1)]

theorem support {v : ℝ} (h : v ∉ Icc (0:ℝ) 1) : pulse v = 0 ∧ rate v = 0 := by
  simp [pulse,rate,off_interval h]

theorem positive_square (x : ℝ) : HasDerivAt (fun t : ℝ => (max 0 t)^2) (2*max 0 x) x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · rw [max_eq_left h.le,mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with v hv
    simp [max_eq_left (le_of_lt hv)]
  · simp only [max_self,mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have he (t : ℝ) : t⁻¹ • ((max 0 (0+t))^2 - (max 0 (0:ℝ))^2) = max 0 t := by
      by_cases ht : t ≤ 0
      · simp [max_eq_left ht]
      · have hp := lt_of_not_ge ht
        simp [max_eq_right hp.le, sq,hp.ne']
    simp_rw [he]
    simpa using (continuous_const.max continuous_id : Continuous (fun t : ℝ => max 0 t)).continuousWithinAt
      (x := 0) (s := {(0:ℝ)}ᶜ) |>.tendsto
  · rw [max_eq_right h.le]
    have hd : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
      simpa using! (hasDerivAt_id' x).pow 2
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with v hv
    rw [max_eq_right (le_of_lt hv)]

theorem pulse_rate (v : ℝ) : HasDerivAt pulse (rate v) v := by
  have ht : HasDerivAt (fun x => x*(1-x)) (1-2*v) v := by
    apply ((hasDerivAt_id' v).mul ((hasDerivAt_id' v).const_sub 1)).congr_deriv
    ring
  exact (positive_square _).comp v ht

theorem pulse_cont : Continuous pulse := continuous_iff_continuousAt.mpr
  fun v => (pulse_rate v).continuousAt

theorem rate_cont : Continuous rate := by unfold rate q; fun_prop

theorem rate_bound (v : ℝ) : ‖rate v‖ ≤ 2 := by
  by_cases h : v ∈ Icc (0:ℝ) 1
  · rw [rate,on_interval h,Real.norm_eq_abs,abs_mul]
    have ha : 0 ≤ v*(1-v) := mul_nonneg h.1 (sub_nonneg.mpr h.2)
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*(v*(1-v)))]
    have hb : |1-2*v| ≤ 1 := abs_le.mpr (by constructor <;> linarith [h.1,h.2])
    nlinarith [h.2,sq_nonneg v]
  · simp [(support h).2]

def mass := ∫ v in (0:ℝ)..1, pulse v ^ 2

theorem mass_pos : 0 < mass := by
  apply intervalIntegral.integral_pos zero_lt_one
  · exact (pulse_cont.pow 2).continuousOn
  · exact fun v _ => sq_nonneg _
  · exact ⟨1/2,by norm_num,by norm_num [pulse,q]⟩

def wedge (v w : ℝ) := pulse v * rate w - rate v * pulse w

def quotient (v w : ℝ) := 2*v*(1-v)*w*(1-w)*(v*w + (1-v)*(1-w))

theorem factor {v w : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) :
    wedge v w = (v-w)*quotient v w := by
  rw [wedge,pulse,pulse,rate,rate,on_interval hv,on_interval hw,quotient]
  ring

theorem quotient_bounds {v w : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) :
    quotient v w ∈ Icc (0:ℝ) 2 := by
  have ha := hv.1
  have hb := hw.1
  have hc := sub_nonneg.mpr hv.2
  have hd := sub_nonneg.mpr hw.2
  have he : v*w+(1-v)*(1-w) ≤ 1 := by nlinarith [mul_nonneg ha hd,mul_nonneg hb hc]
  unfold quotient
  constructor
  · positivity
  · apply (mul_le_of_le_one_right (by positivity) he).trans
    apply (mul_le_of_le_one_right (by positivity) (by linarith : 1-w ≤ 1)).trans
    apply (mul_le_of_le_one_right (by positivity) hw.2).trans
    nlinarith [hv.2,sq_nonneg v]

end
end LightSheet.LocalReset

/-!
# A logarithmic coordinate on a finite null interval

The affine coordinate is x. Both v and x range over the unit interval.
R sets the range in boost time. A null energy density transforms with
two inverse Jacobians and the area integral absorbs one of them.
-/
namespace LightSheet.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

def span (R : ℝ) := 1 - exp (-R)
def x (R v : ℝ) := (1 - exp (-R*v)) / span R
def J (R v : ℝ) := R * exp (-R*v) / span R
def chart (R s : ℝ) := -log (1-span R*s) / R

variable {R s v : ℝ}

theorem span_pos (h : 0 < R) : 0 < span R :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr h))

theorem positive (h : 0 < R) (v : ℝ) : 0 < J R v :=
  div_pos (mul_pos h (exp_pos _)) (span_pos h)

theorem ends (h : 0 < R) : x R 0 = 0 ∧ x R 1 = 1 := by
  exact ⟨by simp [x],by rw [x,mul_one]; exact div_self (span_pos h).ne'⟩

theorem x_rate (R v : ℝ) : HasDerivAt (x R) (J R v) v := by
  apply (((((hasDerivAt_id' v).const_mul (-R)).exp).const_sub 1).div_const (span R)).congr_deriv
  rw [J]
  ring

theorem chart_x (h : 0 < R) (v : ℝ) : chart R (x R v) = v := by
  rw [chart,x,mul_div_cancel₀ _ (span_pos h).ne',sub_sub_cancel,log_exp]
  field_simp

theorem chart_arg (h : 0 < R) (hs : s ∈ Icc (0:ℝ) 1) :
    exp (-R) ≤ 1-span R*s ∧ 1-span R*s ≤ 1 := by
  have ha := mul_le_of_le_one_right (span_pos h).le hs.2
  have hb := mul_nonneg (span_pos h).le hs.1
  unfold span at *
  constructor <;> linarith

theorem chart_maps (h : 0 < R) (hs : s ∈ Icc (0:ℝ) 1) :
    chart R s ∈ Icc (0:ℝ) 1 := by
  obtain ⟨ha,hb⟩ := chart_arg h hs
  have hp := (exp_pos _).trans_le ha
  rw [chart]
  exact ⟨div_nonneg (neg_nonneg.mpr (log_nonpos hp.le hb)) h.le,
    (div_le_one h).mpr (by linarith [log_le_log (exp_pos _) ha,log_exp (-R)])⟩

theorem x_chart (h : 0 < R) (hs : s ∈ Icc (0:ℝ) 1) : x R (chart R s) = s := by
  have hp := (exp_pos _).trans_le (chart_arg h hs).1
  rw [x,chart,neg_mul, mul_div_cancel₀ _ h.ne',neg_neg,exp_log hp,sub_sub_cancel,
    mul_div_cancel_left₀ _ (span_pos h).ne']

theorem chart_rate (h : 0 < R) (hs : s ∈ Icc (0:ℝ) 1) :
    HasDerivAt (chart R) (J R (chart R s))⁻¹ s := by
  have hp := (exp_pos _).trans_le (chart_arg h hs).1
  apply (((((hasDerivAt_id' s).const_mul (span R)).const_sub 1).log hp.ne').neg.div_const R).congr_deriv
  rw [J,chart,neg_mul,mul_div_cancel₀ _ h.ne',neg_neg,exp_log hp,inv_div,div_eq_mul_inv (span R),mul_inv_rev]
  ring

theorem weight (h : 0 < R) (v : ℝ) :
    (1-x R v) / J R v ≤ 1/R := by
  have ha := span_pos h
  rw [div_le_div_iff₀ (positive h v) h,x,J]
  field_simp
  unfold span
  nlinarith [mul_pos h (exp_pos (-R))]

end
end LightSheet.LocalReset

/-!
# The encoding and measurement share a single local mode

Normalize the smearing in the affine coordinate, with zero extension
outside the interval. The click effect is a noisy occupation test
with dark count and miss probabilities both 1/4. No postselection.
-/
namespace LightSheet.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open Fano

def envelope (R s : ℝ) := pulse (chart R s) / √(mass * J R (chart R s))
def localMode (R : ℝ) := (Icc (0:ℝ) 1).indicator (envelope R)

theorem confined (R : ℝ) : tsupport (localMode R) ⊆ Icc (0:ℝ) 1 :=
  closure_minimal support_indicator_subset isClosed_Icc

theorem normalized {R : ℝ} (hr : 0 < R) :
    ∫ s in (0:ℝ)..1, (localMode R s)^2 = 1 := by
  have hc : Continuous (fun v => pulse v ^ 2 / mass) :=
    (pulse_cont.pow 2).div_const _
  have J_cont_aux (R : ℝ) : Continuous (J R) := by unfold J; fun_prop
  have he := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1)
    (fun s hs => chart_rate hr (show s ∈ Icc (0:ℝ) 1 by
      rwa [uIcc_of_le zero_le_one] at hs)) (g := fun v => pulse v ^ 2 / mass)
    (f' := fun s => (J R (chart R s))⁻¹)
    (by
      rw [uIcc_of_le zero_le_one]
      have h : ContinuousOn (chart R) (Icc (0:ℝ) 1) :=
        fun s hs => (chart_rate hr hs).continuousAt.continuousWithinAt
      exact ((J_cont_aux R).comp_continuousOn h).inv₀ (fun s _ => (positive hr _).ne')) hc
  have h₀ := chart_x hr 0
  have h₁ := chart_x hr 1
  rw [(ends hr).1] at h₀
  rw [(ends hr).2] at h₁
  rw [h₀,h₁,intervalIntegral.integral_div,show (∫ v in (0:ℝ)..1, pulse v ^ 2) = mass from rfl,
    div_self mass_pos.ne'] at he
  refine Eq.trans (intervalIntegral.integral_congr ?_) he
  rw [uIcc_of_le zero_le_one]
  intro s hs
  have hp := positive hr (chart R s)
  have hm := mass_pos
  dsimp only [Function.comp_apply]
  rw [localMode,indicator_of_mem hs,envelope,div_pow,sq_sqrt (by positivity)]
  field_simp

def click (b : Bool) : ℝ := if b then 3/4 else 1/4
def response (b y : Bool) := if y then click b else 1-click b

theorem effect {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {a : A}
    (h : Mode a) (b : Bool) :
    reset a b ((1/4:ℂ) • (1:A) + (1/2:ℂ) • (star a*a)) = (click b : ℂ) • (1:A) := by
  have he : ∀ X Y : A, ∀ r t : ℂ,
      reset a b (r • X + t • Y) = r • reset a b X + t • reset a b Y := by
    intro X Y r t
    cases b <;> simp [reset,erase,mul_add,add_mul,smul_add] <;> abel
  rw [he,h.unital,h.bit]
  cases b <;> norm_num [click]
  module

theorem channel : (∀ b y, 0 ≤ response b y) ∧ (∀ b, ∑ y, response b y = 1) := by
  constructor
  · intro b y
    cases b <;> cases y <;> norm_num [response,click]
  · intro b
    simp [response]

def errorRate := error (uniform Bool) response id
def info := information (uniform Bool) response
def advantage := log 2 - binEntropy (1/4)

theorem noise : errorRate = 1/4 := by
  norm_num [errorRate,error,uniform,response,click,Finset.sum_erase_eq_sub]

theorem readout : 0 < advantage ∧ advantage ≤ info := by
  have h : (1/4:ℝ) ≠ 2⁻¹ := by norm_num
  have ht := fano (by simp : 2 ≤ Fintype.card Bool) channel.1 channel.2 id
  change log (Fintype.card Bool) - binEntropy errorRate - errorRate *
    log ((Fintype.card Bool : ℝ)-1) ≤ info at ht
  rw [noise] at ht
  refine ⟨sub_pos.mpr (binEntropy_lt_log_two.mpr h),?_⟩
  norm_num [advantage] at ht ⊢
  exact ht

end
end LightSheet.LocalReset
