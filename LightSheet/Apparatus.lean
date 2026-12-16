import Mathlib

/-!
# Area cost of the gravitating auxiliary modes

This module starts from the spectral expression for the weighted stress
derived in the paper. The frequency variable can have any probability law.
The bound applies to a single fermionic swap and to an arbitrary finite
sequence. It needs no regulator limit for the entropy of a field.
-/

namespace LightSheet.Apparatus

noncomputable section
open Real MeasureTheory Set

/-- Log odds of a vacancy at occupation probability t. -/
def odds (t : ℝ) := log (1-t) - log t

/-- Spectral contribution when a packet of mean occupation q is refilled
with occupation r. The original occupation at this frequency is t. -/
def density (r q t : ℝ) := (r+q-2*t) * odds t

def stepCost (r q : ℝ) := (r-q) * odds q

private theorem log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log y - log x ≤ x⁻¹ * (y-x) := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne', div_eq_mul_inv] at h
  rw [mul_sub, inv_mul_cancel₀ hx.ne', mul_comm x⁻¹ y]
  exact h

/-- The cost at one step dominates the entropy decrease of the signal. -/
theorem entropy_step {r q : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1) :
    binEntropy r - binEntropy q ≤ stepCost r q := by
  have h₀ := mul_le_mul_of_nonneg_left (log_tangent hr.1 hq.1) hr.1.le
  have h₁ := mul_le_mul_of_nonneg_left
    (log_tangent (sub_pos.mpr hr.2) (sub_pos.mpr hq.2)) (sub_pos.mpr hr.2).le
  rw [← mul_assoc, mul_inv_cancel₀ hr.1.ne'] at h₀
  rw [← mul_assoc, mul_inv_cancel₀ (sub_pos.mpr hr.2).ne'] at h₁
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, stepCost, odds]
  linarith only [h₀, h₁]

def slope (r q : ℝ) :=
  -(r+q)*q⁻¹ + (2-r-q)*(1-q)⁻¹ - 2 * odds q

/-- A supporting line at the packet's mean, prior to integration. -/
theorem support {r q t : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    stepCost r q + slope r q * (t-q) ≤ density r q t := by
  have h₀ := mul_le_mul_of_nonneg_left (log_tangent hq.1 ht.1) (add_pos hr.1 hq.1).le
  have h₁ := mul_le_mul_of_nonneg_left
    (log_tangent (sub_pos.mpr hq.2) (sub_pos.mpr ht.2))
    (show 0 ≤ 2-r-q by linarith [hr.2, hq.2])
  have h₂ := entropy_step ht hq
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, stepCost, odds] at h₂
  unfold stepCost slope density odds
  linarith only [h₀, h₁, h₂]

/-- The sharp lower bound for one packet. The paper computes the optical
contribution as the integral on the right in logarithmic coordinates. -/
theorem packet_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {t : Ω → ℝ} {r q : ℝ}
    (hr : r ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (ht : ∀ᵐ k ∂μ, t k ∈ Ioo (0:ℝ) 1)
    (hi : Integrable t μ) (hm : ∫ k, t k ∂μ = q)
    (hc : Integrable (fun k => density r q (t k)) μ) :
    stepCost r q ≤ ∫ k, density r q (t k) ∂μ := by
  have hd : Integrable (fun k => t k - q) μ := hi.sub (integrable_const q)
  have hl : Integrable (fun k => stepCost r q + slope r q * (t k - q)) μ :=
    (integrable_const _).add (hd.const_mul _)
  have hle := integral_mono_ae hl hc (ht.mono fun _ h => support hr hq h)
  rw [integral_add (integrable_const _) (hd.const_mul _), integral_const_mul,
      integral_sub hi (integrable_const _), hm] at hle
  simpa [integral_const] using hle

/-- Sum the step inequalities, with the option to use a noisy pointer.
The last occupation is q n and the probability of a wrong report is e. -/
theorem staged_bound (n : ℕ) (q cost : ℕ → ℝ) (e : ℝ)
    (hstart : q 0 = 2⁻¹)
    (hq : ∀ i ≤ n, q i ∈ Ioo (0:ℝ) 1)
    (hstep : ∀ i < n, stepCost (q i) (q (i+1)) ≤ cost i)
    (hread : q n ≤ e) (he : e ≤ 2⁻¹) :
    log 2 - binEntropy e ≤ ∑ i ∈ Finset.range n, cost i := by
  have hm := binEntropy_strictMonoOn.monotoneOn
    (show q n ∈ Icc (0:ℝ) (2⁻¹) from ⟨(hq n le_rfl).1.le, hread.trans he⟩)
    (show e ∈ Icc (0:ℝ) (2⁻¹) from ⟨(hq n le_rfl).1.le.trans hread, he⟩) hread
  have ha : ∑ i ∈ Finset.range n, (binEntropy (q i) - binEntropy (q (i+1))) ≤
      ∑ i ∈ Finset.range n, cost i := by
    apply Finset.sum_le_sum
    intro i hi
    have h := Finset.mem_range.mp hi
    exact (entropy_step (hq i h.le) (hq (i+1) h)).trans (hstep i h)
  rw [Finset.sum_range_sub' (fun i => binEntropy (q i)), hstart, binEntropy_two_inv] at ha
  exact (sub_le_sub_left hm _).trans ha

/-- Full lower bound from the packet laws, pointer transmissivity and
nonnegative contribution of the real signal and pointer. -/
theorem apparatus_bound (n : ℕ) (q : ℕ → ℝ) (μ : ℕ → Measure ℝ) (t : ℝ → ℝ)
    (w B : ℝ) (hb : 0 ≤ B) (hw : w ∈ Icc (0:ℝ) 1)
    (hstart : q 0 = 2⁻¹) (hq : ∀ i ≤ n, q i ∈ Ioo (0:ℝ) 1) (hn : q n ≤ 2⁻¹)
    (hp : ∀ i < n, IsProbabilityMeasure (μ i))
    (ht : ∀ i < n, ∀ᵐ k ∂μ i, t k ∈ Ioo (0:ℝ) 1)
    (hi : ∀ i < n, Integrable t (μ i))
    (hm : ∀ i < n, ∫ k, t k ∂μ i = q (i+1))
    (hc : ∀ i < n, Integrable (fun k => density (q i) (q (i+1)) (t k)) (μ i)) :
    log 2 - binEntropy ((1-w)/2 + w*q n) ≤
      B + ∑ i ∈ Finset.range n, ∫ k, density (q i) (q (i+1)) (t k) ∂μ i := by
  let cost := fun i => ∫ k, density (q i) (q (i+1)) (t k) ∂μ i
  have hs : ∀ i < n, stepCost (q i) (q (i+1)) ≤ cost i := by
    intro i h
    let _ := hp i h
    exact packet_bound (hq i h.le) (hq (i+1) h) (ht i h) (hi i h) (hm i h) (hc i h)
  refine le_trans (staged_bound n q cost ((1-w)/2 + w*q n) hstart hq hs ?_ ?_) (le_add_of_nonneg_left hb)
  · have h := mul_nonneg (sub_nonneg.mpr hw.2) (sub_nonneg.mpr hn)
    rw [← one_div] at h
    linarith only [h]
  · have h := mul_le_mul_of_nonneg_left hn hw.1
    rw [← one_div] at h ⊢
    linarith only [h]

/-- For a uniform grid of occupations the excess over the entropy drop
is at most one mesh width times the final log odds. -/
theorem mesh_bound (n : ℕ) (q : ℕ → ℝ) (δ : ℝ)
    (hstart : q 0 = 2⁻¹) (hq : ∀ i ≤ n, q i ∈ Ioo (0:ℝ) 1)
    (hstep : ∀ i < n, q i - q (i+1) = δ) :
    ∑ i ∈ Finset.range n, stepCost (q i) (q (i+1)) ≤
      log 2 - binEntropy (q n) + δ * odds (q n) := by
  let F (i : ℕ) := binEntropy (q i) - δ * odds (q i)
  have hu : ∑ i ∈ Finset.range n, stepCost (q i) (q (i+1)) ≤
      ∑ i ∈ Finset.range n, (F i - F (i+1)) := by
    apply Finset.sum_le_sum
    intro i hi
    have h := Finset.mem_range.mp hi
    have back := entropy_step (hq (i+1) h) (hq i h.le)
    unfold stepCost at back
    dsimp only [F, stepCost]
    rw [← hstep i h]
    linarith only [back]
  rw [Finset.sum_range_sub' F] at hu
  have hmid : odds (2⁻¹) = 0 := by
    unfold odds
    rw [show (1:ℝ) - 2⁻¹ = 2⁻¹ by norm_num, sub_self]
  simp only [F, hstart, binEntropy_two_inv, hmid, mul_zero, sub_zero] at hu
  linarith only [hu]

/-- One swap at error 1/4 costs at least log(3)/4 nats. -/
theorem quarter_cost : stepCost (1/2) (1/4) = log 3 / 4 := by
  unfold stepCost odds
  rw [← log_div (by norm_num : (1:ℝ)-1/4 ≠ 0) (by norm_num : (1:ℝ)/4 ≠ 0)]
  norm_num
  ring

end
end LightSheet.Apparatus
