import LightSheet.Entropy

/-! # Variational formula and nonnegativity of quantum relative entropy -/

namespace LightSheet.Variational

open Matrix Real Shannon MeasureTheory Set
open scoped Kronecker ComplexOrder

noncomputable section

private def denom (p q t : ℝ) := (1 - t) * p + t * q

def kernel (w p q t : ℝ) := w * (p - q) / denom p q t

private theorem denom_pos {p q t : ℝ} (hp : 0 < p) (hq : 0 < q) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < denom p q t := by
  unfold denom
  rcases ht.1.eq_or_lt with h|h
  · simp [← h, hp]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hp.le) (mul_pos h hq)

theorem kernel_integral {w p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : w ≠ 0 → p ≠ 0 ∧ q ≠ 0) :
    IntervalIntegrable (kernel w p q) volume 0 1 ∧
    (∫ t in (0 : ℝ)..1, kernel w p q t) = w * (log p - log q) := by
  by_cases hw : w = 0
  · have z : kernel w p q = fun _ => 0 := by ext; simp [kernel, hw]
    rw [z, hw]
    simp
  have hpos : ∀ t ∈ uIcc (0 : ℝ) 1, 0 < denom p q t := by
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => denom_pos (lt_of_le_of_ne hp (h hw).1.symm)
      (lt_of_le_of_ne hq (h hw).2.symm) ht
  have hi : IntervalIntegrable (kernel w p q) volume 0 1 :=
    ContinuousOn.intervalIntegrable (continuousOn_const.div
      (by unfold denom; fun_prop) (fun t ht => (hpos t ht).ne'))
  refine ⟨hi, ?_⟩
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => -w * log (denom p q s)) (kernel w p q t) t := by
    intro t ht
    have d : HasDerivAt (denom p q) (q - p) t := by
      convert! (((hasDerivAt_id' t).const_sub 1).mul_const p).add
        ((hasDerivAt_id' t).mul_const q) using 1
      ring
    convert! ((d.log (hpos t ht).ne').const_mul (-w)) using 1
    unfold kernel
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [denom]
  ring

private def score (p q t : ℝ) (u z : ℂ) :=
  2 * p * (z * star u).re - p * Complex.normSq u - denom p q t * Complex.normSq z

private theorem best_score {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : t ∈ Ioo (0 : ℝ) 1)
    (u z : ℂ) :
    score p q t u z ≤ t * kernel (p * Complex.normSq u) p q t ∧
    score p q t u ((↑(p / denom p q t) : ℂ) * u) =
      t * kernel (p * Complex.normSq u) p q t := by
  by_cases h : 0 < denom p q t
  · have key (x : ℂ) :
        score p q t u x * denom p q t +
          Complex.normSq ((denom p q t : ℂ) * x - (p : ℂ) * u) =
          t * (p * Complex.normSq u * (p - q)) := by
      simp only [score, Complex.normSq_apply, Complex.star_def, Complex.mul_re,
        Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, denom]
      ring
    unfold kernel
    rw [← mul_div_assoc, le_div_iff₀ h, eq_div_iff h.ne']
    constructor
    · rw [← key z]
      exact le_add_of_nonneg_right (Complex.normSq_nonneg _)
    · have hz : (denom p q t : ℂ) * ((↑(p / denom p q t) : ℂ) * u) = (p : ℂ) * u := by
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ h.ne']
      simpa only [hz, sub_self, map_zero, add_zero] using key ((↑(p / denom p q t) : ℂ) * u)
  · have ha := mul_nonneg (sub_nonneg.mpr ht.2.le) hp
    have hb := mul_nonneg ht.1.le hq
    unfold denom at h
    have hp0 : p = 0 := by
      by_contra hn
      exact h (add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr ht.2) (lt_of_le_of_ne hp (Ne.symm hn))) hb)
    have hq0 : q = 0 := by
      by_contra hn
      exact h (add_pos_of_nonneg_of_pos ha (mul_pos ht.1 (lt_of_le_of_ne hq (Ne.symm hn))))
    simp [score, kernel, denom, hp0, hq0]

variable {N A B C : Type*} [Fintype N] [DecidableEq N] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

def diagR (p : N → ℝ) : Matrix N N ℂ := diagonal (fun i => (p i : ℂ))

def rot (U V X : Matrix N N ℂ) := Uᴴ * X * V

private theorem trace_pair (U V X Y : Matrix N N ℂ) (hv : V * Vᴴ = 1) (p : N → ℝ) :
    ((U * diagR p * Uᴴ * (X * Yᴴ)).trace).re =
      ∑ i, ∑ j, p i * (rot U V X i j * star (rot U V Y i j)).re := by
  have eq : (U * diagR p * Uᴴ * (X * Yᴴ)).trace =
      (diagR p * (rot U V X * (rot U V Y)ᴴ)).trace := by
    simp only [rot, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [mul_assoc U (diagR p), mul_assoc U, trace_mul_comm U]
    simp only [mul_assoc, ← mul_assoc V Vᴴ, hv, one_mul]
  rw [eq, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, diagR, diagonal_mul]
  simp only [Matrix.mul_apply, conjTranspose_apply,
    Complex.re_ofReal_mul, Complex.re_sum, Finset.mul_sum]

/-- A quadratic function of the test matrix X. With σ = I ⊗ ρB, its maximum
divided by t integrates to the negative conditional entropy in natural units. -/
def quadraticTest (ρ σ : Matrix N N ℂ) (t : ℝ) (X : Matrix N N ℂ) :=
  2 * (ρ * X).trace.re - ρ.trace.re -
    ((1 - t) * (ρ * (X * Xᴴ)).trace.re + t * (σ * (Xᴴ * X)).trace.re)

private theorem test_eq (U V X : Matrix N N ℂ) (hu : U * Uᴴ = 1) (hv : V * Vᴴ = 1)
    (p q : N → ℝ) (t : ℝ) :
    quadraticTest (U * diagR p * Uᴴ) (V * diagR q * Vᴴ) t X =
      ∑ i, ∑ j, score (p i) (q j) t (rot U V 1 i j) (rot U V X i j) := by
  have a := trace_pair U V X 1 hv p
  have b := trace_pair U V 1 1 hv p
  have c := trace_pair U V X X hv p
  have d := trace_pair V U Xᴴ Xᴴ hu q
  have flip : rot V U Xᴴ = (rot U V X)ᴴ := by simp [rot, Matrix.mul_assoc]
  rw [flip, conjTranspose_conjTranspose, Finset.sum_comm] at d
  simp only [conjTranspose_one, Matrix.mul_one] at a b
  unfold quadraticTest
  rw [a, b, c, d]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [score, denom, conjTranspose_apply, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_conj]
  ring

def rate (p q : N → ℝ) (W : Matrix N N ℂ) (t : ℝ) :=
  ∑ i, ∑ j, kernel (p i * Complex.normSq (W i j)) (p i) (q j) t

theorem test_max (U V : Matrix N N ℂ) (hu : U * Uᴴ = 1) (hu' : Uᴴ * U = 1)
    (hv : V * Vᴴ = 1) (hv' : Vᴴ * V = 1) (p q : N → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    IsGreatest (Set.range (quadraticTest (U * diagR p * Uᴴ) (V * diagR q * Vᴴ) t))
      (t * rate p q (rot U V 1) t) := by
  unfold rate
  simp only [Finset.mul_sum]
  constructor
  · let Z : Matrix N N ℂ := Matrix.of fun i j =>
      (↑(p i / denom (p i) (q j) t) : ℂ) * rot U V 1 i j
    refine ⟨U * Z * Vᴴ, ?_⟩
    have inv : rot U V (U * Z * Vᴴ) = Z := by
      unfold rot
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu', Matrix.one_mul,
        Matrix.mul_assoc, hv', Matrix.mul_one]
    rw [test_eq U V _ hu hv, inv]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      (best_score (hp i) (hq j) ht (rot U V 1 i j) 0).2
  · rintro _ ⟨X, rfl⟩
    rw [test_eq U V _ hu hv]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      (best_score (hp i) (hq j) ht _ _).1

theorem trace_weights (U V : Matrix N N ℂ) (hv : V * Vᴴ = 1) (hv' : Vᴴ * V = 1)
    (p g : N → ℝ) :
    ((U * diagR p * Uᴴ * (V * diagR g * Vᴴ)).trace).re =
      ∑ i, ∑ j, p i * Complex.normSq (rot U V 1 i j) * g j := by
  have h := trace_pair U V (V * diagR g * Vᴴ) 1 hv p
  have e : rot U V (V * diagR g * Vᴴ) = rot U V 1 * diagR g := by
    simp only [rot, Matrix.mul_one, Matrix.mul_assoc, hv']
  rw [e, conjTranspose_one, Matrix.mul_one] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [diagR, Matrix.mul_diagonal, mul_right_comm, Complex.star_def, Complex.mul_conj,
    ← Complex.ofReal_mul, Complex.ofReal_re, mul_assoc]

theorem diag_trace (U : Matrix N N ℂ) (hu : Uᴴ * U = 1) (p g : N → ℝ) :
    (U * diagR p * Uᴴ * (U * diagR g * Uᴴ)).trace.re = ∑ i, p i * g i := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ Uᴴ U, hu, Matrix.mul_one,
    trace_mul_cycle, ← Matrix.mul_assoc Uᴴ U, hu, Matrix.one_mul]
  simp only [diagR, Matrix.trace, Complex.re_sum, diag_apply, diagonal_mul, diagonal_apply_eq,
    ← Complex.ofReal_mul, Complex.ofReal_re]

theorem row_weights (U V : Matrix N N ℂ) (hu : Uᴴ * U = 1) (hv : V * Vᴴ = 1)
    (p : N → ℝ) :
    ∑ i, ∑ j, p i * Complex.normSq (rot U V 1 i j) * log (p i) = ∑ i, p i * log (p i) := by
  have e : rot U V 1 * (rot U V 1)ᴴ = 1 := by
    simp only [rot, Matrix.mul_one, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc V Vᴴ, hv, Matrix.one_mul, hu]
  refine Finset.sum_congr rfl fun i _ => ?_
  have r := congrArg (fun M : Matrix N N ℂ => (M i i).re) e
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def, Complex.mul_conj,
    Complex.re_sum, Complex.ofReal_re, one_apply_eq, Complex.one_re] at r
  rw [← Finset.sum_mul, ← Finset.mul_sum, r, mul_one]

theorem sum_int {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ)
    (h : ∀ i, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun t => ∑ i, f i t) volume 0 1 := by
  simpa only [← Finset.sum_apply] using IntervalIntegrable.sum Finset.univ (fun i _ => h i)

end
end LightSheet.Variational

/-!
# Quantum relative entropy at arbitrary rank

A state is supported on another if every positive test impossible on
the latter is impossible on the former. Use this criterion directly,
so that the finite value of `Real.log 0` never substitutes for infinity.
-/

namespace LightSheet.RelativeEntropy

open Matrix Real MeasureTheory Variational
open scoped ComplexOrder
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n] {ρ σ : Matrix n n ℂ}

omit [DecidableEq n] in
/-- Support inclusion, expressed by the positive tests with zero expectation. -/
def Supported (ρ σ : Matrix n n ℂ) : Prop :=
  ∀ E : Matrix n n ℂ, E.PosSemidef → (σ * E).trace.re = 0 → (ρ * E).trace.re = 0

open scoped Classical in
/-- Umegaki relative entropy in nats, with the extended value at a support failure. -/
def relativeEntropy (ρ σ : Matrix n n ℂ) : EReal :=
  if Supported ρ σ then ↑(ρ * (cfc log ρ - cfc log σ)).trace.re else ⊤

theorem of_support (hs : Supported ρ σ) :
    relativeEntropy ρ σ = ↑(ρ * (cfc log ρ - cfc log σ)).trace.re := by
  classical
  exact if_pos hs

theorem top_iff : relativeEntropy ρ σ = ⊤ ↔ ¬Supported ρ σ := by
  classical
  simp [relativeEntropy, EReal.coe_ne_top]

theorem self (ρ : Matrix n n ℂ) : relativeEntropy ρ ρ = 0 := by
  rw [of_support (ρ := ρ) (σ := ρ) (fun _ _ h => h)]
  simp

open scoped MatrixOrder in
private theorem zero_reading (hρ : ρ.PosSemidef) {E : Matrix n n ℂ} (he : E.PosSemidef)
    (hz : (ρ * E).trace.re = 0) : ρ * E = 0 := by
  let A := CFC.sqrt ρ
  let B := CFC.sqrt E
  have ha : Aᴴ = A := (CFC.sqrt_nonneg ρ).posSemidef.isHermitian
  have hb : Bᴴ = B := (CFC.sqrt_nonneg E).posSemidef.isHermitian
  have ea : A * A = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  have eb : B * B = E := CFC.sqrt_mul_sqrt_self E he.nonneg
  have ht : (ρ * E).trace = 0 :=
    Complex.ext hz (Capacity.trace_mul_posSemidef_nonneg ρ E hρ he).2
  have h : A * B = 0 := by
    apply conjTranspose_mul_self_eq_zero.mp
    apply (posSemidef_conjTranspose_mul_self _).trace_eq_zero_iff.mp
    rw [conjTranspose_mul, ha, hb, ← Matrix.mul_assoc, Matrix.mul_assoc B A A, ea,
      trace_mul_cycle, eb, trace_mul_comm, ht]
  rw [← ea, ← eb, ← Matrix.mul_assoc, Matrix.mul_assoc A A B, h, Matrix.mul_zero, Matrix.zero_mul]

/-- The positive-test definition is exactly inclusion of kernels in
the reverse direction. In particular, a single vector in the kernel
of the reference but outside the other kernel forces infinity. -/
theorem supported_iff_kernel (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    Supported ρ σ ↔ ∀ v : n → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0 := by
  constructor
  · intro hs v hv
    have h := posSemidef_vecMulVec_self_star v
    have e := zero_reading hρ h (hs _ h (by rw [mul_vecMulVec, hv, zero_vecMulVec]; simp))
    rw [mul_vecMulVec, vecMulVec_eq_zero, star_eq_zero] at e
    exact e.elim id fun h0 => by simp [h0]
  · intro hk E he hz
    have e := zero_reading hσ he hz
    have h : ρ * E = 0 := by
      ext i j
      have hcol : σ *ᵥ (fun k => E k j) = 0 := funext fun k => congrArg (fun X => X k j) e
      exact congrFun (hk _ hcol) i
    simp [h]

theorem infinite_iff (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    relativeEntropy ρ σ = ⊤ ↔ ∃ v : n → ℂ, σ *ᵥ v = 0 ∧ ρ *ᵥ v ≠ 0 := by
  rw [top_iff, supported_iff_kernel hρ hσ]
  push Not
  rfl

private theorem spectral (h : ρ.PosSemidef) :
    ∃ U : Matrix n n ℂ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      ρ = U * Variational.diagR h.isHermitian.eigenvalues * Uᴴ ∧
      cfc log ρ = U * Variational.diagR (log ∘ h.isHermitian.eigenvalues) * Uᴴ := by
  let u := h.isHermitian.eigenvectorUnitary
  refine ⟨u, Unitary.coe_mul_star_self u, Unitary.coe_star_mul_self u,
    h.isHermitian.spectral_theorem, ?_⟩
  rw [h.isHermitian.cfc_eq]
  rfl

/-- A nonzero weight in the overlap of the spectral bases only
contributes where both logarithms are finite. -/
private theorem support_cell (hs : Supported ρ σ) (U V : Matrix n n ℂ)
    (hv : V * Vᴴ = 1) (hv' : Vᴴ * V = 1) (p q : n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (er : ρ = U * Variational.diagR p * Uᴴ)
    (es : σ = V * Variational.diagR q * Vᴴ) (i j : n)
    (hw : p i * Complex.normSq (Variational.rot U V 1 i j) ≠ 0) :
    p i ≠ 0 ∧ q j ≠ 0 := by
  refine ⟨left_ne_zero_of_mul hw, ?_⟩
  intro hz
  let g := fun l : n => if l = j then (1 : ℝ) else 0
  let E := V * Variational.diagR g * Vᴴ
  have he : E.PosSemidef := by
    apply PosSemidef.mul_mul_conjTranspose_same
    apply PosSemidef.diagonal
    intro l
    exact Complex.nonneg_iff.mpr ⟨show 0 ≤ g l by unfold g; split <;> norm_num, rfl⟩
  have hez : (σ * E).trace.re = 0 := by
    unfold E
    rw [es, Variational.diag_trace V hv']
    simp [g, mul_ite, hz]
  have ht := hs E he hez
  unfold E at ht
  rw [er, Variational.trace_weights U V hv hv' p g] at ht
  simp [g, mul_ite] at ht
  exact hw ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
    mul_nonneg (hp k) (Complex.normSq_nonneg _))).mp ht i (Finset.mem_univ i))

/-- The spectral formula, with support checked on each pair of eigenvalues. -/
private theorem expansion (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hs : Supported ρ σ) :
    ∃ (U V : Matrix n n ℂ) (p q : n → ℝ),
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ V * Vᴴ = 1 ∧ Vᴴ * V = 1 ∧
      (∀ i, 0 ≤ p i) ∧ (∀ j, 0 ≤ q j) ∧
      ρ = U * Variational.diagR p * Uᴴ ∧ σ = V * Variational.diagR q * Vᴴ ∧
      (∀ i j, p i * Complex.normSq (Variational.rot U V 1 i j) ≠ 0 →
        p i ≠ 0 ∧ q j ≠ 0) ∧
      (ρ * (cfc log ρ - cfc log σ)).trace.re =
        ∑ i, ∑ j, p i * Complex.normSq (Variational.rot U V 1 i j) *
          (log (p i) - log (q j)) := by
  obtain ⟨U, hu, hu', er, lr⟩ := spectral hρ
  obtain ⟨V, hv, hv', es, ls⟩ := spectral hσ
  refine ⟨U, V, _, _, hu, hu', hv, hv', hρ.eigenvalues_nonneg, hσ.eigenvalues_nonneg,
    er, es, support_cell hs U V hv hv' _ _ hρ.eigenvalues_nonneg er es, ?_⟩
  rw [lr, ls]
  nth_rw 1 [er]
  rw [mul_sub, trace_sub, Complex.sub_re,
    Variational.diag_trace U hu', Variational.trace_weights U V hv hv']
  simp only [Function.comp_apply, mul_sub, Finset.sum_sub_distrib]
  rw [Variational.row_weights U V hu' hv]

/-- Relative entropy is the integral of the same pointwise variational
problem that represents negative conditional entropy. -/
theorem variational (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hs : Supported ρ σ) :
    ∃ f : ℝ → ℝ, IntervalIntegrable f volume 0 1 ∧
      relativeEntropy ρ σ = ↑(∫ t in (0 : ℝ)..1, f t) ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        IsGreatest (Set.range (quadraticTest ρ σ t)) (t * f t) := by
  obtain ⟨U, V, p, q, hu, hu', hv, hv', hp, hq, er, es, hc, he⟩ := expansion hρ hσ hs
  let W := Variational.rot U V 1
  let k := fun i j => Variational.kernel (p i * Complex.normSq (W i j)) (p i) (q j)
  have cell i j := Variational.kernel_integral (hp i) (hq j) (hc i j)
  have hi i := Variational.sum_int (k i) (fun j => (cell i j).1)
  refine ⟨Variational.rate p q W,
    Variational.sum_int (fun i t => ∑ j, k i j t) hi, ?_, ?_⟩
  · rw [of_support hs, he]
    congr 1
    unfold Variational.rate
    rw [intervalIntegral.integral_finsetSum (f := fun i t => ∑ j, k i j t) (fun i _ => hi i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum (f := k i) (fun j _ => (cell i j).1)]
    exact Finset.sum_congr rfl fun j _ => (cell i j).2.symm
  · intro t ht
    rw [er, es]
    exact Variational.test_max U V hu hu' hv hv' p q hp hq ht

private theorem cell_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (z : ℂ)
    (hs : a * Complex.normSq z ≠ 0 → a ≠ 0 ∧ b ≠ 0) :
    (a - b) * Complex.normSq z ≤ a * Complex.normSq z * (log a - log b) ∧
    ((a - b) * Complex.normSq z = a * Complex.normSq z * (log a - log b) →
      (a : ℂ) * z = z * (b : ℂ)) := by
  by_cases hz : z = 0
  · simp [hz]
  by_cases he : a = b
  · simp [he, mul_comm]
  have hw : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  suffices a - b < a * (log a - log b) by
    have h := mul_lt_mul_of_pos_right this hw
    rw [mul_right_comm a] at h
    exact ⟨h.le, fun e => (h.ne e).elim⟩
  rcases ha.eq_or_lt with ha | ha
  · subst a
    simp [lt_of_le_of_ne hb he]
  have hbp : 0 < b := lt_of_le_of_ne hb (hs (mul_pos ha hw).ne').2.symm
  have h := mul_lt_mul_of_pos_left (self_sub_one_lt_mul_log (div_pos ha hbp).le
    (show a / b ≠ 1 by rw [ne_eq, div_eq_iff hbp.ne', one_mul]; exact he)) hbp
  rwa [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hbp.ne', mul_one, log_div ha.ne' hbp.ne'] at h

private theorem mass_difference (U V : Matrix n n ℂ) (hu : U * Uᴴ = 1)
    (hv : V * Vᴴ = 1) (hv' : Vᴴ * V = 1) (p q : n → ℝ)
    (er : ρ = U * Variational.diagR p * Uᴴ)
    (es : σ = V * Variational.diagR q * Vᴴ) :
    (∑ i, ∑ j, (p i - q j) * Complex.normSq (Variational.rot U V 1 i j)) =
      ρ.trace.re - σ.trace.re := by
  have a := Variational.trace_weights U V hv hv' p (fun _ => 1)
  have b := Variational.trace_weights U V hv hv' (fun _ => 1) q
  have h1 : Variational.diagR (fun _ : n => 1) = 1 := by
    simp [Variational.diagR]
  rw [← er, h1, Matrix.mul_one, hv, Matrix.mul_one] at a
  rw [← es, h1, Matrix.mul_one, hu, Matrix.one_mul] at b
  simp only [sub_mul, Finset.sum_sub_distrib, a, b, one_mul, mul_comm]

/-- Klein's inequality with its equality condition, also for matrices
of unequal mass or with a nontrivial kernel. -/
theorem klein (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    ↑(ρ.trace.re - σ.trace.re) ≤ relativeEntropy ρ σ ∧
    (↑(ρ.trace.re - σ.trace.re) = relativeEntropy ρ σ → ρ = σ) := by
  by_cases hs : Supported ρ σ
  · obtain ⟨U, V, p, q, hu, _, hv, hv', hp, hq, er, es, hc, he⟩ := expansion hρ hσ hs
    have b i j := cell_bound (hp i) (hq j) _ (hc i j)
    have row i := Finset.sum_le_sum (s := Finset.univ) (fun j _ => (b i j).1)
    rw [of_support hs, he, ← mass_difference U V hu hv hv' p q er es,
      EReal.coe_le_coe_iff, EReal.coe_eq_coe_iff]
    refine ⟨Finset.sum_le_sum (fun i _ => row i), ?_⟩
    intro heq
    have hr := (Finset.sum_eq_sum_iff_of_le (fun i _ => row i)).mp heq
    let W := Variational.rot U V 1
    have hw : Variational.diagR p * W = W * Variational.diagR q := by
      ext i j
      rw [Variational.diagR, Variational.diagR, diagonal_mul, mul_diagonal]
      exact (b i j).2 ((Finset.sum_eq_sum_iff_of_le (fun l _ => (b i l).1)).mp
        (hr i (Finset.mem_univ i)) j (Finset.mem_univ j))
    have hh := congrArg (fun Z : Matrix n n ℂ => U * Z * Vᴴ) hw
    simp only [W, Variational.rot, Matrix.mul_one, ← Matrix.mul_assoc, hu, Matrix.one_mul] at hh
    rw [Matrix.mul_assoc _ V Vᴴ, hv, Matrix.mul_one] at hh
    exact er.trans (hh.trans es.symm)
  · rw [top_iff.mpr hs]
    exact ⟨le_top, fun h => (EReal.coe_ne_top _ h).elim⟩

theorem nonneg (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (ha : ρ.trace = 1) (hb : σ.trace = 1) :
    0 ≤ relativeEntropy ρ σ := by
  simpa [ha, hb] using (klein hρ hσ).1

theorem eq_zero_iff (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (ha : ρ.trace = 1) (hb : σ.trace = 1) :
    relativeEntropy ρ σ = 0 ↔ ρ = σ := by
  refine ⟨fun h => (klein hρ hσ).2 ?_, ?_⟩
  · simp [ha, hb, h]
  · rintro rfl
    exact self _

end
end LightSheet.RelativeEntropy
