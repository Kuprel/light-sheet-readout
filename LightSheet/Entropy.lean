import Mathlib

/-! # Finite probabilities, entropy and Fano’s inequality -/

namespace LightSheet.Capacity

open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The trace of the product of two positive matrices is a real number that is not negative.
This is the fact behind every probability in quantum theory. -/
theorem trace_mul_posSemidef_nonneg (ρ E : Matrix n n ℂ) (hρ : ρ.PosSemidef)
    (hE : E.PosSemidef) : 0 ≤ ((ρ * E).trace).re ∧ ((ρ * E).trace).im = 0 := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hE.nonneg
  have h1 : (ρ * (star B * B)).trace = (B * ρ * Bᴴ).trace := by
    rw [Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm (ρ * Bᴴ) B,
      ← Matrix.mul_assoc]
  have h2 : 0 ≤ (B * ρ * Bᴴ).trace := (hρ.mul_mul_conjTranspose_same B).trace_nonneg
  rw [h1]
  exact ⟨(Complex.nonneg_iff.mp h2).1, (Complex.nonneg_iff.mp h2).2.symm⟩

/-- **The odds of one measurement add up to one.** If the outcomes `E a` of a measurement add
up to the identity, their chances in any state add up to 1. -/
theorem probabilities_sum_to_one {ι : Type*} [Fintype ι] (ρ : Matrix n n ℂ)
    (htr : ρ.trace = 1) (E : ι → Matrix n n ℂ) (hsum : ∑ a, E a = 1) :
    ∑ a, (ρ * E a).trace = 1 := by
  rw [← Matrix.trace_sum, ← Matrix.mul_sum, hsum, Matrix.mul_one, htr]

end LightSheet.Capacity

namespace LightSheet.Shannon

open Matrix Real
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι]

/-- The Shannon entropy of a list of odds `p`. -/
noncomputable def shannon (k : ℝ) (p : ι → ℝ) : ℝ :=
  -k * ∑ i, p i * log (p i)

/-- A list of odds that adds up to one lives on a positive number of outcomes. -/
private theorem card_pos_of_sum_one {p : ι → ℝ} (hsum : ∑ i, p i = 1) :
    0 < Fintype.card ι := by
  have hne : Nonempty ι := by
    by_contra h
    have hempty : IsEmpty ι := ⟨fun i => h ⟨i⟩⟩
    have huniv : (Finset.univ : Finset ι) = ∅ := Finset.univ_eq_empty_iff.mpr hempty
    rw [huniv, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  exact Fintype.card_pos_iff.mpr hne

/-- **Equally likely outcomes.** `W` outcomes, each of weight `1/W`, have Shannon
entropy `k log W`. -/
theorem uniform_entropy (k : ℝ) (hι : 0 < Fintype.card ι) :
    shannon k (fun _ : ι => 1 / (Fintype.card ι : ℝ)) =
      k * log (Fintype.card ι) := by
  unfold shannon
  have hW0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hι.ne'
  have hlog : log (1 / (Fintype.card ι : ℝ)) = -log (Fintype.card ι) := by
    rw [log_div one_ne_zero hW0, log_one, zero_sub]
  have hterm : ∀ i : ι,
      (1 / (Fintype.card ι : ℝ)) * log (1 / (Fintype.card ι : ℝ)) =
        -(log (Fintype.card ι) / (Fintype.card ι : ℝ)) := by
    intro _
    rw [hlog]
    ring
  rw [Finset.sum_congr rfl (fun i hi => hterm i), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hsum : (Fintype.card ι : ℝ) *
      -(log (Fintype.card ι) / (Fintype.card ι : ℝ)) =
      -log (Fintype.card ι) := by
    rw [mul_neg, mul_div_cancel₀ _ hW0]
  rw [hsum]
  ring

/-- One outcome contributes at least `p - 1/W` to `p log p + p log W`. -/
private theorem entropyTerm_le (W : ℕ) (hW : 0 < W) {p : ℝ} (hp : 0 ≤ p) :
    p - 1 / (W : ℝ) ≤ p * log p + p * log (W : ℝ) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp only [log_zero, zero_mul, add_zero, zero_sub]
    exact neg_nonpos.mpr (div_nonneg zero_le_one (Nat.cast_nonneg W))
  · have hW0 : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
    have hpos : 0 < p * (W : ℝ) := mul_pos hp (Nat.cast_pos.mpr hW)
    have hineq := log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [log_inv] at hineq
    have hmul := mul_le_mul_of_nonneg_left hineq hp.le
    have hbound : -(p * log (p * (W : ℝ))) ≤ 1 / (W : ℝ) - p := by
      calc
        -(p * log (p * (W : ℝ))) = p * -log (p * (W : ℝ)) := by ring
        _ ≤ p * ((p * (W : ℝ))⁻¹ - 1) := hmul
        _ = p * (p * (W : ℝ))⁻¹ - p := by ring
        _ = (W : ℝ)⁻¹ - p := by rw [mul_inv, mul_inv_cancel_left₀ hp.ne']
        _ = 1 / (W : ℝ) - p := by rw [one_div]
    have hlog : log (p * (W : ℝ)) = log p + log (W : ℝ) := log_mul hp.ne' hW0
    have hmain : p - 1 / (W : ℝ) ≤ p * log (p * (W : ℝ)) := by linarith
    rw [hlog, mul_add] at hmain
    exact hmain

private noncomputable def gap (p : ι → ℝ) (i : ι) : ℝ :=
  p i * log (p i) + p i * log (Fintype.card ι : ℝ) -
    (p i - 1 / (Fintype.card ι : ℝ))

private theorem gap_sum (p : ι → ℝ) (hsum : ∑ i, p i = 1) :
    ∑ i, gap p i = (∑ i, p i * log (p i)) + log (Fintype.card ι : ℝ) := by
  have hW : 0 < Fintype.card ι := card_pos_of_sum_one hsum
  have hW0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
  have hsplit : ∑ i, gap p i =
      (∑ i, p i * log (p i)) + (∑ i, p i * log (Fintype.card ι : ℝ)) -
        ∑ i, (p i - 1 / (Fintype.card ι : ℝ)) := by
    simp only [gap]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hmul : ∑ i, p i * log (Fintype.card ι : ℝ) = log (Fintype.card ι : ℝ) := by
    rw [← Finset.sum_mul, hsum, one_mul]
  have hsub : ∑ i, (p i - 1 / (Fintype.card ι : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one_div_cancel hW0, sub_self]
  rw [hsplit, hmul, hsub, sub_zero]

private theorem gap_nonneg (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (i : ι) : 0 ≤ gap p i := by
  have hW : 0 < Fintype.card ι := card_pos_of_sum_one hsum
  unfold gap
  linarith [entropyTerm_le (Fintype.card ι) hW (hp i)]

/-- **The entropy is at most `k log W`.** The odds are nonnegative and add up to
one, and `k` is positive. `W` is the number of outcomes. -/
theorem shannon_le_log (k : ℝ) (p : ι → ℝ) (hk : 0 < k) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) :
    shannon k p ≤ k * log (Fintype.card ι) := by
  have hnn : 0 ≤ ∑ i, gap p i :=
    Finset.sum_nonneg fun i _ => gap_nonneg p hp hsum i
  rw [gap_sum p hsum] at hnn
  have hs : -(∑ i, p i * log (p i)) ≤ log (Fintype.card ι) := by linarith
  unfold shannon
  calc
    -k * ∑ i, p i * log (p i) = k * -(∑ i, p i * log (p i)) := by ring
    _ ≤ k * log (Fintype.card ι) := mul_le_mul_of_nonneg_left hs hk.le

/-- The odds of one measurement on a state are nonnegative and add up to one. -/
theorem measurement_odds {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (E : ι → Matrix n n ℂ) (hE : ∀ a, (E a).PosSemidef) (hsum : ∑ a, E a = 1) :
    (∀ a, 0 ≤ ((ρ * E a).trace).re) ∧ ∑ a, ((ρ * E a).trace).re = 1 := by
  have hpos : ∀ a, 0 ≤ ((ρ * E a).trace).re :=
    fun a => (Capacity.trace_mul_posSemidef_nonneg ρ (E a) hρ (hE a)).1
  refine ⟨hpos, ?_⟩
  have hcomplex := Capacity.probabilities_sum_to_one ρ htr E hsum
  have hz : ∀ a, (ρ * E a).trace = ↑(((ρ * E a).trace).re) := by
    intro a
    apply Complex.ext
    · rw [Complex.ofReal_re]
    · rw [Complex.ofReal_im]
      exact (Capacity.trace_mul_posSemidef_nonneg ρ (E a) hρ (hE a)).2
  rw [Finset.sum_congr rfl (fun a _ => hz a), ← Complex.ofReal_sum] at hcomplex
  exact Complex.ofReal_injective (hcomplex.trans Complex.ofReal_one.symm)

/-- The von Neumann entropy `S = -k tr(ρ log ρ)`.

`cfc Real.log ρ` is the continuous functional calculus. On a zero eigenvalue,
`Real.log 0 = 0`, so that level adds nothing, as a missing outcome does in
`shannon`. -/
noncomputable def vonNeumann {n : Type*} [Fintype n] [DecidableEq n]
    (k : ℝ) (ρ : Matrix n n ℂ) : ℝ :=
  -k * ((ρ * cfc Real.log ρ).trace).re

/-- The trace `tr(ρ log ρ)` is the sum of `λ log λ` over the eigenvalues. -/
private theorem mul_log_trace_re {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    ((ρ * cfc Real.log ρ).trace).re =
      ∑ i, hρ.isHermitian.eigenvalues i * log (hρ.isHermitian.eigenvalues i) := by
  let h := hρ.isHermitian
  let U := h.eigenvectorUnitary
  let eig := h.eigenvalues
  have hlog : cfc Real.log ρ =
      Unitary.conjStarAlgAut ℂ _ U (diagonal (RCLike.ofReal ∘ log ∘ eig)) := by
    rw [h.cfc_eq Real.log]
    unfold IsHermitian.cfc
    rfl
  have hspec : ρ =
      Unitary.conjStarAlgAut ℂ _ U (diagonal (RCLike.ofReal ∘ eig)) :=
    h.spectral_theorem
  rw [hlog]
  conv_lhs => rw [hspec]
  rw [← map_mul, diagonal_mul_diagonal, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self U, one_mul, trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply]
  rw [← RCLike.ofReal_mul]
  rfl

/-- **The von Neumann entropy is the Shannon entropy of the eigenvalues.** -/
theorem vonNeumann_eq_shannon {n : Type*} [Fintype n] [DecidableEq n]
    (k : ℝ) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    vonNeumann k ρ = shannon k hρ.isHermitian.eigenvalues := by
  unfold vonNeumann shannon
  rw [mul_log_trace_re hρ]

section Diagonal

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- A diagonal entry of a Hermitian matrix is a real number. -/
private theorem hermitian_diag_coe {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (i : n) :
    ρ i i = RCLike.ofReal ((ρ i i).re) := by
  have hstar : star (ρ i i) = ρ i i := hρ.apply i i
  rw [Complex.star_def, Complex.conj_eq_iff_im] at hstar
  exact Complex.ext rfl hstar

/-- A diagonal positive matrix has the same Shannon data on its diagonal and
on its eigenvalues. -/
private theorem shannon_eigen_eq_diag (k : ℝ) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (hdiag : ρ = diagonal fun i => ρ i i) :
    shannon k hρ.isHermitian.eigenvalues = shannon k (fun i => (ρ i i).re) := by
  have hcoe : ∀ i, ρ i i = RCLike.ofReal ((ρ i i).re) :=
    fun i => hermitian_diag_coe hρ.isHermitian i
  have hroots : ρ.charpoly.roots = Finset.univ.val.map fun i => ρ i i := by
    rw [hdiag, Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hm : Finset.univ.val.map (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues) =
      Finset.univ.val.map fun i => ρ i i := by
    rw [← hρ.isHermitian.roots_charpoly_eq_eigenvalues, hroots]
  have hidx : Finset.univ.val.map (fun i => ρ i i) =
      Finset.univ.val.map (RCLike.ofReal ∘ fun i => (ρ i i).re) :=
    Multiset.map_congr rfl fun i _ => hcoe i
  have hm' := hm.trans hidx
  have hmR : Finset.univ.val.map hρ.isHermitian.eigenvalues =
      Finset.univ.val.map fun i => (ρ i i).re := by
    apply_fun Multiset.map RCLike.re at hm'
    simpa [Function.comp_def, RCLike.ofReal_re] using hm'
  have hsum : (Finset.univ.val.map fun i => hρ.isHermitian.eigenvalues i *
        log (hρ.isHermitian.eigenvalues i)).sum =
      (Finset.univ.val.map fun i => (ρ i i).re * log ((ρ i i).re)).sum := by
    have hmap := congrArg (Multiset.map fun x : ℝ => x * log x) hmR
    simpa [Multiset.map_map, Function.comp_def] using congrArg Multiset.sum hmap
  have hfin : ∑ i, hρ.isHermitian.eigenvalues i * log (hρ.isHermitian.eigenvalues i) =
      ∑ i, (ρ i i).re * log ((ρ i i).re) := hsum
  unfold shannon
  rw [hfin]

theorem vonNeumann_diag (k : ℝ) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (hdiag : ρ = diagonal fun i => ρ i i) :
    vonNeumann k ρ = shannon k (fun i => (ρ i i).re) := by
  rw [vonNeumann_eq_shannon k hρ, shannon_eigen_eq_diag k hρ hdiag]

end Diagonal
end LightSheet.Shannon

/-!
# Entropy of two overlapping distributions

Keep the mass of a nonnegative vector explicit. Splitting off the common
part of two distributions then costs at most the entropy of a binary flag.
All entropies here are in nats.
-/

namespace LightSheet.EntropySplitting

open Real Finset Shannon
noncomputable section

variable {ι : Type*} [Fintype ι] {p q : ι → ℝ} {a b : ℝ}

theorem entropy_sum (p : ι → ℝ) :
    shannon 1 p = ∑ i, negMulLog (p i) := by
  simp [shannon, negMulLog, sum_neg_distrib]

theorem entry_le_mass (hp : ∀ i, 0 ≤ p i) (ha : ∑ i, p i = a) (i : ι) :
    p i ≤ a :=
  (single_le_sum (s := univ) (fun j _ => hp j) (mem_univ i)).trans_eq ha

theorem entropy_nonneg (hp : ∀ i, 0 ≤ p i) (ha : ∑ i, p i = 1) :
    0 ≤ shannon 1 p := by
  rw [entropy_sum]
  exact sum_nonneg fun i _ => negMulLog_nonneg (hp i) (entry_le_mass hp ha i)

theorem entropy_scale (t : ℝ) (ha : ∑ i, p i = 1) :
    shannon 1 (fun i => t * p i) = negMulLog t + t * shannon 1 p := by
  simp only [entropy_sum, negMulLog_mul, sum_add_distrib, ← sum_mul, ← mul_sum, ha, one_mul]

private theorem scale_div {x t : ℝ} (hx : 0 ≤ x) (h : x ≤ t) :
    t * (x / t) = x := by
  by_cases ht : t = 0
  · simp [ht, show x = 0 by linarith]
  exact mul_div_cancel₀ x ht

theorem entropy_normalize (hp : ∀ i, 0 ≤ p i) (ha : ∑ i, p i = a) :
    shannon 1 p = negMulLog a + a * shannon 1 (fun i => p i / a) := by
  by_cases h : a = 0
  · have hz : p = 0 := funext fun i => le_antisymm ((entry_le_mass hp ha i).trans_eq h) (hp i)
    simp [hz, h, entropy_sum]
  have hs : ∑ i, p i / a = 1 := by rw [← sum_div, ha, div_self h]
  simpa only [funext (fun i => scale_div (hp i) (entry_le_mass hp ha i))] using
    entropy_scale a hs

theorem entropy_mass_le (hp : ∀ i, 0 ≤ p i) (ha : ∑ i, p i = a) :
    shannon 1 p ≤ negMulLog a + a * log (Fintype.card ι) := by
  rw [entropy_normalize hp ha]
  have h : 0 ≤ a := (sum_nonneg (fun i _ => hp i)).trans_eq ha
  rcases h.eq_or_lt with hz | hpos
  · simp [← hz]
  have hs : ∑ i, p i / a = 1 := by rw [← sum_div, ha, div_self hpos.ne']
  have hu := shannon_le_log 1 _ zero_lt_one (fun i => div_nonneg (hp i) h) hs
  rw [one_mul] at hu
  exact add_le_add_right (mul_le_mul_of_nonneg_left hu h) _

private theorem term_le {x t : ℝ} (hx : 0 ≤ x) (h : x ≤ t) :
    -x * log t ≤ negMulLog x := by
  rcases hx.eq_or_lt with he | hl
  · simp [← he]
  exact mul_le_mul_of_nonpos_left (log_le_log hl h) (neg_nonpos.mpr hx)

theorem mass_le_entropy (hp : ∀ i, 0 ≤ p i) (ha : ∑ i, p i = a) :
    negMulLog a ≤ shannon 1 p := by
  rw [entropy_sum]
  have h := sum_le_sum (s := univ) (fun i _ => term_le (hp i) (entry_le_mass hp ha i))
  rwa [← sum_mul, sum_neg_distrib, ha] at h

theorem entropy_add_le (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    shannon 1 (p + q) ≤ shannon 1 p + shannon 1 q := by
  rw [entropy_sum, entropy_sum, entropy_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Pi.add_apply, negMulLog, neg_add, add_mul]
  exact add_le_add (term_le (hp i) (le_add_of_nonneg_right (hq i)))
    (term_le (hq i) (le_add_of_nonneg_left (hp i)))

/-- Mixing two normalized vectors increases entropy. The statement in
terms of masses also covers a component of weight zero. -/
theorem le_entropy_add (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (ha : ∑ i, p i = a) (hb : ∑ i, q i = b) :
    shannon 1 p + shannon 1 q - negMulLog a - negMulLog b + negMulLog (a + b) ≤
      shannon 1 (p + q) := by
  have h : 0 ≤ a := (sum_nonneg (fun i _ => hp i)).trans_eq ha
  have k : 0 ≤ b := (sum_nonneg (fun i _ => hq i)).trans_eq hb
  have hab : ∑ i, (p + q) i = a + b := by simp [sum_add_distrib, ha, hb]
  rw [entropy_normalize hp ha, entropy_normalize hq hb,
    entropy_normalize (p := p + q) (fun i => add_nonneg (hp i) (hq i)) hab]
  suffices a * shannon 1 (fun i => p i / a) + b * shannon 1 (fun i => q i / b) ≤
      (a + b) * shannon 1 (fun i => (p + q) i / (a + b)) by linarith
  rcases (add_nonneg h k).eq_or_lt with hz | ht
  · simp [show a = 0 by linarith, show b = 0 by linarith]
  rw [entropy_sum, entropy_sum, entropy_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hj := concaveOn_negMulLog.2 (Set.mem_Ici.mpr (div_nonneg (hp i) h))
    (Set.mem_Ici.mpr (div_nonneg (hq i) k)) (div_nonneg h ht.le) (div_nonneg k ht.le)
    (by rw [← add_div, div_self ht.ne'])
  simp only [smul_eq_mul, div_mul_eq_mul_div, scale_div (hp i) (entry_le_mass hp ha i),
    scale_div (hq i) (entry_le_mass hq hb i), ← add_div] at hj
  exact (div_le_iff₀ ht).mp hj |>.trans_eq (mul_comm _ _)

end
end LightSheet.EntropySplitting

/-!
# Sharp continuity on a finite alphabet

The positive excess has a missing coordinate. Keeping track of this
coordinate gives the factor `log (d - 1)`, including for two outcomes.
-/

namespace LightSheet.ClassicalContinuity

open Finset Real Shannon EntropySplitting
noncomputable section

variable {ι : Type*} [Fintype ι] {p q : ι → ℝ}

/-- Mass of the positive excess, equal to total variation for probabilities. -/
def variation (p q : ι → ℝ) := ∑ i, max (p i - q i) 0

theorem variation_nonneg (p q : ι → ℝ) : 0 ≤ variation p q :=
  sum_nonneg fun _ _ => le_max_right _ _

theorem variation_swap (ha : ∑ i, p i = 1) (hb : ∑ i, q i = 1) :
    variation q p = variation p q := by
  apply sub_eq_zero.mp
  unfold variation
  rw [← sum_sub_distrib]
  calc
    _ = ∑ i, (q i - p i) := sum_congr rfl fun i _ => by grind
    _ = 0 := by rw [sum_sub_distrib, ha, hb, sub_self]

theorem qary_eq (d : ℕ) (hd : 1 ≤ d) (t : ℝ) :
    qaryEntropy d t = negMulLog t + negMulLog (1 - t) + t * log ((d - 1 : ℕ) : ℝ) := by
  simp [qaryEntropy, binEntropy, negMulLog, Nat.cast_sub hd]
  ring

theorem missing_coordinate (ha : ∑ i, p i = 1) (hb : ∑ i, q i = 1) :
    ∃ j, p j ≤ q j := by
  have hs : (univ : Finset ι).Nonempty := by
    by_contra! h
    simp [h] at ha
  obtain ⟨j, _, hj⟩ := exists_le_of_sum_le hs (ha.trans hb.symm).le
  exact ⟨j, hj⟩

variable [DecidableEq ι]

theorem entropy_erase (hp : ∀ i, 0 ≤ p i) (j : ι) {t : ℝ}
    (ht : ∑ i ∈ univ.erase j, p i = t) :
    shannon 1 p ≤ negMulLog (p j) + negMulLog t +
      t * log ((Fintype.card ι - 1 : ℕ) : ℝ) := by
  have h := entropy_mass_le (p := fun i : ↥(univ.erase j) => p i) (fun i => hp i)
    ((sum_coe_sort _ p).trans ht)
  rw [entropy_sum, sum_coe_sort _ (fun i => negMulLog (p i)), Fintype.card_coe,
    card_erase_of_mem (mem_univ _), card_univ] at h
  rw [entropy_sum, ← add_sum_erase _ _ (mem_univ j)]
  linarith

theorem one_coordinate (hp : ∀ i, 0 ≤ p i) (ha : ∑ i, p i = 1) (j : ι) :
    shannon 1 p ≤ qaryEntropy (Fintype.card ι) (1 - p j) := by
  have h := entropy_erase hp j (t := 1 - p j)
    (by rw [sum_erase_eq_sub (mem_univ _), ha])
  rw [qary_eq _ (Fintype.card_pos_iff.mpr ⟨j⟩), sub_sub_cancel, add_comm _ (negMulLog (p j))]
  exact h

theorem variation_le_complement (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (ha : ∑ i, p i = 1) {j : ι} (hj : p j ≤ q j) :
    variation p q ≤ 1 - p j := by
  unfold variation
  rw [← add_sum_erase _ _ (mem_univ j), max_eq_right (sub_nonpos.mpr hj), zero_add,
    ← ha, ← sum_erase_eq_sub (mem_univ j)]
  exact sum_le_sum fun i _ => max_le (sub_le_self _ (hq i)) (hp i)

/-- The one-sided form is convenient when the two distributions arise
by reading both states in the eigenbasis of the second one. -/
theorem entropy_difference (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (ha : ∑ i, p i = 1) (hb : ∑ i, q i = 1) :
    shannon 1 p - shannon 1 q ≤ qaryEntropy (Fintype.card ι) (variation p q) := by
  let c := fun i => min (p i) (q i)
  let x := fun i => max (p i - q i) 0
  let y := fun i => max (q i - p i) 0
  have hc : ∀ i, 0 ≤ c i := fun i => le_min (hp i) (hq i)
  have hx : ∀ i, 0 ≤ x i := fun _ => le_max_right _ _
  have hy : ∀ i, 0 ≤ y i := fun _ => le_max_right _ _
  have hpx : c + x = p := funext fun i => by simp only [Pi.add_apply, c, x]; grind
  have hqy : c + y = q := funext fun i => by simp only [Pi.add_apply, c, y]; grind
  have ht : ∑ i, x i = variation p q := rfl
  have hu : ∑ i, y i = variation p q := variation_swap ha hb
  have hs : ∑ i, c i = 1 - variation p q := by
    apply eq_sub_iff_add_eq.mpr
    rw [← ht, ← sum_add_distrib]
    exact (congrArg (fun r : ι → ℝ => ∑ i, r i) hpx).trans ha
  obtain ⟨j, hj⟩ := missing_coordinate ha hb
  have hz : x j = 0 := max_eq_right (sub_nonpos.mpr hj)
  have h₁ := entropy_add_le hc hx
  have h₂ := le_entropy_add hc hy hs hu
  have h₃ := entropy_erase hx j (t := variation p q)
    (by rw [sum_erase_eq_sub (mem_univ j), ht, hz, sub_zero])
  have h₄ := mass_le_entropy hy hu
  rw [hpx] at h₁
  rw [hqy, sub_add_cancel, negMulLog_one] at h₂
  rw [hz, negMulLog_zero] at h₃
  rw [qary_eq _ (Fintype.card_pos_iff.mpr ⟨j⟩)]
  linarith

end
end LightSheet.ClassicalContinuity

/-!
# Fano's inequality for a finite readout

The output alphabet may differ from the message alphabet. A decoder
assigns one guess to each output. At a fixed output, the wrong messages
therefore occupy at most W − 1 slots. Summing their entropy costs and
accounting for the error flag gives the bound at the actual error rate.
-/

namespace LightSheet.Fano

open Finset Real Shannon EntropySplitting ClassicalContinuity
noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y] {p : X → ℝ} {P : X → Y → ℝ}

/-- Output distribution for prior p and conditional probabilities P. -/
def output (p : X → ℝ) (P : X → Y → ℝ) (y : Y) := ∑ i, p i * P i y

/-- Classical mutual information in nats, as output entropy minus
the average of the conditional output entropies. -/
def information (p : X → ℝ) (P : X → Y → ℝ) :=
  shannon 1 (output p P) - ∑ i, p i * shannon 1 (P i)

def uniform (X : Type*) [Fintype X] (_ : X) := 1 / (Fintype.card X : ℝ)

theorem uniform_nonneg (i : X) : 0 ≤ uniform X i := by unfold uniform; positivity

theorem uniform_sum (h : 0 < Fintype.card X) : ∑ i, uniform X i = 1 := by
  simp [uniform, (Nat.cast_ne_zero (R := ℝ)).mpr h.ne']

theorem uniform_value (h : 0 < Fintype.card X) :
    shannon 1 (uniform X) = log (Fintype.card X) := by
  exact (uniform_entropy 1 h).trans (one_mul _)

omit [Fintype Y] in
theorem output_nonneg (hp : ∀ i, 0 ≤ p i) (hq : ∀ i y, 0 ≤ P i y) (y : Y) :
    0 ≤ output p P y := sum_nonneg fun i _ => mul_nonneg (hp i) (hq i y)

theorem output_sum (ha : ∑ i, p i = 1) (hb : ∀ i, ∑ y, P i y = 1) :
    ∑ y, output p P y = 1 := by
  unfold output
  rw [sum_comm]
  simp only [← mul_sum, hb, mul_one, ha]

/-- Sum the entropy contributions of the joint distribution by rows. -/
theorem chain_rule (p : X → ℝ) (hb : ∀ i, ∑ y, P i y = 1) :
    ∑ y, shannon 1 (fun i => p i * P i y) =
      shannon 1 p + ∑ i, p i * shannon 1 (P i) := by
  simp only [entropy_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simpa only [entropy_sum] using entropy_scale (p i) (hb i)

theorem information_le (hp : ∀ i, 0 ≤ p i) (hq : ∀ i y, 0 ≤ P i y)
    (hb : ∀ i, ∑ y, P i y = 1) : information p P ≤ shannon 1 p := by
  apply sub_le_iff_le_add.mpr
  rw [← chain_rule p hb, entropy_sum]
  exact sum_le_sum fun y _ => mass_le_entropy (fun i => mul_nonneg (hp i) (hq i y)) rfl

variable [DecidableEq X]

/-- Total joint probability of an incorrect guess. -/
def error (p : X → ℝ) (P : X → Y → ℝ) (guess : Y → X) :=
  ∑ y, ∑ i ∈ univ.erase (guess y), p i * P i y

/-- Fano's bound for an arbitrary prior and an arbitrary decoder. -/
theorem lower (hp : ∀ i, 0 ≤ p i) (ha : ∑ i, p i = 1) (hq : ∀ i y, 0 ≤ P i y)
    (hb : ∀ i, ∑ y, P i y = 1) (guess : Y → X) :
    shannon 1 p - qaryEntropy (Fintype.card X) (error p P guess) ≤ information p P := by
  let s := fun y => p (guess y) * P (guess y) y
  let e := fun y => ∑ i ∈ univ.erase (guess y), p i * P i y
  have hs : ∀ y, 0 ≤ s y := fun y => mul_nonneg (hp _) (hq _ y)
  have he : ∀ y, 0 ≤ e y := fun y => sum_nonneg fun i _ => mul_nonneg (hp i) (hq i y)
  have ho : s + e = output p P := funext fun y =>
    add_sum_erase univ (fun i => p i * P i y) (mem_univ (guess y))
  have te : ∑ y, e y = error p P guess := rfl
  have ts : ∑ y, s y = 1 - error p P guess := by
    have h := output_sum ha hb
    rw [← ho] at h
    simp only [Pi.add_apply, sum_add_distrib, te] at h
    exact eq_sub_of_add_eq h
  have flag := le_entropy_add hs he ts te
  rw [ho, sub_add_cancel, negMulLog_one] at flag
  have bound := sum_le_sum (s := univ) fun y _ =>
    LightSheet.ClassicalContinuity.entropy_erase (fun i => mul_nonneg (hp i) (hq i y))
      (guess y) (t := e y) rfl
  rw [chain_rule p hb, sum_add_distrib, sum_add_distrib, ← Finset.sum_mul, te,
    ← entropy_sum s, ← entropy_sum e] at bound
  obtain ⟨i, _⟩ := missing_coordinate ha ha
  rw [qary_eq _ (Fintype.card_pos_iff.mpr ⟨i⟩), information]
  linarith

/-- W equiprobable inputs. The decoder can use a different finite
alphabet Y, for instance the full set of detector outcomes. -/
theorem fano (hw : 2 ≤ Fintype.card X) (hq : ∀ i y, 0 ≤ P i y)
    (hb : ∀ i, ∑ y, P i y = 1) (guess : Y → X) :
    let ε := error (uniform X) P guess
    log (Fintype.card X) - binEntropy ε - ε * log ((Fintype.card X : ℝ) - 1) ≤
      information (uniform X) P := by
  have hw' : 0 < Fintype.card X := by omega
  have h := lower uniform_nonneg (uniform_sum hw') hq hb guess
  rw [uniform_value hw', qaryEntropy] at h
  push_cast at h
  dsimp only
  linarith

theorem perfect_readout (hw : 0 < Fintype.card X) (hq : ∀ i y, 0 ≤ P i y)
    (hb : ∀ i, ∑ y, P i y = 1) (guess : Y → X) (hz : error (uniform X) P guess = 0) :
    information (uniform X) P = log (Fintype.card X) := by
  have h := lower uniform_nonneg (uniform_sum hw) hq hb guess
  rw [uniform_value hw, hz, qaryEntropy_zero, sub_zero] at h
  exact le_antisymm ((information_le uniform_nonneg hq hb).trans_eq (uniform_value hw)) h

end
end LightSheet.Fano
