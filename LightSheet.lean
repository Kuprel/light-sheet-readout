import LightSheet.Apparatus
import LightSheet.Experiment

/-! # Does the area loss bound the information recovered by a noisy detector?

The first conjunct is Fano's lower bound. The counterexamples violate
the upper bound in the second conjunct. The error is the probability
of a wrong guess with every outcome retained.
-/
namespace LightSheet

open Real

def imperfectDecoding (w : ℕ) (ε I ΔA G h : ℝ) : Prop :=
  let binary := -ε * Real.log ε - (1-ε) * Real.log (1-ε)
  2 ≤ w → ε ∈ Set.Icc (0 : ℝ) 1 → 0 < G → 0 < h →
    Real.log w - binary - ε * Real.log ((w : ℝ)-1) ≤ I ∧ I ≤ ΔA / (4 * G * h)

end LightSheet

namespace SheetSignalCheck
open LightSheet.NullFermion
theorem target_fails {G ℏ : ℝ} (hg : 0 < G) (hh : 0 < ℏ) :
    ∃ (D : Setup) (δ : ℝ), 0 < δ ∧
      LightSheet.NullSlab.Sheet G ℏ (MeasureTheory.Measure.dirac ()) (fun _ => pencil D ℏ δ) ∧
      ¬ LightSheet.imperfectDecoding 2 (ε D) (received D)
        (loss (MeasureTheory.Measure.dirac ()) D ℏ δ) G ℏ := by
  obtain ⟨D,δ,hd,_,_,_,hs,_,_,_,he,he',_,hu⟩ :=
    counterexample (MeasureTheory.Measure.dirac ()) hg hh (show (0:ℝ) < 1 from one_pos)
  exact ⟨D,δ,hd,hs,fun h => hu.not_ge (h le_rfl ⟨he.le,by linarith⟩ hg hh).2⟩

end SheetSignalCheck

namespace LocalResetCheck
open LightSheet.LocalReset

theorem local_target_fails {ℏ η : ℝ} (hh : 0 < ℏ) (he : 0 < η) :
    ∃ R G, GlobalExperiment (MeasureTheory.Measure.dirac ()) G ℏ R η ∧
      ¬ LightSheet.imperfectDecoding 2 (actualError (orbital R)) (actualInfo (orbital R))
        (fieldLoss (MeasureTheory.Measure.dirac ()) G ℏ R) G ℏ := by
  obtain ⟨R,G,h⟩ := continuum_counterexample (MeasureTheory.Measure.dirac ()) hh he
  have herr : actualError (orbital R) ∈ Set.Icc (0:ℝ) 1 := by rw [h.error]; norm_num
  exact ⟨R,G,h,fun claim => h.violation.2.not_ge (claim le_rfl herr h.data.coupling hh).2⟩

end LocalResetCheck

namespace LightSheet
noncomputable section

open LocalReset Fano Real

/-- With the symmetric detector, the Fano lower bound is attained. -/
theorem bit_information {R : ℝ} (hr : 0 < R) :
    actualInfo (orbital R) = log 2 - binEntropy (1/4) := by
  have ho : output (uniform Bool) response = uniform Bool := by
    funext y
    cases y <;> norm_num [output, uniform, response, click, Fintype.sum_bool]
  have hc (b : Bool) : Shannon.shannon 1 (response b) = binEntropy (1/4) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    cases b <;> norm_num [Shannon.shannon, response, click, Fintype.sum_bool,
      Real.negMulLog]
    all_goals ring
  unfold actualInfo
  rw [table_eq _ (orbital_unit hr), information, ho, uniform_value (by simp)]
  simp only [hc, ← Finset.sum_mul, uniform_sum (by simp : 0 < Fintype.card Bool), one_mul]
  norm_num

/-- Main result for a sheet with one transverse point of weight one.
The complete field and detector construction is included in GlobalExperiment.
The coupling is chosen after the tolerance. -/
theorem noisy_readout {ℏ η : ℝ} (hh : 0 < ℏ) (he : 0 < η) :
    ∃ R G : ℝ, 0 < R ∧ 0 < G ∧
      GlobalExperiment (MeasureTheory.Measure.dirac ()) G ℏ R η ∧
      actualError (orbital R) = 1/4 ∧
      actualInfo (orbital R) = log 2 - binEntropy (1/4) ∧
      0 < fieldLoss (MeasureTheory.Measure.dirac ()) G ℏ R / (4*G*ℏ) ∧
      fieldLoss (MeasureTheory.Measure.dirac ()) G ℏ R / (4*G*ℏ) <
        min η (log 2 - binEntropy (1/4)) := by
  obtain ⟨R,G,h⟩ := continuum_counterexample (MeasureTheory.Measure.dirac ()) hh he
  have hi := bit_information h.data.range
  exact ⟨R, G, h.data.range, h.data.coupling, h, h.error, hi, h.violation.1,
    lt_min h.arbitrarily_small (h.violation.2.trans_eq hi)⟩

/-- Even multiplying the area term by any fixed positive factor fails.
The optical tolerance can simultaneously be taken as small as requested. -/
theorem no_constant_bound {ℏ η C : ℝ} (hh : 0 < ℏ) (he : 0 < η) (hc : 0 < C) :
    ∃ τ R G : ℝ, 0 < τ ∧ τ ≤ η ∧
      GlobalExperiment (MeasureTheory.Measure.dirac ()) G ℏ R τ ∧
      C * (fieldLoss (MeasureTheory.Measure.dirac ()) G ℏ R / (4*G*ℏ)) <
        actualInfo (orbital R) := by
  have hs : 0 < min η (advantage / C) := lt_min he (div_pos readout.1 hc)
  obtain ⟨R, G, h⟩ := continuum_counterexample (MeasureTheory.Measure.dirac ()) hh hs
  have hl := h.arbitrarily_small.trans_le (min_le_right η (advantage / C))
  exact ⟨_, R, G, hs, min_le_left _ _, h, ((lt_div_iff₀' hc).mp hl).trans_le h.information.2⟩

end
end LightSheet
