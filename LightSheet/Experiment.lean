import LightSheet.PointSplitting

/-!
# One experiment determines both the information and the area

The two output covariances give the probabilities of the occupation
test. Their average provides the stress in the focusing equation.
-/
namespace LightSheet.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open FourierTransform
open NullFermion (H sea vacuum)
open scoped SchwartzMap
open Fano NullSlab

def detector (f : H) (Q : Form) : ℝ := 1/4 + (Q f f).re / 2

def table (f : H) (b y : Bool) : ℝ :=
  let p := detector f (prepared f b)
  if y then p else 1-p

def actualError (f : H) := error (uniform Bool) (table f) id
def actualInfo (f : H) := information (uniform Bool) (table f)

theorem table_eq (f : H) (hn : ⟪f,f⟫_ℂ = 1) : table f = response := by
  funext b y
  cases b <;> cases y <;> norm_num [table,detector,occupied f hn,response,click]

theorem unaffected (f u v : H) (hu : ⟪f,u⟫_ℂ = 0) (hv : ⟪f,v⟫_ℂ = 0) (b : Bool) :
    prepared f b u v = vacuumPair u v := by
  simp [prepared,rest,hu,hv]

structure Realization (f : H) (S : Set H) (M : Rep) : Prop where
  ground : VacuumOn M (tests f S)
  mode : Mode (lowerOp M f)
  gate : ∀ b, star (swapGate (lowerOp M f)) * swapGate (lowerOp M f) = 1 ∧
    swapGate (lowerOp M f) * star (swapGate (lowerOp M f)) = 1 ∧
    reduced (lowerOp M f) b = reset (lowerOp M f) b
  normalized : ∀ b, M.ω (reset (lowerOp M f) b 1) = 1
  positive : ∀ b Z, ∃ t : ℝ, 0 ≤ t ∧ M.ω (reset (lowerOp M f) b (star Z * Z)) = t
  correlations : ∀ b, ∀ u ∈ S, ∀ v ∈ S,
    M.ω (reset (lowerOp M f) b (M.create v * lowerOp M u)) = prepared f b u v
  read : ∀ b, M.ω (reset (lowerOp M f) b ((1/4:ℂ) • 1 +
    (1/2:ℂ) • (star (lowerOp M f) * lowerOp M f))) = (table f b true : ℂ)

theorem realize (f : H) (hn : ⟪f,f⟫_ℂ = 1) (S : Set H) (hs : S.Finite) :
    ∃ M : Rep, Realization f S M := by
  obtain ⟨M,hv,hm,h⟩ := simultaneous f hn S hs
  refine ⟨M,hv,hm,dilation hm,fun b => ?_,fun b => (h b).2.1,fun b => (h b).2.2,fun b => ?_⟩
  · rw [(h b).1,M.unit]
  · rw [effect hm,map_smul,M.unit,smul_eq_mul,mul_one,table_eq f hn]
    rfl

def fieldPencil (G ℏ R : ℝ) : Pencil :=
  { solution G ℏ R with T := stressOf (mixture (orbital R)) ℏ }

theorem fieldFocus {G ℏ R : ℝ} (hg : 0 < G) (hh : 0 < ℏ) (hr : 0 < R) :
    Focusing G (fieldPencil G ℏ R) := by
  have h := focus hg hh hr
  have ht : Set.EqOn (fieldPencil G ℏ R).T (solution G ℏ R).T (Icc (0:ℝ) 1) :=
    fun _ hs => (sourced hr (mean_pattern hr) hs G ℏ).2
  refine ⟨h.area,fun s hs => ?_,?_,h.contracting⟩
  · rw [ht hs]
    exact h.ray s hs
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (T_cont G ℏ hr).congr ht

variable {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]

def fieldLoss (G ℏ R : ℝ) :=
  area μ (fun _ => fieldPencil G ℏ R) 0 - area μ (fun _ => fieldPencil G ℏ R) 1

structure LinkedExperiment (G ℏ R η : ℝ) : Prop where
  data : Experiment μ G ℏ R η
  finite : ∀ S : Set H, S.Finite → ∃ M : Rep, Realization (orbital R) S M
  remote : ∀ u v, ⟪orbital R,u⟫_ℂ = 0 → ⟪orbital R,v⟫_ℂ = 0 →
    ∀ b, prepared (orbital R) b u v = vacuumPair u v
  per_bit : ∀ b s, s ∈ Icc (0:ℝ) 1 →
    stressOf (prepared (orbital R) b) ℏ s = (fieldPencil G ℏ R).T s
  geometry : Sheet G ℏ μ (fun _ => fieldPencil G ℏ R)
  trials : (∀ b y, 0 ≤ table (orbital R) b y) ∧ (∀ b, ∑ y, table (orbital R) b y = 1)
  error : actualError (orbital R) = 1/4
  information : 0 < advantage ∧ advantage ≤ actualInfo (orbital R)
  violation : 0 < fieldLoss μ G ℏ R / (4*G*ℏ) ∧
    fieldLoss μ G ℏ R / (4*G*ℏ) < actualInfo (orbital R)

/-- One pair of locally prepared covariances, arbitrarily small area loss
in entropy units and fixed nonzero information at error probability 1/4. -/
theorem physical_counterexample {ℏ η : ℝ} (hh : 0 < ℏ) (he : 0 < η) :
    ∃ R G, LinkedExperiment μ G ℏ R η ∧ fieldLoss μ G ℏ R / (4*G*ℏ) < η := by
  obtain ⟨R,G,h,hl⟩ := counterexample μ hh he
  have hr := h.range
  have hn := orbital_unit hr
  have ht := table_eq _ hn
  have hi : actualInfo (orbital R) = info := by rw [actualInfo,ht]; rfl
  refine ⟨R,G,⟨h,realize _ hn,unaffected _,?_,?_,?_,?_,?_,?_⟩,hl⟩
  · intro b s hs
    have hp : Pattern R (prepared (orbital R) b) := fun _ ha => odd_exact hr ha b
    exact (sourced hr hp hs G ℏ).2.trans (sourced hr (mean_pattern hr) hs G ℏ).2.symm
  · exact ⟨Eventually.of_forall (fun _ => fieldFocus h.coupling hh hr),
      integrable_const _,integrable_const _,integrable_const _⟩
  · rw [ht]
    exact h.trials
  · rw [actualError,ht]
    exact h.error
  · rw [hi]
    exact h.information
  · rw [hi]
    exact h.violation

end
end LightSheet.LocalReset

/-!
# The reset experiment on one algebra for the whole null line

Apply the same auxiliary-mode gate to the same vacuum for every
detector and stress probe. The two outgoing functionals are
normalized and positive on the entire algebra. The point-split
stress of their mixture drives the first-order focusing equation.
-/
namespace LightSheet.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open FourierTransform
open NullFermion (H sea vacuum)
open scoped SchwartzMap
open Family (continuum full_vacuum)
open NullSlab

def outgoing (f : H) (b : Bool) : continuum.A →ₗ[ℂ] ℂ where
  toFun Z := continuum.ω (reset (lowerOp continuum f) b Z)
  map_add' X Y := by
    cases b <;> simp [reset,erase,mul_add,add_mul,map_add] <;> abel
  map_smul' z X := by
    cases b <;> simp [reset,erase,mul_add]

def measured (f : H) (b : Bool) : Form := fun u v =>
  outgoing f b (continuum.create v * lowerOp continuum u)

def averaged (f : H) : Form := fun u v =>
  (measured f false u v + measured f true u v)/2

theorem whole (f : H) (hn : ⟪f,f⟫_ℂ = 1) : Realization f univ continuum := by
  have hm := full_vacuum.mode (mem_univ f) hn
  refine ⟨?_,hm,dilation hm,fun b => ?_,reduced_positive (M := continuum) hm,
    fun b u _ v _ => full_vacuum.output (mem_univ f) hn (mem_univ _) (mem_univ _) b,
    fun b => ?_⟩
  · simp only [tests,univ_union,insert_eq_of_mem (mem_univ f)]
    exact full_vacuum
  · rw [hm.unital,continuum.unit]
  · rw [effect hm,map_smul,continuum.unit,smul_eq_mul,mul_one,table_eq f hn]
    rfl

theorem measured_eq (f : H) (hn : ⟪f,f⟫_ℂ = 1) (b : Bool) :
    measured f b = prepared f b :=
  funext fun u => funext fun v => (whole f hn).correlations b u (mem_univ _) v (mem_univ _)

theorem averaged_eq (f : H) (hn : ⟪f,f⟫_ℂ = 1) : averaged f = mixture f := by
  unfold averaged mixture
  rw [measured_eq f hn,measured_eq f hn]

def outside (u : H) := ∀ᵐ s ∂volume, s ∈ Icc (0:ℝ) 1 → u s = 0

theorem disjoint_mode {R : ℝ} (hr : 0 < R) {u : H} (hu : outside u) :
    ⟪orbital R,u⟫_ℂ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [orbital_ae hr,hu] with s hs he
  by_cases hm : s ∈ Icc (0:ℝ) 1
  · simp [he hm]
  · simp [hs,localMode,hm]

/-- The reset leaves exterior two-field observables unchanged as operators. -/
theorem exterior {R : ℝ} (hr : 0 < R) {u v : H} (hu : outside u) (hv : outside v)
    (b : Bool) :
    reset (lowerOp continuum (orbital R)) b (continuum.create v * lowerOp continuum u) =
      continuum.create v * lowerOp continuum u := by
  have ha := full_vacuum.away (mem_univ _) (mem_univ _) (disjoint_mode hr hv)
  have hb := full_vacuum.away (mem_univ _) (mem_univ _) (disjoint_mode hr hu)
  exact ((whole _ (orbital_unit hr)).mode.mixed b _ _ ha.1 hb.2).1

/-- The cutoff limit exists in a neighborhood of coincidence, even
at each cut. The derivative is taken after this limit. -/
theorem point_regular {R s : ℝ} (hr : 0 < R) {Q : Form} (hq : Pattern R Q)
    (hs : s ∈ Icc (0:ℝ) 1) :
    (∀ᶠ t in 𝓝 (0:ℝ), Tendsto (fun a => oddProbe Q a (s+t/2) (s-t/2))
        (𝓝[>] 0) (𝓝 (point Q s t))) ∧ DifferentiableAt ℝ (point Q s) 0 := by
  refine ⟨?_,(sourced hr hq hs 1 1).1.differentiableAt⟩
  have hp : Tendsto (fun t : ℝ => s+t/2) (𝓝 0) (𝓝 s) := by
    simpa using ((show Continuous (fun t : ℝ => s+t/2) by fun_prop).tendsto 0)
  have hm : Tendsto (fun t : ℝ => s-t/2) (𝓝 0) (𝓝 s) := by
    simpa using ((show Continuous (fun t : ℝ => s-t/2) by fun_prop).tendsto 0)
  filter_upwards [hp.eventually (chart_near hr hs),hm.eventually (chart_near hr hs)]
    with t ht hu
  have hl := point_limit hr hq ht.1 hu.1
  rw [ht.2,hu.2] at hl
  rw [point,hl.limUnder_eq]
  exact hl

variable {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]

structure GlobalExperiment (G ℏ R η : ℝ) : Prop extends LinkedExperiment μ G ℏ R η where
  single : Realization (orbital R) univ continuum
  local_action : ∀ u v, outside u → outside v → ∀ b,
    reset (lowerOp continuum (orbital R)) b (continuum.create v * lowerOp continuum u) =
      continuum.create v * lowerOp continuum u
  detector_law : ∀ b, detector (orbital R) (measured (orbital R) b) = table (orbital R) b true
  splitting : ∀ s ∈ Icc (0:ℝ) 1,
    let Q := averaged (orbital R)
    (∀ᶠ t in 𝓝 (0:ℝ), Tendsto (fun a => oddProbe Q a (s+t/2) (s-t/2))
      (𝓝[>] 0) (𝓝 (point Q s t))) ∧ DifferentiableAt ℝ (point Q s) 0
  source : stressOf (averaged (orbital R)) ℏ = (fieldPencil G ℏ R).T
  individual : ∀ b s, s ∈ Icc (0:ℝ) 1 →
    stressOf (measured (orbital R) b) ℏ s = (fieldPencil G ℏ R).T s
  arbitrarily_small : fieldLoss μ G ℏ R / (4*G*ℏ) < η

/-- One fixed field algebra and vacuum suffice for every tolerance.
Only the choice of the local mode and of the coupling varies. -/
theorem continuum_counterexample {ℏ η : ℝ} (hh : 0 < ℏ) (he : 0 < η) :
    ∃ R G, GlobalExperiment μ G ℏ R η := by
  obtain ⟨R,G,h,hl⟩ := physical_counterexample μ hh he
  have hr := h.data.range
  have hn := orbital_unit hr
  refine ⟨R,G,h,whole _ hn,fun _ _ hu hv => exterior hr hu hv,?_,?_,?_,?_,hl⟩
  · intro b
    rw [measured_eq _ hn]
    rfl
  · intro s hs
    rw [averaged_eq _ hn]
    exact point_regular hr (mean_pattern hr) hs
  · rw [averaged_eq _ hn]
    rfl
  · intro b s hs
    rw [measured_eq _ hn]
    exact h.per_bit b s hs

end
end LightSheet.LocalReset
