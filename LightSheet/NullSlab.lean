import LightSheet.Holevo

/-!
# Modular flow and focusing on a weakly gravitating null slab

Use an affine parameter on [0,1] on each generator. The transverse measure
is the unperturbed area. Everything in the area variation is first order
about a null plane with zero shear and expansion. The stress T is vacuum
subtracted and can have either sign.

See Bousso, Casini, Fisher and Maldacena, arXiv:1404.5635, sections 3 and 4.
-/

namespace LightSheet.NullSlab
noncomputable section
open Real Filter MeasureTheory Set Topology

/-- The coordinate u = x/(1−x) sends the open interval to the half line.
Conjugate u ↦ exp(s) u by this change of coordinate. -/
def boost (s x : ℝ) := exp s * x / (1-x + exp s*x)

theorem conjugate (s : ℝ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    boost s x / (1-boost s x) = exp s * (x/(1-x)) := by
  have hp := hx.1
  have hq := sub_pos.mpr hx.2
  have hn : 1-x+exp s*x ≠ 0 := by positivity
  have h : 1-boost s x = (1-x)/(1-x+exp s*x) := by unfold boost; field_simp; ring
  rw [h,boost]
  field_simp

def weight (x : ℝ) := x*(1-x)

theorem generator (x : ℝ) : deriv (fun s => boost s x) 0 = weight x := by
  have h := (hasDerivAt_exp 0).mul_const x
  apply HasDerivAt.deriv
  apply (h.div (h.const_add (1-x)) (by simp)).congr_deriv
  simp [weight]
  ring

/-- Area per unit transverse measure, its rate, and the null stress. -/
structure Pencil where
  A : ℝ → ℝ
  θ : ℝ → ℝ
  T : ℝ → ℝ

structure Focusing (G : ℝ) (P : Pencil) : Prop where
  area : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt P.A (P.θ x) x
  ray : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt P.θ (-(8*π*G) * P.T x) x
  stress : IntervalIntegrable P.T volume 0 1
  contracting : ∀ x ∈ Icc (0:ℝ) 1, P.θ x ≤ 0

def charge (ℏ : ℝ) (P : Pencil) :=
  (2*π/ℏ) * ∫ x in (0:ℝ)..1, deriv (fun s => boost s x) 0 * P.T x

theorem weight_rate (x : ℝ) : HasDerivAt weight (1-2*x) x := by
  have h := hasDerivAt_id' x
  apply (h.mul (h.const_sub 1)).congr_deriv
  ring

variable {G ℏ : ℝ}

/-- Integration by parts. The boundary term vanishes at both cuts,
even when the initial expansion is nonzero. -/
theorem focusing_identity {P : Pencil} (h : Focusing G P) (hh : 0 < ℏ) :
    4*G*ℏ * charge ℏ P = ∫ x in (0:ℝ)..1, (1-2*x) * P.θ x := by
  have hc : Continuous (fun x : ℝ => 1-2*x) := by fun_prop
  have hd (x) (hx : x ∈ uIcc (0:ℝ) 1) :=
    h.ray x (by rwa [uIcc_of_le zero_le_one] at hx)
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => weight_rate x) hd (hc.intervalIntegrable _ _)
    (h.stress.const_mul (-(8*π*G)))
  have hzero : weight 0 = 0 := by norm_num [weight]
  have hone : weight 1 = 0 := by norm_num [weight]
  simp only [hone,hzero,zero_mul,sub_zero,zero_sub,
    mul_left_comm (weight _) (-(8*π*G)),intervalIntegral.integral_const_mul] at hi
  simp only [charge,generator]
  rw [← neg_neg (∫ x in (0:ℝ)..1, (1-2*x) * P.θ x),← hi]
  field_simp
  ring

/-- Since w' ≥ −1 and θ ≤ 0, the modular charge is bounded by
the area loss. This comparison needs no pointwise null energy condition. -/
theorem pencil_bound {P : Pencil} (h : Focusing G P) (hg : 0 < G) (hh : 0 < ℏ) :
    charge ℏ P ≤ (P.A 0 - P.A 1)/(4*G*ℏ) := by
  have ht : ContinuousOn P.θ (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact fun x hx => (h.ray x hx).continuousAt.continuousWithinAt
  have hc : Continuous (fun x : ℝ => 1-2*x) := by fun_prop
  have hi : (∫ x in (0:ℝ)..1, -P.θ x) = P.A 0 - P.A 1 := by
    rw [intervalIntegral.integral_neg,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := P.A) (fun x hx => h.area x (by rwa [uIcc_of_le zero_le_one] at hx))
      ht.intervalIntegrable,neg_sub]
  rw [le_div_iff₀ (by positivity),mul_comm,focusing_identity h hh,← hi]
  refine intervalIntegral.integral_mono_on zero_le_one (hc.continuousOn.mul ht).intervalIntegrable
    ht.neg.intervalIntegrable ?_
  intro x hx
  nlinarith [h.contracting x hx,hx.2]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {P : X → Pencil}

structure Sheet (G ℏ : ℝ) (μ : Measure X) (P : X → Pencil) : Prop where
  rays : ∀ᵐ i ∂μ, Focusing G (P i)
  initial : Integrable (fun i => (P i).A 0) μ
  final : Integrable (fun i => (P i).A 1) μ
  modular : Integrable (fun i => charge ℏ (P i)) μ

def area (μ : Measure X) (P : X → Pencil) (x : ℝ) := ∫ i, (P i).A x ∂μ
def energy (ℏ : ℝ) (μ : Measure X) (P : X → Pencil) := ∫ i, charge ℏ (P i) ∂μ

theorem Sheet.bound (h : Sheet G ℏ μ P) (hg : 0 < G) (hh : 0 < ℏ) :
    energy ℏ μ P ≤ (area μ P 0 - area μ P 1)/(4*G*ℏ) := by
  unfold energy area
  rw [← integral_sub h.initial h.final,← integral_div]
  refine integral_mono_ae h.modular ((h.initial.sub h.final).div_const _) ?_
  filter_upwards [h.rays] with i hi
  exact pencil_bound hi hg hh

end
end LightSheet.NullSlab

/-! ## Pulling the vacuum boost charge back to the slab -/

namespace LightSheet.NullSlab
noncomputable section
open Real Filter MeasureTheory Set Topology

def halfLine (x : ℝ) := x/(1-x)
def jac (x : ℝ) := 1/(1-x)^2

theorem halfLine_derivative {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt halfLine (jac x) x := by
  have h := hasDerivAt_id' x
  apply (h.div (h.const_sub 1) (sub_pos.mpr hx.2).ne').congr_deriv
  unfold jac
  ring

theorem halfLine_range : halfLine '' Ioo 0 1 = Ioi 0 := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact div_pos hx.1 (sub_pos.mpr hx.2)
  · intro hy
    change 0 < y at hy
    refine ⟨y/(1+y),⟨by positivity,(div_lt_iff₀ (by positivity)).mpr (by linarith)⟩,?_⟩
    have h : 1-y/(1+y) = 1/(1+y) := by field_simp; ring
    rw [halfLine,h]
    field_simp

theorem halfLine_injective : InjOn halfLine (Ioo 0 1) := by
  intro x hx y hy h
  rw [halfLine,halfLine,div_eq_div_iff (sub_pos.mpr hx.2).ne' (sub_pos.mpr hy.2).ne'] at h
  nlinarith

def rindler (ℏ : ℝ) (U : ℝ → ℝ) := (2*π/ℏ) * ∫ u in Ioi (0:ℝ), u * U u

/-- The subtracted stress transforms as a covariant tensor of rank two.
One Jacobian is consumed by the integration measure. -/
theorem pullback (ℏ : ℝ) (P : Pencil) (U : ℝ → ℝ)
    (h : ∀ x ∈ Ioo (0:ℝ) 1, P.T x = jac x ^ 2 * U (halfLine x)) :
    rindler ℏ U = charge ℏ P := by
  unfold rindler charge
  congr 1
  rw [← halfLine_range,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun x hx => (halfLine_derivative hx).hasDerivWithinAt) halfLine_injective,
      intervalIntegral.integral_of_le zero_le_one,← setIntegral_congr_set Ioo_ae_eq_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have hp := sub_pos.mpr hx.2
  have hj : 0 < jac x := by unfold jac; positivity
  simp only [generator,h x hx,abs_of_pos hj,smul_eq_mul]
  unfold weight jac halfLine
  field_simp

/-! ## First variation of the optical equations -/

/-- A smooth variation about unit area on the null plane. At fixed
affine parameter, z scales the source in Raychaudhuri's equation.
The last two fields are the commuting mixed derivatives for A and θ.
The two components u and v give the trace-free symmetric shear matrix. -/
structure Variation (G : ℝ) (P : Pencil) (x : ℝ) where
  A : ℝ → ℝ
  θ : ℝ → ℝ
  u : ℝ → ℝ
  v : ℝ → ℝ
  flat : A 0 = 1 ∧ θ 0 = 0 ∧ u 0 = 0 ∧ v 0 = 0
  area : HasDerivAt A (P.A x - 1) 0
  expansion : HasDerivAt θ (P.θ x) 0
  shear : DifferentiableAt ℝ u 0 ∧ DifferentiableAt ℝ v 0
  area_rate : HasDerivAt P.A (deriv (fun z => A z * θ z) 0) x
  ray_rate : HasDerivAt P.θ (deriv (fun z =>
    -(θ z)^2/2 - 2*((u z)^2 + (v z)^2) - z*(8*π*G*P.T x)) 0) x

theorem linearization {G : ℝ} {P : Pencil}
    (h : ∀ x ∈ Icc (0:ℝ) 1, Nonempty (Variation G P x))
    (ht : IntervalIntegrable P.T volume 0 1)
    (hn : ∀ x ∈ Icc (0:ℝ) 1, P.θ x ≤ 0) : Focusing G P := by
  refine ⟨?_,?_,ht,hn⟩
  · intro x hx
    obtain ⟨w⟩ := h x hx
    apply w.area_rate.congr_deriv
    have hd := (w.area.mul w.expansion).deriv
    rw [show deriv (fun z => w.A z * w.θ z) 0 = _ from hd, w.flat.1,w.flat.2.1]
    ring
  · intro x hx
    obtain ⟨w⟩ := h x hx
    apply w.ray_rate.congr_deriv
    have hd := ((((w.expansion.pow 2).neg.div_const 2).sub
      (((w.shear.1.hasDerivAt.pow 2).add (w.shear.2.hasDerivAt.pow 2)).const_mul 2)).sub
      ((hasDerivAt_id' (0:ℝ)).mul_const (8*π*G*P.T x)))
    apply hd.congr_deriv _ |>.deriv
    simp [w.flat.2.1,w.flat.2.2.1,w.flat.2.2.2]

end
end LightSheet.NullSlab

/-!
# Vacuum subtraction on a null slab

Use arbitrary finite regulators, including noncommuting states. Only the
differences need limits. The free-field input is that the vacuum generator
of the null algebra acts by the conjugated half-line boost, with the usual
stress-tensor normalization. The entropy is for the whole slab. It need
not be additive across the transverse directions.
-/

namespace LightSheet.NullSlab
noncomputable section
open Real Filter MeasureTheory Set Topology
open Matrix RelativeEntropy Shannon
open scoped ComplexOrder

/-- A regulated state and the corresponding vacuum on the same algebra. -/
structure Cutoff where
  dim : ℕ
  ρ : Matrix (Fin dim) (Fin dim) ℂ
  σ : Matrix (Fin dim) (Fin dim) ℂ
  state : ρ.PosSemidef
  vacuum : σ.PosSemidef
  trρ : ρ.trace = 1
  trσ : σ.trace = 1
  finite : Supported ρ σ

def Cutoff.entropy (R : Cutoff) := vonNeumann 1 R.ρ - vonNeumann 1 R.σ
def Cutoff.modular (R : Cutoff) :=
  -((R.ρ - R.σ) * cfc Real.log R.σ).trace.re

theorem Cutoff.identity (R : Cutoff) :
    relativeEntropy R.ρ R.σ = ((R.modular - R.entropy : ℝ) : EReal) := by
  rw [of_support R.finite]
  congr 1
  simp only [modular,entropy,vonNeumann,mul_sub,sub_mul,trace_sub,Complex.sub_re]
  ring

theorem Cutoff.bound (R : Cutoff) : R.entropy ≤ R.modular := by
  have h := RelativeEntropy.nonneg R.state R.vacuum R.trρ R.trσ
  rw [R.identity,← EReal.coe_zero,EReal.coe_le_coe_iff] at h
  exact sub_nonneg.mp h

variable {G ℏ S K : ℝ} {X : Type*} [MeasurableSpace X] {μ : Measure X} {P : X → Pencil}
  {ι : Type*} {l : Filter ι} [l.NeBot] {R : ι → Cutoff}

/-- No separate finiteness of the continuum vacuum entropy is required. -/
theorem subtraction (hs : Tendsto (fun i => (R i).entropy) l (𝓝 S))
    (hk : Tendsto (fun i => (R i).modular) l (𝓝 K)) : S ≤ K :=
  le_of_tendsto_of_tendsto hs hk (Eventually.of_forall fun i => (R i).bound)

/-- The quantum covariant entropy bound to first order in backreaction.
`hk` identifies the limit of vacuum-subtracted modular expectations with
the stress charge of the free-field flow. `Sheet` supplies the first-order
optical equations and nonexpansion on almost every generator. -/
theorem covariant_entropy_bound (hg : 0 < G) (hh : 0 < ℏ)
    (h : Sheet G ℏ μ P) (hs : Tendsto (fun i => (R i).entropy) l (𝓝 S))
    (hk : Tendsto (fun i => (R i).modular) l (𝓝 (energy ℏ μ P))) :
    S ≤ energy ℏ μ P ∧ energy ℏ μ P ≤ (area μ P 0 - area μ P 1)/(4*G*ℏ) :=
  ⟨subtraction hs hk, h.bound hg hh⟩

/-- Start with the half-line vacuum boost charge and the conformal
transformation of the subtracted stress. Each generator can have
different stress data. No product assumption on the excited state. -/
theorem free_field (hg : 0 < G) (hh : 0 < ℏ) (h : Sheet G ℏ μ P)
    (U : X → ℝ → ℝ)
    (hc : ∀ᵐ i ∂μ, ∀ x ∈ Ioo (0:ℝ) 1, (P i).T x = jac x ^ 2 * U i (halfLine x))
    (hs : Tendsto (fun i => (R i).entropy) l (𝓝 S))
    (hk : Tendsto (fun i => (R i).modular) l (𝓝 (∫ i, rindler ℏ (U i) ∂μ))) :
    S ≤ energy ℏ μ P ∧ energy ℏ μ P ≤ (area μ P 0 - area μ P 1)/(4*G*ℏ) := by
  have he : (∫ i, rindler ℏ (U i) ∂μ) = energy ℏ μ P := by
    apply integral_congr_ae
    filter_upwards [hc] with i hi
    exact pullback ℏ (P i) (U i) hi
  rw [he] at hk
  exact covariant_entropy_bound hg hh h hs hk

end
end LightSheet.NullSlab

/-!
# Finite readout on a light sheet

A measurement can have more outcomes than the message alphabet. The
decoding error is the joint probability of guessing the wrong message.
All logarithms are natural. The first result uses the information budget
directly. The second obtains that budget for a channel followed by a POVM
on a regulated null slab.
-/

namespace LightSheet.NullSlab
noncomputable section
open Real Filter MeasureTheory Set Topology
open Fano Holevo QuantumChannels Shannon Matrix
open scoped ComplexOrder

variable {X Y : Type*} [Fintype X] [Fintype Y]
  {P : X → Y → ℝ} {G ℏ ΔA : ℝ}

/-- Fano's sharp error term and the rounded zero-error record count. -/
theorem conditional_area_bound [DecidableEq X] (hw : 2 ≤ Fintype.card X)
    (hp : ∀ i y, 0 ≤ P i y) (ht : ∀ i, ∑ y, P i y = 1)
    (hi : information (uniform X) P ≤ ΔA/(4*G*ℏ)) (guess : Y → X) :
    let ε := error (uniform X) P guess
    log (Fintype.card X) - binEntropy ε - ε * log ((Fintype.card X : ℝ)-1) ≤ ΔA/(4*G*ℏ) ∧
    (ε = 0 → Fintype.card X ≤ ⌊exp (ΔA/(4*G*ℏ))⌋₊) := by
  refine ⟨(fano hw hp ht guess).trans hi,?_⟩
  intro hz
  have hw' : 0 < Fintype.card X := by omega
  have he := perfect_readout hw' hp ht guess hz
  exact Nat.le_floor ((log_le_iff_le_exp (by positivity)).mp (he.symm.le.trans hi))

/-- A finite encoding, a channel through the sheet, and a measurement on
the output. The mean state is exactly the one in the slab inequality.
The average output entropy of the individual messages must be at least
the vacuum entropy to use that inequality as an information budget. -/
structure Crossing (X Y : Type*) [Fintype X] [Fintype Y] (R : Cutoff) where
  n : ℕ
  encode : X → Matrix (Fin n) (Fin n) ℂ
  state : ∀ i, (encode i).PosSemidef
  norm : ∀ i, (encode i).trace = 1
  send : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin R.dim) (Fin R.dim) ℂ
  channel : IsChannel send
  E : Y → Matrix (Fin R.dim) (Fin R.dim) ℂ
  effect : ∀ y, (E y).PosSemidef
  complete : ∑ y, E y = 1
  mean : average (uniform X) (fun i => send (encode i)) = R.ρ
  reference : vonNeumann 1 R.σ ≤ ∑ i, uniform X i * vonNeumann 1 (send (encode i))

namespace Crossing

variable {R : Cutoff} (C : Crossing X Y R)

def odds (i : X) := readout C.E (C.send (C.encode i))

theorem positive (i : X) : (C.send (C.encode i)).PosSemidef := by
  obtain ⟨K,_,he⟩ := C.channel.kraus
  rw [he]
  exact evolve_pos K (C.state i)

theorem distribution (i : X) : (∀ y, 0 ≤ C.odds i y) ∧ ∑ y, C.odds i y = 1 :=
  measurement_odds _ (C.positive i) ((C.channel.tp _).trans (C.norm i)) C.E C.effect C.complete

theorem readout_le : information (uniform X) C.odds ≤ R.entropy := by
  classical
  refine (holevo uniform_nonneg C.positive C.effect C.complete).trans ?_
  unfold chi Cutoff.entropy
  rw [C.mean]
  exact sub_le_sub_left C.reference _

end Crossing

variable {ι : Type*} {l : Filter ι} [l.NeBot] {R : ι → Cutoff}
  {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {B : Z → Pencil} {S : ℝ}

/-- Zero-probability outputs cause no singularity in the limit. -/
theorem continuous_information (p : X → ℝ) :
    Continuous (information p : (X → Y → ℝ) → ℝ) := by
  have h : Continuous (shannon 1 : (Y → ℝ) → ℝ) := by
    unfold shannon
    apply continuous_const.mul
    exact continuous_finsetSum _ fun y _ => continuous_mul_log.comp (continuous_apply y)
  unfold information
  refine (h.comp ?_).sub (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (h.comp (continuous_apply i)))
  unfold output
  fun_prop

/-- The readouts are allowed to change with the regulator. Pointwise
convergence on the finite input and output alphabets is enough. -/
theorem crossing_bound [DecidableEq X] (hw : 2 ≤ Fintype.card X)
    (hg : 0 < G) (hh : 0 < ℏ) (sheet : Sheet G ℏ μ B)
    (C : ∀ i, Crossing X Y (R i))
    (ho : ∀ x y, Tendsto (fun i => (C i).odds x y) l (𝓝 (P x y)))
    (hs : Tendsto (fun i => (R i).entropy) l (𝓝 S))
    (hk : Tendsto (fun i => (R i).modular) l (𝓝 (energy ℏ μ B))) (guess : Y → X) :
    let ε := error (uniform X) P guess
    let a := (area μ B 0 - area μ B 1)/(4*G*ℏ)
    log (Fintype.card X) - binEntropy ε - ε * log ((Fintype.card X : ℝ)-1) ≤ a ∧
    (ε = 0 → Fintype.card X ≤ ⌊exp a⌋₊) := by
  have hp : Tendsto (fun i => (C i).odds) l (𝓝 P) :=
    tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr (ho x)
  have hi : information (uniform X) P ≤ S :=
    le_of_tendsto_of_tendsto (((continuous_information (uniform X)).tendsto P).comp hp)
      hs (Eventually.of_forall fun i => (C i).readout_le)
  obtain ⟨h₁,h₂⟩ := covariant_entropy_bound hg hh sheet hs hk
  refine conditional_area_bound hw ?_ ?_ (hi.trans (h₁.trans h₂)) guess
  · exact fun x y => ge_of_tendsto (ho x y)
      (Eventually.of_forall fun i => ((C i).distribution x).1 y)
  · intro x
    exact tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun y _ => ho x y)
      (tendsto_const_nhds.congr (fun i => ((C i).distribution x).2.symm))

end
end LightSheet.NullSlab

/-!
# What an area measurement can bound

Keep the mean of the *individual* vacuum-subtracted entropies, as
in Bousso, arXiv:1611.05821, eq. (19). Work with an ensemble on the
slab, so every measurement acts there. No entropy inequality is
assumed of the codewords. Unital encoding on the slab suffices for
the area-only statement, by data processing against the identity.
-/
namespace LightSheet.NullSlab
noncomputable section
open Real Filter MeasureTheory Set Topology
open Fano Holevo QuantumChannels Shannon Matrix RelativeEntropy
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ}

theorem identity_reference (h : ρ.PosSemidef) :
    relativeEntropy ρ 1 = ↑(-vonNeumann 1 ρ) := by
  have hs : Supported ρ 1 := (supported_iff_kernel h Matrix.PosSemidef.one).mpr
    (fun v hv => by rw [one_mulVec] at hv; simp [hv])
  rw [of_support hs]
  simp [cfc_apply_one,vonNeumann]

theorem unital_entropy {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hc : IsChannel Φ) (hu : Φ 1 = 1) (h : ρ.PosSemidef) :
    vonNeumann 1 ρ ≤ vonNeumann 1 (Φ ρ) := by
  have hp : (Φ ρ).PosSemidef := by
    obtain ⟨K,_,he⟩ := hc.kraus
    rw [he]
    exact evolve_pos K h
  have hi := data_processing hc h Matrix.PosSemidef.one
  rwa [hu,identity_reference hp,identity_reference h,EReal.coe_le_coe_iff,
    neg_le_neg_iff] at hi

structure Signals (X Y : Type*) [Fintype X] [Fintype Y] (R : Cutoff) where
  state : X → Matrix (Fin R.dim) (Fin R.dim) ℂ
  positive : ∀ x, (state x).PosSemidef
  unitTrace : ∀ x, (state x).trace = 1
  mean : average (uniform X) state = R.ρ
  E : Y → Matrix (Fin R.dim) (Fin R.dim) ℂ
  effect : ∀ y, (E y).PosSemidef
  complete : ∑ y, E y = 1

namespace Signals
variable {X Y : Type*} [Fintype X] [Fintype Y] {R : Cutoff} (C : Signals X Y R)

def odds (x : X) := readout C.E (C.state x)
def shift := ∑ x, uniform X x * (vonNeumann 1 (C.state x) - vonNeumann 1 R.σ)

theorem distribution (x : X) : (∀ y, 0 ≤ C.odds x y) ∧ ∑ y, C.odds x y = 1 :=
  measurement_odds _ (C.positive x) (C.unitTrace x) C.E C.effect C.complete

theorem budget (hw : 0 < Fintype.card X) :
    information (uniform X) C.odds + C.shift ≤ R.modular := by
  classical
  have hi : information (uniform X) C.odds ≤ chi (uniform X) C.state :=
    holevo uniform_nonneg C.positive C.effect C.complete
  rw [chi,C.mean] at hi
  apply le_trans _ R.bound
  simp only [Cutoff.entropy,shift,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
    uniform_sum hw,one_mul]
  linarith

def Unital : Prop := ∀ x, ∃ Φ : Matrix (Fin R.dim) (Fin R.dim) ℂ →ₗ[ℂ]
    Matrix (Fin R.dim) (Fin R.dim) ℂ, IsChannel Φ ∧ Φ 1 = 1 ∧ Φ R.σ = C.state x

theorem shift_nonneg (hu : C.Unital) : 0 ≤ C.shift := by
  refine Finset.sum_nonneg (fun x _ => mul_nonneg (uniform_nonneg x) (sub_nonneg.mpr ?_))
  obtain ⟨Φ,hc,he,hs⟩ := hu x
  rw [← hs]
  exact unital_entropy hc he R.vacuum

end Signals

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
  {ι : Type*} {l : Filter ι} [l.NeBot] {R : ι → Cutoff}
  {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {B : Z → Pencil}
  {G ℏ : ℝ} {P : X → Y → ℝ}

/-- The lower estimate on the individual entropy shifts can depend on
the regulator. Only its limit and the modular energy need to converge. -/
theorem corrected_readout (hw : 2 ≤ Fintype.card X)
    (hg : 0 < G) (hh : 0 < ℏ) (sheet : Sheet G ℏ μ B)
    (C : ∀ i, Signals X Y (R i))
    (ho : ∀ x y, Tendsto (fun i => (C i).odds x y) l (𝓝 (P x y)))
    (hk : Tendsto (fun i => (R i).modular) l (𝓝 (energy ℏ μ B)))
    {d : ι → ℝ} {s : ℝ} (hd : ∀ᶠ i in l, d i ≤ (C i).shift)
    (hs : Tendsto d l (𝓝 s)) (guess : Y → X) :
    let ε := error (uniform X) P guess
    log (Fintype.card X) - binEntropy ε - ε * log ((Fintype.card X : ℝ)-1) ≤
      information (uniform X) P ∧
    information (uniform X) P ≤ (area μ B 0 - area μ B 1)/(4*G*ℏ) - s := by
  have hp : Tendsto (fun i => (C i).odds) l (𝓝 P) :=
    tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr (ho x)
  have hi : information (uniform X) P + s ≤ energy ℏ μ B := by
    refine le_of_tendsto_of_tendsto
      ((((continuous_information (uniform X)).tendsto P).comp hp).add hs) hk ?_
    filter_upwards [hd] with i hi
    exact (add_le_add le_rfl hi).trans ((C i).budget (by omega))
  refine ⟨fano hw ?_ ?_ guess,le_sub_iff_add_le.mpr (hi.trans (sheet.bound hg hh))⟩
  · exact fun x y => ge_of_tendsto (ho x y)
      (Eventually.of_forall fun i => ((C i).distribution x).1 y)
  · intro x
    exact tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun y _ => ho x y)
      (tendsto_const_nhds.congr (fun i => ((C i).distribution x).2.symm))

/-- Preparations by local unital channels on the vacuum, including
unitary codes. No lower bound on signal entropy appears in the inputs. -/
theorem unital_readout (hw : 2 ≤ Fintype.card X)
    (hg : 0 < G) (hh : 0 < ℏ) (sheet : Sheet G ℏ μ B)
    (C : ∀ i, Signals X Y (R i)) (hu : ∀ i, (C i).Unital)
    (ho : ∀ x y, Tendsto (fun i => (C i).odds x y) l (𝓝 (P x y)))
    (hk : Tendsto (fun i => (R i).modular) l (𝓝 (energy ℏ μ B))) (guess : Y → X) :
    let ε := error (uniform X) P guess
    log (Fintype.card X) - binEntropy ε - ε * log ((Fintype.card X : ℝ)-1) ≤
      information (uniform X) P ∧
    information (uniform X) P ≤ (area μ B 0 - area μ B 1)/(4*G*ℏ) := by
  simpa only [sub_zero] using corrected_readout hw hg hh sheet C ho hk
    (d := fun _ => 0) (Eventually.of_forall fun i => (C i).shift_nonneg (hu i))
    tendsto_const_nhds guess

end
end LightSheet.NullSlab
