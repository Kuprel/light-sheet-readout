import LightSheet.NullSlab

/-!
# A chiral wave with a nonzero tail

Split a smooth exterior test at zero frequency. Neither part needs to
be introduced by a source on the measurement interval. The jump in the
cut spectrum prevents the positive part from having compact support.
-/
namespace LightSheet.NullFermion
noncomputable section
open Real MeasureTheory Set Filter Topology FourierTransform
open scoped SchwartzMap ComplexConjugate InnerProductSpace

abbrev Test := 𝓢(ℝ, ℂ)

def spec (g : Test) : Test := 𝓕 g

def upper (g : Test) : ℝ → ℂ := (Ioi (0:ℝ)).indicator (spec g)
def lower (g : Test) : ℝ → ℂ := (Iic (0:ℝ)).indicator (spec g)
def wave (f : ℝ → ℂ) : ℝ → ℂ := 𝓕⁻ f

theorem upper_int (g : Test) : Integrable (upper g) :=
  (spec g).integrable.indicator measurableSet_Ioi

theorem lower_int (g : Test) : Integrable (lower g) :=
  (spec g).integrable.indicator measurableSet_Iic

theorem transform_cont {f : ℝ → ℂ} (h : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ h

theorem wave_cont {f : ℝ → ℂ} (h : Integrable f) : Continuous (wave f) := by
  simp_rw [show wave f = (fun x => 𝓕 f (-x)) from funext (Real.fourierInv_eq_fourier_neg f)]
  exact (transform_cont h).comp continuous_neg

theorem split_wave (g : Test) (x : ℝ) :
    wave (upper g) x + wave (lower g) x = g x := by
  have hf : 𝓕⁻ (⇑(spec g)) x = g x := by
    rw [spec,← SchwartzMap.fourierInv_coe,fourierInv_fourier_eq]
  rw [← hf,wave,wave,Real.fourierInv_eq,Real.fourierInv_eq,Real.fourierInv_eq]
  have hi := (Real.fourierIntegral_convergent_iff (f := ⇑(spec g)) (-x)).mpr
    ((spec g).integrable (μ := volume))
  simp only [inner_neg_right,neg_neg] at hi
  simpa only [upper,lower,← integral_indicator measurableSet_Ioi,compl_Ioi,
    ← integral_indicator measurableSet_Iic,Set.indicator_smul] using
    integral_add_compl (s := Ioi (0:ℝ)) measurableSet_Ioi hi

theorem tail (g : Test) (hg : spec g 0 ≠ 0) : ¬HasCompactSupport (wave (upper g)) := by
  intro hc
  have hi := upper_int g
  have hw : Integrable (wave (upper g)) := (wave_cont hi).integrable_of_hasCompactSupport hc
  have hk : Integrable (𝓕 (upper g)) := by
    simpa only [wave,Real.fourierInv_eq_fourier_neg,neg_neg] using
      (show Integrable (fun x => wave (upper g) (-x)) from hw.comp_neg)
  let F := 𝓕 (wave (upper g))
  have ht : Tendsto F (𝓝 0) (𝓝 (F 0)) := (transform_cont hw).continuousAt
  have hp : F =ᶠ[𝓝[>] 0] ⇑(spec g) := by
    filter_upwards [self_mem_nhdsWithin] with ξ hξ
    have he : upper g =ᶠ[𝓝 ξ] ⇑(spec g) :=
      (isOpen_Ioi.eventually_mem hξ).mono fun _ h => indicator_of_mem h _
    exact (hi.fourier_fourierInv_eq hk ((spec g).continuous.continuousAt.congr he.symm)).trans
      he.eq_of_nhds
  have hn : F =ᶠ[𝓝[<] 0] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with ξ hξ
    have he : upper g =ᶠ[𝓝 ξ] fun _ => 0 :=
      (isOpen_Iio.eventually_mem hξ).mono fun _ h => indicator_of_notMem
        (not_lt.mpr (le_of_lt h)) _
    exact (hi.fourier_fourierInv_eq hk (continuousAt_const.congr he.symm)).trans he.eq_of_nhds
  have a := tendsto_nhds_unique ((ht.mono_left nhdsWithin_le_nhds).congr' hp)
    ((spec g).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have b := tendsto_nhds_unique ((ht.mono_left nhdsWithin_le_nhds).congr' hn) tendsto_const_nhds
  exact hg (a.symm.trans b)

end
end LightSheet.NullFermion

/-!
# Choosing a detector strictly inside the slab

A real smooth compactly supported detector overlaps the particle.
The hole overlaps the very same detector, with the opposite amplitude.
The interval is chosen after splitting the packet, before the bit is sent.
-/
namespace LightSheet.NullFermion
noncomputable section
open Real MeasureTheory Set Filter Topology FourierTransform
open scoped ContDiff SchwartzMap ComplexConjugate InnerProductSpace

def realTest (f : ℝ → ℝ) (hc : HasCompactSupport f) (hd : ContDiff ℝ ∞ f) : Test :=
  (hc.smul_right (f' := fun _ => (1:ℂ))).toSchwartzMap (hd.smul contDiff_const)

structure Setup where
  g : Test
  real : ∀ x, conj (g x) = g x
  a : ℝ
  b : ℝ
  width : a < b
  away : Icc a b ⊆ (tsupport g)ᶜ
  detector : Test
  inside : tsupport detector ⊆ Ioo a b
  seen : (∫ x, conj (detector x) * wave (upper g) x) ≠ 0

theorem exists_setup : Nonempty Setup := by
  let f : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let g := realTest f f.hasCompactSupport f.contDiff
  have hc : HasCompactSupport ⇑g := f.hasCompactSupport.smul_right
  have hg : spec g 0 ≠ 0 := by
    have he : spec g 0 = (↑(∫ x, f x) : ℂ) := by
      rw [spec,SchwartzMap.fourier_coe,fourier_eq]
      simp
      change (∫ x, f x • (1:ℂ)) = _
      rw [integral_smul_const,Complex.real_smul,mul_one]
    rw [he]
    exact_mod_cast (f.integral_pos (μ := volume)).ne'
  obtain ⟨x,hx,hg'⟩ := Set.not_subset.mp (show ¬Function.support (wave (upper g)) ⊆
      tsupport g from fun h => tail g hg (.of_support_subset_isCompact hc h))
  obtain ⟨a,b,_,hs,hd⟩ := exists_Icc_mem_subset_of_mem_nhds
    ((isClosed_tsupport g).isOpen_compl.mem_nhds hg')
  have h : x ∈ Ioo a b := by rwa [← interior_Icc,mem_interior_iff_mem_nhds]
  have hw := wave_cont (upper_int g)
  by_contra hn
  have hz : ∀ᵐ y ∂volume, y ∈ Ioo a b → wave (upper g) y = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hw.locallyIntegrable.locallyIntegrableOn _)
    intro k hk hkc hks
    by_contra hne
    refine hn ⟨g,?_,a,b,h.1.trans h.2,hd,realTest k hkc hk,
      (tsupport_smul_subset_left k (fun _ => (1:ℂ))).trans hks,?_⟩
    · intro y
      change conj (f y • (1:ℂ)) = f y • (1:ℂ)
      simp [Complex.real_smul]
    · change (∫ y, conj (k y • (1:ℂ)) * wave (upper g) y) ≠ 0
      simpa only [Complex.real_smul,mul_one,Complex.conj_ofReal] using hne
  have hp := (isOpen_Ioo.inter hw.isOpen_support).measure_pos volume ⟨x,h,hx⟩
  apply hp.ne'
  exact measure_eq_zero_iff_ae_notMem.mpr (hz.mono fun _ e h' => h'.2 (e h'.1))

end
end LightSheet.NullFermion

/-!
# Free Dirac sea on the real null line

Use the Fourier convention exp(2πi ξx) for reconstruction. The
negative frequencies are filled. In the chiral sector the excitation
energy of both a particle and a hole is 2πℏ|ξ|.
-/
namespace LightSheet.NullFermion
noncomputable section
open Real MeasureTheory Set Filter Topology FourierTransform
open scoped SchwartzMap ComplexConjugate InnerProductSpace

abbrev H := Lp ℂ 2 (volume : Measure ℝ)

def particle (g : Test) : H :=
  (show MemLp (upper g) 2 volume from ((spec g).memLp 2 volume).indicator measurableSet_Ioi).toLp (upper g)
def hole (g : Test) : H :=
  (show MemLp (lower g) 2 volume from ((spec g).memLp 2 volume).indicator measurableSet_Iic).toLp (lower g)
def mode (h : Test) : H := (spec h).toLp 2

theorem particle_ae (g : Test) : ⇑(particle g) =ᵐ[volume] upper g :=
  MemLp.coeFn_toLp _
theorem hole_ae (g : Test) : ⇑(hole g) =ᵐ[volume] lower g :=
  MemLp.coeFn_toLp _

theorem overlap (h : Test) {f : ℝ → ℂ} {u : H} (hi : Integrable f) (he : ⇑u =ᵐ[volume] f) :
    ⟪mode h,u⟫_ℂ = ∫ x, conj (h x) * wave f x := by
  rw [L2.inner_def]
  trans ∫ ξ, ⟪spec h ξ,f ξ⟫_ℂ
  · apply integral_congr_ae
    filter_upwards [(spec h).coeFn_toLp 2,he] with ξ hξ h'ξ
    rw [mode,hξ,h'ξ]
  simpa [spec,SchwartzMap.fourier_coe,wave,RCLike.inner_apply,mul_comm (conj _)] using!
    VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip (innerSL ℂ (E := ℂ))
      (L := innerₗ ℝ) continuous_fourierChar continuous_inner (h.integrable (μ := volume)) hi

namespace Setup
variable (D : Setup)

theorem cancel {x : ℝ} (hx : x ∉ tsupport D.g) :
    wave (lower D.g) x = -wave (upper D.g) x := by
  have he := split_wave D.g x
  rw [image_eq_zero_of_notMem_tsupport hx] at he
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans he)

theorem signal : ⟪mode D.detector,particle D.g⟫_ℂ ≠ 0 := by
  rw [overlap _ (upper_int _) (particle_ae _)]
  exact D.seen

theorem opposite {h : Test} (ht : tsupport h ⊆ Ioo D.a D.b) :
    ⟪mode h,hole D.g⟫_ℂ = -⟪mode h,particle D.g⟫_ℂ := by
  rw [overlap _ (upper_int _) (particle_ae _),overlap _ (lower_int _) (hole_ae _),
    ← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport h
  · rw [D.cancel (D.away (Ioo_subset_Icc_self (ht hx))),mul_neg]
  · simp [image_eq_zero_of_notMem_tsupport hx]

theorem nonzero : particle D.g ≠ 0 ∧ hole D.g ≠ 0 ∧ mode D.detector ≠ 0 := by
  have hp := D.signal
  have hm := D.opposite D.inside
  exact ⟨fun h => hp (by rw [h,inner_zero_right]),fun h => hp (by
    rw [h,inner_zero_right,eq_comm,neg_eq_zero] at hm; exact hm),
    fun h => hp (by rw [h,inner_zero_left])⟩
end Setup

end
end LightSheet.NullFermion

/-!
# The vacuum and the occupied subspaces of two Slater states

Work in the covariance formulation of the free complex chiral fermion.
A pure gauge-invariant quasi-free state is specified by its occupied
orthogonal projection. The two changes have rank one, in opposite
spectral subspaces of the same Hamiltonian.
-/
namespace LightSheet.NullFermion
noncomputable section
open Real MeasureTheory Set Filter Topology FourierTransform
open scoped SchwartzMap ComplexConjugate InnerProductSpace

abbrev Op := H →ₗ[ℂ] H

structure Slater (P : Op) : Prop where
  symm : ∀ x y, ⟪P x,y⟫_ℂ = ⟪x,P y⟫_ℂ
  idem : ∀ x, P (P x) = P x

def filled (v : H) : H :=
  ((Lp.memLp v).indicator (measurableSet_Iic (a := (0:ℝ)))).toLp _

theorem filled_ae (v : H) : ⇑(filled v) =ᵐ[volume] (Iic (0:ℝ)).indicator v :=
  MemLp.coeFn_toLp _

def sea : Op where
  toFun := filled
  map_add' v w := by
    apply Lp.ext
    filter_upwards [filled_ae (v+w),Lp.coeFn_add v w,Lp.coeFn_add (filled v) (filled w),
      filled_ae v,filled_ae w] with ξ a b c d e
    rw [a,c,Pi.add_apply,d,e]
    by_cases h : ξ ≤ 0 <;> simp only [indicator,mem_Iic,h,if_true,if_false,b,Pi.add_apply,add_zero]
  map_smul' z v := by
    apply Lp.ext
    simp only [RingHom.id_apply]
    filter_upwards [filled_ae (z • v),Lp.coeFn_smul z v,Lp.coeFn_smul z (filled v),
      filled_ae v] with ξ a b c d
    by_cases h : ξ ≤ 0 <;> simp [a,c,indicator,h,b,d]

theorem sea_ae (v : H) : ⇑(sea v) =ᵐ[volume] (Iic (0:ℝ)).indicator v := filled_ae v

theorem vacuum : Slater sea where
  symm v w := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [sea_ae v,sea_ae w] with ξ a b
    by_cases h : ξ ≤ 0 <;> simp [a,b,indicator,h]
  idem v := by
    apply Lp.ext
    filter_upwards [sea_ae (sea v),sea_ae v] with ξ a b
    by_cases h : ξ ≤ 0 <;> simp [a,b,indicator,h]

theorem empty_particle (g : Test) : sea (particle g) = 0 := by
  apply Lp.ext
  filter_upwards [sea_ae (particle g),particle_ae g] with ξ a b
  by_cases h : ξ ≤ 0
  · simp [a,b,upper,indicator,h,not_lt.mpr h]
  · simp [a,indicator,h]

theorem filled_hole (g : Test) : sea (hole g) = hole g := by
  apply Lp.ext
  filter_upwards [sea_ae (hole g),hole_ae g] with ξ a b
  by_cases h : ξ ≤ 0 <;> simp [a,b,lower,indicator,h]

def ray (u : H) : Op :=
  ((‖u‖ : ℂ)^2)⁻¹ • (InnerProductSpace.rankOne ℂ u u).toLinearMap

theorem ray_apply (u v : H) : ray u v = (⟪u,v⟫_ℂ / (‖u‖:ℂ)^2) • u := by
  simp [ray,InnerProductSpace.rankOne_apply,smul_smul,div_eq_inv_mul]

theorem ray_state {u : H} (hu : u ≠ 0) : Slater (ray u) where
  symm v w := by
    rw [ray_apply,ray_apply,inner_smul_left,inner_smul_right,map_div₀,inner_conj_symm,
      map_pow,Complex.conj_ofReal]
    ring
  idem v := by
    have he : ray u u = u := by
      rw [ray_apply,inner_self_eq_norm_sq_to_K]
      have hz : (‖u‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hu
      change (((‖u‖:ℂ)^2) / (‖u‖:ℂ)^2) • u = u
      rw [div_self (pow_ne_zero 2 hz),one_smul]
    rw [ray_apply u v,map_smul,he]

def occupied (D : Setup) : Bool → Op
  | true => sea + ray (particle D.g)
  | false => sea - ray (hole D.g)

theorem states (D : Setup) (b : Bool) : Slater (occupied D b) := by
  cases b
  · have h := ray_state D.nonzero.2.1
    have h₁ (v) : sea (ray (hole D.g) v) = ray (hole D.g) v := by
      rw [ray_apply,map_smul,filled_hole]
    have h₂ (v) : ray (hole D.g) (sea v) = ray (hole D.g) v := by
      rw [ray_apply,ray_apply,← vacuum.symm,filled_hole]
    constructor
    · intro v w
      simp only [occupied,LinearMap.sub_apply,inner_sub_left,inner_sub_right,vacuum.symm,h.symm]
    · intro v
      simp only [occupied,LinearMap.sub_apply,map_sub,vacuum.idem,h.idem,h₁,h₂,sub_self,sub_zero]
  · have h := ray_state D.nonzero.1
    have h₁ (v) : sea (ray (particle D.g) v) = 0 := by
      rw [ray_apply,map_smul,empty_particle,smul_zero]
    have h₂ (v) : ray (particle D.g) (sea v) = 0 := by
      rw [ray_apply,← vacuum.symm,empty_particle,inner_zero_left,zero_div,zero_smul]
    constructor
    · intro v w
      simp only [occupied,LinearMap.add_apply,inner_add_left,inner_add_right,vacuum.symm,h.symm]
    · intro v
      simp only [occupied,LinearMap.add_apply,map_add,vacuum.idem,h.idem,h₁,h₂,add_zero,zero_add]

end
end LightSheet.NullFermion

/-!
# Equal normalization and finite physical energies

Both packets come from one real test. Their normalizations agree even
though the two projections remove different halves of the spectrum.
All polynomial energy moments exist.
-/
namespace LightSheet.NullFermion
noncomputable section
open Real MeasureTheory Set Filter Topology FourierTransform
open scoped SchwartzMap ComplexConjugate InnerProductSpace

theorem square_integral {f : ℝ → ℂ} {u : H} (he : ⇑u =ᵐ[volume] f) :
    ‖u‖^2 = ∫ ξ, ‖f ξ‖^2 := by
  have h := L2.inner_def (𝕜 := ℂ) u u
  rw [inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,← integral_complex_ofReal]
  refine h.trans (integral_congr_ae ?_)
  filter_upwards [he] with ξ e
  rw [inner_self_eq_norm_sq_to_K,e,Complex.ofReal_pow]
  rfl

theorem spectrum_sym (D : Setup) (ξ : ℝ) : spec D.g (-ξ) = conj (spec D.g ξ) := by
  simp only [spec,SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul,
    smul_eq_mul,← integral_conj,map_mul,D.real,← Complex.exp_conj,Complex.conj_ofReal,
    map_neg,Complex.conj_I,mul_neg,Complex.ofReal_neg,neg_mul]

theorem balanced (D : Setup) : ‖particle D.g‖^2 = ‖hole D.g‖^2 := by
  rw [square_integral (particle_ae _),square_integral (hole_ae _),
    ← integral_neg_eq_self (fun ξ => ‖lower D.g ξ‖^2)]
  apply integral_congr_ae
  have ha : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0 := by simp [ae_iff]
  filter_upwards [ha] with ξ hξ
  rcases lt_or_gt_of_ne hξ with h|h
  · simp [upper,lower,indicator_of_notMem,h.not_gt,not_le.mpr (neg_pos.mpr h)]
  · simp [upper,lower,h,h.le,spectrum_sym]

def finiteEnergy (u : H) :=
  ∀ k : ℕ, Integrable (fun ξ => ‖ξ‖^k * ‖u ξ‖^2)

theorem moments (g : Test) {s : Set ℝ} {u : H}
    (he : ⇑u =ᵐ[volume] s.indicator (spec g)) : finiteEnergy u := by
  intro k
  have hi := ((spec g).integrable_pow_mul volume k).mul_const
    (SchwartzMap.seminorm ℝ 0 0 (spec g))
  refine hi.mono' ?_ ?_
  · exact (measurable_id.norm.pow_const k).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable u).norm.aemeasurable.pow_const 2).aestronglyMeasurable
  filter_upwards [he] with ξ hξ
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖ξ‖^k * ‖u ξ‖^2)]
  rw [hξ, sq,← mul_assoc]
  by_cases h : ξ ∈ s
  · rw [indicator_of_mem h]
    exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ (spec g) ξ) (by positivity)
  · simp only [indicator_of_notMem h,norm_zero,mul_zero]
    exact mul_nonneg (by positivity) (apply_nonneg _ _)

theorem energy (D : Setup) : finiteEnergy (particle D.g) ∧ finiteEnergy (hole D.g) :=
  ⟨moments D.g (s := Ioi 0) (particle_ae _),moments D.g (s := Iic 0) (hole_ae _)⟩

end
end LightSheet.NullFermion

/-!
# Vacuum-subtracted kernels of the particle and the hole

The local stress is calculated from the same occupied projections
as the readout. The smearing identity holds for all Schwartz tests.
In particular it does not use the size of the observed signal.
-/
namespace LightSheet.NullFermion
noncomputable section
open Real MeasureTheory Set Filter Topology FourierTransform
open scoped SchwartzMap ComplexConjugate InnerProductSpace

def packet (D : Setup) (b : Bool) := if b then upper D.g else lower D.g
def orbital (D : Setup) (b : Bool) := if b then particle D.g else hole D.g
def orientation (b : Bool) : ℂ := if b then 1 else -1

def coefficient (D : Setup) (b : Bool) :=
  orientation b / (‖orbital D b‖:ℂ)^2

def kernel (D : Setup) (b : Bool) (x y : ℝ) : ℂ :=
  coefficient D b * wave (packet D b) x * conj (wave (packet D b) y)

theorem smearing (D : Setup) (b : Bool) (h k : Test) :
    ⟪mode h,(occupied D b - sea) (mode k)⟫_ℂ =
      ∫ x, ∫ y, conj (h x) * kernel D b x y * k y := by
  have ht (f : Test) : ⟪mode f,orbital D b⟫_ℂ =
      ∫ x, conj (f x) * wave (packet D b) x := by
    cases b
    · exact overlap f (lower_int _) (hole_ae _)
    · exact overlap f (upper_int _) (particle_ae _)
  have hs : (occupied D b - sea) (mode k) =
      (coefficient D b * conj ⟪mode k,orbital D b⟫_ℂ) • orbital D b := by
    rw [inner_conj_symm]
    cases b
    · change sea (mode k) - ray (hole D.g) (mode k) - sea (mode k) =
        ((-1 : ℂ) / (‖hole D.g‖:ℂ)^2 * ⟪hole D.g,mode k⟫_ℂ) • hole D.g
      rw [sub_right_comm,sub_self,zero_sub,ray_apply,← neg_smul]
      congr 1
      ring
    · change sea (mode k) + ray (particle D.g) (mode k) - sea (mode k) =
        ((1 : ℂ) / (‖particle D.g‖:ℂ)^2 * ⟪particle D.g,mode k⟫_ℂ) • particle D.g
      rw [add_sub_cancel_left,ray_apply]
      congr 1
      ring
  rw [hs,inner_smul_right,ht,ht,← integral_conj]
  have he (x y : ℝ) :
      conj (h x) * kernel D b x y * k y =
      (conj (h x) * wave (packet D b) x) *
        (coefficient D b * conj (conj (k y) * wave (packet D b) y)) := by
    rw [kernel,map_mul,starRingEnd_self_apply]
    ring
  simp only [he,integral_const_mul,integral_mul_const]
  ring

def meanKernel (D : Setup) (x y : ℝ) := (kernel D true x y + kernel D false x y)/2

theorem cancellation (D : Setup) {x y : ℝ} (hx : x ∉ tsupport D.g)
    (hy : y ∉ tsupport D.g) : meanKernel D x y = 0 := by
  have he := congrArg (fun x : ℝ => (x:ℂ)) (balanced D)
  simp only [Complex.ofReal_pow] at he
  simp only [meanKernel,kernel,packet,coefficient,orbital,orientation,if_true,Bool.false_eq_true,
    if_false,D.cancel hx,D.cancel hy,map_neg,he]
  ring

end
end LightSheet.NullFermion

/-!
# Chiral stress by point splitting

In affine coordinate x use −iℏ(∂₁−∂₂)/2 on the subtracted two-point
kernel. Equivalently take the imaginary part at (x+t/2,x−t/2), divide
by t and multiply by ℏ. We prove the limit exists. In fact the
numerator vanishes near every point of the closed slab in each message.
-/
namespace LightSheet.NullFermion
noncomputable section
open Real MeasureTheory Set Filter Topology FourierTransform
open scoped SchwartzMap ComplexConjugate InnerProductSpace

theorem reflected (D : Setup) (x : ℝ) :
    wave (lower D.g) x = conj (wave (upper D.g) x) := by
  simp only [wave,fourierInv_eq',smul_eq_mul,← integral_conj]
  rw [← integral_neg_eq_self]
  apply integral_congr_ae
  have ha : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0 := by simp [ae_iff]
  filter_upwards [ha] with ξ hξ
  have he : lower D.g (-ξ) = conj (upper D.g ξ) := by
    rcases lt_or_gt_of_ne hξ with h|h
    · simp [upper,lower,h.not_gt,not_le.mpr (neg_pos.mpr h)]
    · simp [upper,lower,h,h.le,spectrum_sym]
  rw [he,inner_neg_left,mul_neg,Complex.ofReal_neg,map_mul,← Complex.exp_conj,
    map_mul,Complex.conj_I,Complex.conj_ofReal,mul_neg,neg_mul]

theorem phase (D : Setup) (b : Bool) {x : ℝ} (hx : x ∉ tsupport D.g) :
    conj (wave (packet D b) x) = -wave (packet D b) x := by
  cases b
  · change conj (wave (lower D.g) x) = -wave (lower D.g) x
    rw [reflected,starRingEnd_self_apply,← reflected,D.cancel hx,neg_neg]
  · exact (reflected D x).symm.trans (D.cancel hx)

theorem real_kernel (D : Setup) (b : Bool) {x y : ℝ} (hx : x ∉ tsupport D.g)
    (hy : y ∉ tsupport D.g) : (kernel D b x y).im = 0 := by
  have hc : conj (coefficient D b) = coefficient D b := by
    cases b <;> simp [coefficient,orientation]
  apply Complex.conj_eq_iff_im.mp
  rw [kernel,map_mul,map_mul,hc,starRingEnd_self_apply,phase D b hx,phase D b hy]
  ring

def split (ℏ : ℝ) (K : ℝ → ℝ → ℂ) (x t : ℝ) : ℝ :=
  ℏ * (K (x+t/2) (x-t/2)).im / t

def stress (ℏ : ℝ) (K : ℝ → ℝ → ℂ) (x : ℝ) : ℝ :=
  limUnder (𝓝[≠] 0) (split ℏ K x)

theorem split_zero (D : Setup) (ℏ : ℝ) {x : ℝ} (hx : x ∈ Icc D.a D.b)
    {K : ℝ → ℝ → ℂ} (hK : ∀ y ∉ tsupport D.g, ∀ z ∉ tsupport D.g, (K y z).im = 0) :
    Tendsto (split ℏ K x) (𝓝[≠] 0) (𝓝 0) := by
  have hU := (isClosed_tsupport D.g).isOpen_compl.mem_nhds (D.away hx)
  have h₁ : Tendsto (fun t : ℝ => x+t/2) (𝓝[≠] 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x+t/2) by fun_prop).continuousWithinAt
      (x := 0) (s := {(0:ℝ)}ᶜ) |>.tendsto
  have h₂ : Tendsto (fun t : ℝ => x-t/2) (𝓝[≠] 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x-t/2) by fun_prop).continuousWithinAt
      (x := 0) (s := {(0:ℝ)}ᶜ) |>.tendsto
  apply tendsto_const_nhds.congr'
  filter_upwards [h₁ hU,h₂ hU] with t ht ht'
  rw [split,hK _ ht _ ht',mul_zero,zero_div]

theorem stress_zero (D : Setup) (ℏ : ℝ) {x : ℝ} (hx : x ∈ Icc D.a D.b) :
    Tendsto (split ℏ (meanKernel D) x) (𝓝[≠] 0) (𝓝 0) ∧
    ∀ b, Tendsto (split ℏ (kernel D b) x) (𝓝[≠] 0) (𝓝 0) := by
  exact ⟨split_zero D ℏ hx (fun _ hy _ hz => by rw [cancellation D hy hz,Complex.zero_im]),
    fun b => split_zero D ℏ hx (fun _ hy _ hz => real_kernel D b hy hz)⟩

end
end LightSheet.NullFermion

/-!
# A binary measurement of a smeared fermion mode

For a nonzero test v, measure the occupation of v/‖v‖. Its mean in a
Slater state P is ⟨v,Pv⟩/‖v‖². Detector inefficiency is modelled by
returning a fair coin with probability one half. This keeps the error
strictly positive even if the ideal readout would be perfect.
-/
namespace LightSheet.NullFermion
noncomputable section
open Real MeasureTheory Set Filter Topology FourierTransform
open scoped SchwartzMap ComplexConjugate InnerProductSpace

def count (P : Op) (v : H) := (⟪v,P v⟫_ℂ).re / ‖v‖^2

theorem Slater.bounds {P : Op} (h : Slater P) (v : H) :
    0 ≤ (⟪v,P v⟫_ℂ).re ∧ (⟪v,P v⟫_ℂ).re ≤ ‖v‖^2 := by
  have he : (⟪v,P v⟫_ℂ).re = ‖P v‖^2 := by
    rw [← h.idem v,← h.symm,inner_self_eq_norm_sq_to_K]
    rw [h.idem]
    change (((‖P v‖:ℂ)^2)).re = _
    rw [← Complex.ofReal_pow,Complex.ofReal_re]
  have hsq := norm_sub_sq (𝕜 := ℂ) v (P v)
  change ‖v - P v‖^2 = ‖v‖^2 - 2 * (⟪v,P v⟫_ℂ).re + ‖P v‖^2 at hsq
  exact ⟨he.symm ▸ sq_nonneg _, by linarith [sq_nonneg ‖v-P v‖]⟩

theorem Slater.probability {P : Op} (h : Slater P) {v : H} (hv : v ≠ 0) :
    count P v ∈ Icc (0:ℝ) 1 := by
  have ht := pow_pos (norm_pos_iff.mpr hv) 2
  exact ⟨div_nonneg (h.bounds v).1 ht.le,(div_le_one ht).mpr (h.bounds v).2⟩

theorem ray_expectation (u v : H) :
    ⟪v,ray u v⟫_ℂ = ↑(‖⟪v,u⟫_ℂ‖^2 / ‖u‖^2 : ℝ) := by
  rw [ray_apply,inner_smul_right,div_mul_eq_mul_div,← inner_conj_symm u v,Complex.conj_mul']
  push_cast
  rfl

def click (D : Setup) (b : Bool) := count (occupied D b) (mode D.detector)

theorem contrast (D : Setup) : click D false < click D true := by
  have hp := norm_pos_iff.mpr D.signal
  have h₁ := norm_pos_iff.mpr D.nonzero.1
  have h₂ := norm_pos_iff.mpr D.nonzero.2.1
  have h₃ := norm_pos_iff.mpr D.nonzero.2.2
  simp only [click,count,occupied,LinearMap.add_apply,LinearMap.sub_apply,inner_sub_right,
    inner_add_right,Complex.sub_re,Complex.add_re,ray_expectation,Complex.ofReal_re,
    D.opposite D.inside,norm_neg]
  apply (div_lt_div_iff_of_pos_right (pow_pos h₃ 2)).mpr
  exact (sub_lt_self _ (by positivity)).trans (lt_add_of_pos_right _ (by positivity))

def noisy (D : Setup) (b : Bool) := 1/4 + click D b/2
def read (D : Setup) (b y : Bool) : ℝ := if y then noisy D b else 1-noisy D b

theorem range_noisy (D : Setup) (b : Bool) : noisy D b ∈ Ioo (0:ℝ) 1 := by
  have h : click D b ∈ Icc (0:ℝ) 1 := (states D b).probability D.nonzero.2.2
  unfold noisy
  constructor <;> linarith [h.1,h.2]

theorem law (D : Setup) : (∀ b y, 0 ≤ read D b y) ∧ (∀ b, ∑ y, read D b y = 1) := by
  constructor
  · intro b y
    cases y
    · exact sub_nonneg.mpr (range_noisy D b).2.le
    · exact (range_noisy D b).1.le
  · intro b
    simp [read]

end
end LightSheet.NullFermion

/-!
# A local noisy detector receives information

The bit is chosen uniformly. Occupied means guess the particle,
empty means guess the hole. Keep every run of the experiment.
-/
namespace LightSheet.NullFermion
noncomputable section
open Real MeasureTheory Set Filter Topology FourierTransform
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open Fano

def ε (D : Setup) := error (uniform Bool) (read D) id
def received (D : Setup) := information (uniform Bool) (read D)

theorem error_rate (D : Setup) :
    ε D = 1/2 - (click D true - click D false)/4 := by
  simp [ε,error,uniform,read,noisy,Finset.sum_erase_eq_sub]
  ring

theorem better_than_chance (D : Setup) : 0 < ε D ∧ ε D < 1/2 := by
  have ht := (states D true).probability D.nonzero.2.2
  have hf := (states D false).probability D.nonzero.2.2
  change click D true ∈ Icc (0:ℝ) 1 at ht
  change click D false ∈ Icc (0:ℝ) 1 at hf
  rw [error_rate]
  constructor <;> linarith [ht.2,hf.1,contrast D]

theorem information_strict (D : Setup) :
    0 < log 2 - binEntropy (ε D) - ε D * log (2-1) ∧
    log 2 - binEntropy (ε D) - ε D * log (2-1) ≤ received D := by
  constructor
  · have hn : ε D ≠ 2⁻¹ := by simpa only [one_div] using (better_than_chance D).2.ne
    rw [show (2:ℝ)-1 = 1 by norm_num,log_one,mul_zero,sub_zero]
    exact sub_pos.mpr (binEntropy_lt_log_two.mpr hn)
  · have h := fano (by simp : 2 ≤ Fintype.card Bool) (law D).1 (law D).2 id
    simpa [received,ε] using h

end
end LightSheet.NullFermion

/-!
# A counterexample with a detector confined to a light sheet

The free chiral channel is in the zero transverse momentum mode
on unit transverse area. The incoming particle and hole are global
finite-energy packets. Only the receiver is restricted to the slab.
The transverse measure can be any probability measure. The optical
equations here are the first variation used in the null-slab bound.

The classical lower bound holds. Without a preparation restriction
the proposed upper bound fails even with a strictly contracting sheet.
-/
namespace LightSheet.NullFermion
noncomputable section
open Real MeasureTheory Set Filter Topology FourierTransform
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open NullSlab

def coord (D : Setup) (s : ℝ) := D.a + (D.b-D.a)*s

theorem slab (D : Setup) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    coord D s ∈ Icc D.a D.b := by
  unfold coord
  constructor <;> nlinarith [D.width,hs.1,hs.2]

/-- Affine reparametrization contributes the square of the interval
length to the null-null component. The initial expansion is −δ. -/
def pencil (D : Setup) (ℏ δ : ℝ) : Pencil where
  A s := 1-δ*s
  θ _ := -δ
  T s := (D.b-D.a)^2 * stress ℏ (meanKernel D) (coord D s)

theorem no_source (D : Setup) (ℏ δ : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (pencil D ℏ δ).T s = 0 := by
  simp only [pencil,stress,(stress_zero D ℏ (slab D hs)).1.limUnder_eq,mul_zero]

theorem optics (D : Setup) (G ℏ : ℝ) {δ : ℝ} (hd : 0 ≤ δ) : Focusing G (pencil D ℏ δ) where
  area s _ := by
    simpa [pencil] using (((hasDerivAt_id' s).const_mul δ).const_sub 1)
  ray s hs := by
    rw [no_source D ℏ δ hs,mul_zero]
    exact hasDerivAt_const s (-δ)
  stress := by
    refine IntervalIntegrable.congr ?_ (intervalIntegrable_const (c := (0:ℝ)))
    rw [uIoc_of_le zero_le_one]
    exact fun s hs => (no_source D ℏ δ (Ioc_subset_Icc_self hs)).symm
  contracting _ _ := neg_nonpos.mpr hd

variable {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]

def loss (D : Setup) (ℏ δ : ℝ) :=
  area μ (fun _ => pencil D ℏ δ) 0 - area μ (fun _ => pencil D ℏ δ) 1

theorem geometry (D : Setup) (G ℏ : ℝ) {δ : ℝ} (hd : 0 ≤ δ) :
    Sheet G ℏ μ (fun _ => pencil D ℏ δ) ∧ loss μ D ℏ δ = δ := by
  refine ⟨⟨Eventually.of_forall (fun _ => optics D G ℏ hd),integrable_const _,
    integrable_const _,integrable_const _⟩,?_⟩
  simp [loss,area,pencil]

/-- Arbitrarily small strictly positive area loss. Every probability
and the decoding error are computed from the very same pair of states
that sources the light sheet. -/
theorem counterexample {G ℏ η : ℝ} (hg : 0 < G) (hh : 0 < ℏ) (ht : 0 < η) :
    ∃ (D : Setup) (δ : ℝ), 0 < δ ∧ δ < min 1 η ∧
      (∀ b, Slater (occupied D b) ∧ finiteEnergy (orbital D b)) ∧
      tsupport D.detector ⊆ Ioo D.a D.b ∧
      Sheet G ℏ μ (fun _ => pencil D ℏ δ) ∧ loss μ D ℏ δ = δ ∧
      (∀ b y, 0 ≤ read D b y) ∧ (∀ b, ∑ y, read D b y = 1) ∧
      0 < ε D ∧ ε D < 1/2 ∧
      log 2 - binEntropy (ε D) - ε D * log (2-1) ≤ received D ∧
      loss μ D ℏ δ / (4*G*ℏ) < received D := by
  obtain ⟨D⟩ := exists_setup
  obtain ⟨hl,hu⟩ := information_strict D
  have hi := hl.trans_le hu
  obtain ⟨δ,hd,hδ⟩ := exists_between (show 0 < min (min 1 η) (received D*(4*G*ℏ)) by
    positivity)
  obtain ⟨hx,hy⟩ := lt_min_iff.mp hδ
  obtain ⟨hs,ha⟩ := geometry μ D G ℏ hd.le
  refine ⟨D,δ,hd,hx,fun b => ⟨states D b,?_⟩,D.inside,hs,ha,(law D).1,(law D).2,
    (better_than_chance D).1,(better_than_chance D).2,hu,?_⟩
  · cases b
    · exact (energy D).2
    · exact (energy D).1
  · rw [ha]
    exact (div_lt_iff₀ (by positivity)).mpr hy

end
end LightSheet.NullFermion
