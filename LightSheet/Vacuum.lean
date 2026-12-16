import LightSheet.Packets
import LightSheet.Optics

/-!
# The vacuum as a projection on position-space smearings

Identify the inverse Fourier integral for an integrable L² vector by
testing against smooth compactly supported functions. No smoothness
of the frequency cut is required.
-/
namespace LightSheet.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open FourierTransform
open NullFermion (H sea vacuum)
open scoped SchwartzMap

def filled (f : H) : H := 𝓕⁻ (sea (𝓕 f))

theorem filled_inner (u w : H) : ⟪u,filled w⟫_ℂ = ⟪𝓕 u,sea (𝓕 w)⟫_ℂ := by
  rw [← Lp.inner_fourier_eq u (filled w),filled,fourier_fourierInv_eq]

theorem filled_sym (u w : H) : ⟪filled u,w⟫_ℂ = ⟪u,filled w⟫_ℂ := by
  rw [filled_inner,← Lp.inner_fourier_eq (filled u) w,filled,fourier_fourierInv_eq,vacuum.symm]

theorem filled_idem (f : H) : filled (filled f) = filled f := by
  rw [filled,filled,fourier_fourierInv_eq,vacuum.idem]

theorem filled_add (u w : H) : filled (u+w) = filled u + filled w := by
  simp [filled]

theorem filled_smul (c : ℂ) (u : H) : filled (c • u) = c • filled u := by
  simp [filled]

theorem inverse_ae {k : ℝ → ℂ} (hi : Integrable k) {u : H} (hu : ⇑u =ᵐ[volume] k) :
    ⇑(𝓕⁻ u : H) =ᵐ[volume] NullFermion.wave k := by
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
    (NullFermion.wave_cont hi).locallyIntegrable
  intro g hg hc
  have he : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
  have hd : ContDiff ℝ (↑(⊤ : ℕ∞)) (Complex.ofRealCLM ∘ g) := by fun_prop
  let t := he.toSchwartzMap hd
  have ho := NullFermion.overlap t hi hu
  have hl : NullFermion.mode t = 𝓕 (t.toLp 2 volume) := (SchwartzMap.toLp_fourier_eq t).symm
  have hw : ⟪𝓕 (t.toLp 2 volume),u⟫_ℂ = ⟪t.toLp 2 volume, 𝓕⁻ u⟫_ℂ := by
    rw [← Lp.inner_fourier_eq (t.toLp 2 volume) (𝓕⁻ u),fourier_fourierInv_eq]
  rw [hl,hw,L2.inner_def] at ho
  have tg (x : ℝ) : t x = (g x : ℂ) := rfl
  trans ∫ x, ⟪(t.toLp 2 volume) x,(𝓕⁻ u : H) x⟫_ℂ
  · apply integral_congr_ae
    filter_upwards [t.coeFn_toLp 2 volume] with x hx
    rw [hx,tg,RCLike.inner_apply,Complex.conj_ofReal,mul_comm,Complex.real_smul]
  rw [ho]
  simp only [tg,Complex.conj_ofReal,Complex.real_smul]

end
end LightSheet.LocalReset

/-!
# Finite mode representations of the canonical anticommutation relations

Add one two-dimensional factor at a time. The sign on the second
diagonal block makes old generators anticommute with the new one.
The vacuum functional is evaluation in the upper block. The position
of the off-diagonal block selects an occupied or an empty orbital.
-/
namespace LightSheet.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open FourierTransform
open NullFermion (H sea vacuum)
open scoped SchwartzMap

structure Rep where
  A : Type
  [ring : Ring A]
  [starRing : StarRing A]
  [alg : Algebra ℂ A]
  [sm : StarModule ℂ A]
  ω : A →ₗ[ℂ] ℂ
  unit : ω 1 = 1
  pos : ∀ X : A, ∃ t : ℝ, 0 ≤ t ∧ ω (star X * X) = t
  create : H →ₗ[ℂ] A

attribute [instance] Rep.ring Rep.starRing Rep.alg Rep.sm

abbrev Block (A : Type*) := Matrix (Fin 2) (Fin 2) A
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

def step (b : Bool) (X : A) (u : ℂ) : Block A :=
  if b then !![X,u • (1:A);0,-X] else !![X,0;u • (1:A),-X]

theorem step_star (b : Bool) (X : A) (u : ℂ) :
    star (step b X u) = step (!b) (star X) (conj u) := by
  ext i j
  cases b <;> fin_cases i <;> fin_cases j <;> simp [step,Matrix.star_apply,star_smul]

omit [StarRing A] [StarModule ℂ A] in
theorem step_car (b : Bool) (X Y : A) (u v : ℂ) :
    step b X u * step (!b) Y v + step (!b) Y v * step b X u =
      !![X*Y+Y*X+(u*v) • (1:A),0;0,X*Y+Y*X+(u*v) • (1:A)] := by
  ext i j
  simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two]
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp [step,smul_smul,mul_comm v u] <;> abel

omit [StarRing A] [StarModule ℂ A] in
theorem step_anti (b : Bool) (X Y : A) (u v : ℂ) (h : X*Y+Y*X=0) :
    step b X u * step b Y v + step b Y v * step b X u = 0 := by
  ext i j
  simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two]
  cases b <;> fin_cases i <;> fin_cases j <;> simp [step,h]

theorem step_top (b : Bool) (X Y : A) (u v : ℂ) :
    (step b X u * star (step b Y v)) 0 0 =
      X * star Y + (if b then u * conj v else 0) • (1:A) := by
  rw [step_star,Matrix.mul_apply,Fin.sum_univ_two]
  cases b <;> simp [step,smul_smul,mul_comm u]

def baseRep : Rep where
  A := ℂ
  ω := LinearMap.id
  unit := rfl
  pos z := ⟨Complex.normSq z,Complex.normSq_nonneg _,by
    simp [Complex.normSq_eq_conj_mul_self]⟩
  create := 0

def extendRep (M : Rep) (b : Bool) (row : H →ₗ[ℂ] ℂ) : Rep where
  A := Block M.A
  ω := { toFun := fun Z => M.ω (Z 0 0)
         map_add' := by intros; simp
         map_smul' := by intros; simp }
  unit := by simp [M.unit]
  pos X := by
    obtain ⟨s,hs,he⟩ := M.pos (X 0 0)
    obtain ⟨t,ht,hf⟩ := M.pos (X 1 0)
    refine ⟨s+t,add_nonneg hs ht,?_⟩
    simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply,he,hf]
  create := {
    toFun := fun x => step b (M.create x) (row x)
    map_add' := by
      intro u v
      ext i j
      cases b <;> fin_cases i <;> fin_cases j <;> simp [step,add_smul,add_comm]
    map_smul' := by
      intro z u
      ext i j
      cases b <;> fin_cases i <;> fin_cases j <;> simp [step,smul_smul] }

end
end LightSheet.LocalReset

/-!
# Exact finite restrictions of the continuum vacuum

Use the span of the filled and empty parts of all requested vectors.
Each finite test uses exact matrix elements of the same infinite
projection. No lattice approximation or assumption on the two
vacuum contractions enters this construction.
-/
namespace LightSheet.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open FourierTransform
open NullFermion (H sea vacuum)
open scoped SchwartzMap

abbrev Form := H → H → ℂ

structure Matches (M : Rep) (g p : Form) : Prop where
  anti : ∀ u v, M.create u * M.create v + M.create v * M.create u = 0
  car : ∀ u v, M.create v * star (M.create u) + star (M.create u) * M.create v =
    g u v • (1:M.A)
  pair : ∀ u v, M.ω (M.create v * star (M.create u)) = p u v

theorem trivial_matches : Matches baseRep 0 0 := by
  constructor
  · intro _ _
    change (0:ℂ) * 0 + 0 * 0 = 0
    simp
  · intro _ _
    change (0:ℂ) * star 0 + star 0 * 0 = (0:ℂ) • (1:ℂ)
    simp
  · intro _ _
    change (0:ℂ) * star 0 = 0
    simp

theorem Matches.extend {M : Rep} {g p : Form} (h : Matches M g p)
    (b : Bool) (row : H →ₗ[ℂ] ℂ) :
    Matches (extendRep M b row)
      (fun u v => row v * conj (row u) + g u v)
      (fun u v => (if b then row v * conj (row u) else 0) + p u v) := by
  constructor
  · exact fun u v => step_anti b _ _ _ _ (h.anti u v)
  · intro u v
    change step b (M.create v) (row v) * star (step b (M.create u) (row u)) +
      star (step b (M.create u) (row u)) * step b (M.create v) (row v) =
      (row v * conj (row u) + g u v) • (1:Block M.A)
    rw [step_star,step_car,h.car]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [add_smul,add_comm]
  · intro u v
    change M.ω ((step b (M.create v) (row v) * star (step b (M.create u) (row u))) 0 0) = _
    rw [step_top,map_add,map_smul,M.unit,h.pair,smul_eq_mul,mul_one,add_comm]

theorem sum_rep {ι : Type} (s : Finset ι) (row : ι → H →ₗ[ℂ] ℂ) (occ : ι → Bool) :
    ∃ M : Rep, Matches M (fun u v => ∑ i ∈ s, row i v * conj (row i u))
      (fun u v => ∑ i ∈ s, if occ i then row i v * conj (row i u) else 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨baseRep,by simpa using (show Matches baseRep (fun _ _ => 0) (fun _ _ => 0) from trivial_matches)⟩
  | @insert i s hi ih =>
    obtain ⟨M,h⟩ := ih
    exact ⟨_,by simpa only [Finset.sum_insert hi] using h.extend (occ i) (row i)⟩

def vacuumPair (u v : H) := ⟪u,filled v⟫_ℂ

structure VacuumOn (M : Rep) (S : Set H) : Prop where
  anti : ∀ u v, M.create u * M.create v + M.create v * M.create u = 0
  car : ∀ u ∈ S, ∀ v ∈ S, M.create v * star (M.create u) + star (M.create u) * M.create v =
    ⟪u,v⟫_ℂ • (1:M.A)
  pair : ∀ u ∈ S, ∀ v ∈ S, M.ω (M.create v * star (M.create u)) = vacuumPair u v

def projection : H →ₗ[ℂ] H where
  toFun := filled
  map_add' := filled_add
  map_smul' := filled_smul

theorem rows (S : Set H) (hs : S.Finite) (P : H →ₗ[ℂ] H) :
    ∃ (n : ℕ) (r : Fin n → H →ₗ[ℂ] ℂ), ∀ u ∈ S, ∀ v ∈ S,
      ∑ i, r i v * conj (r i u) = ⟪P u,P v⟫_ℂ := by
  let V := Submodule.span ℂ (P '' S)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (hs.image P)
  let B := stdOrthonormalBasis ℂ V
  let r := fun i => (innerSL ℂ (B i : H)).toLinearMap.comp P
  have hv (u : H) (hu : u ∈ S) : P u ∈ V :=
    Submodule.subset_span (mem_image_of_mem P hu)
  refine ⟨_,r,fun u hu v hw => ?_⟩
  refine Eq.trans ?_ (B.sum_inner_mul_inner ⟨P u,hv u hu⟩ ⟨P v,hv v hw⟩)
  apply Finset.sum_congr rfl
  intro i _
  change ⟪(B i:H),P v⟫_ℂ * conj ⟪(B i:H),P u⟫_ℂ = ⟪P u,(B i:H)⟫_ℂ * ⟪(B i:H),P v⟫_ℂ
  rw [inner_conj_symm,mul_comm]

theorem finite_vacuum (S : Set H) (hs : S.Finite) : ∃ M : Rep, VacuumOn M S := by
  obtain ⟨n,r,hr⟩ := rows S hs projection
  obtain ⟨m,t,ht⟩ := rows S hs (LinearMap.id - projection)
  let w : Fin n ⊕ Fin m → H →ₗ[ℂ] ℂ := Sum.elim r t
  let b : Fin n ⊕ Fin m → Bool := Sum.elim (fun _ => true) (fun _ => false)
  obtain ⟨M,h⟩ := sum_rep Finset.univ w b
  have hf (u v : H) : ⟪filled u,filled v⟫_ℂ = ⟪u,filled v⟫_ℂ := by rw [filled_sym,filled_idem]
  refine ⟨M,h.anti,?_,?_⟩
  · intro u hu v hv
    rw [h.car,Fintype.sum_sum_type]
    simp only [w,Sum.elim_inl,Sum.elim_inr,hr u hu v hv,ht u hu v hv,
      LinearMap.sub_apply,LinearMap.id_apply,projection,LinearMap.coe_mk,AddHom.coe_mk,
      inner_sub_left,inner_sub_right,hf,filled_sym]
    congr 1
    abel
  · intro u hu v hv
    rw [h.pair,Fintype.sum_sum_type]
    simp only [w,b,Sum.elim_inl,Sum.elim_inr,↓reduceIte,Bool.false_eq_true,
      Finset.sum_const_zero,add_zero,hr u hu v hv]
    exact hf _ _

end
end LightSheet.LocalReset

/-!
# Bounded families of finite-mode operators

For a finite set of tests take its exact vacuum representation. We
will identify two families if they agree on all sufficiently large
sets of tests. The bounds here ensure that expectations have finite
limits along any ultrafilter refining that order.
-/
namespace LightSheet.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open FourierTransform
open NullFermion (H sea vacuum)
open scoped SchwartzMap

namespace Family

abbrev Index := Finset H

def model (i : Index) : Rep := (finite_vacuum i i.finite_toSet).choose

theorem represents (i : Index) : VacuumOn (model i) i :=
  (finite_vacuum i i.finite_toSet).choose_spec

abbrev Operators := ∀ i, (model i).A

def sq (M : Rep) (x : M.A) := (M.ω (star x * x)).re

theorem sq_pos (M : Rep) (x : M.A) : 0 ≤ sq M x := by
  obtain ⟨t,ht,h⟩ := M.pos x
  rwa [sq,h,Complex.ofReal_re]

theorem sq_add (M : Rep) (x y : M.A) :
    sq M (x+y) ≤ 2 * sq M x + 2 * sq M y := by
  have h := sq_pos M (x-y)
  simp only [sq,star_add,star_sub,add_mul,mul_add,sub_mul,mul_sub,map_add,map_sub,
    Complex.add_re,Complex.sub_re] at h ⊢
  linarith

theorem sq_scale (M : Rep) (x : M.A) (r : ℂ) :
    sq M (r • x) = Complex.normSq r * sq M x := by
  simp only [sq,star_smul,smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul,← mul_assoc,
    Complex.star_def]
  rw [mul_comm r,← Complex.normSq_eq_conj_mul_self,Complex.re_ofReal_mul]

theorem sq_car (M : Rep) (x z : M.A) (r : ℂ)
    (h : x*star x + star x*x = r • (1:M.A)) :
    sq M (x*z) + sq M (star x*z) = r.re * sq M z := by
  have he := congrArg (fun t => M.ω (star z * t * z)) h
  obtain ⟨a,_,ha⟩ := M.pos z
  simp only [add_mul,mul_add,map_add,mul_smul_comm,smul_mul_assoc,mul_one,map_smul,
    smul_eq_mul,mul_assoc,ha] at he
  rw [add_comm] at he
  simp only [sq,star_mul,star_star,mul_assoc,← Complex.add_re,he,ha,Complex.mul_re,
    Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero]

def controlled (X : Operators) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ z : (model i).A,
    sq (model i) (X i * z) ≤ C * sq (model i) z

theorem controlled.add {X Y : Operators} (h : controlled X) (k : controlled Y) :
    controlled (X+Y) := by
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨D,hd,k⟩ := k
  refine ⟨2*C+2*D,by positivity,?_⟩
  filter_upwards [h,k] with i hi ki
  intro z
  rw [Pi.add_apply,add_mul]
  apply (sq_add _ _ _).trans
  linarith [hi z,ki z]

theorem controlled.mul {X Y : Operators} (h : controlled X) (k : controlled Y) :
    controlled (X*Y) := by
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨D,hd,k⟩ := k
  refine ⟨C*D,mul_nonneg hc hd,?_⟩
  filter_upwards [h,k] with i hi ki
  intro z
  rw [Pi.mul_apply,mul_assoc,mul_assoc C]
  exact (hi _).trans (mul_le_mul_of_nonneg_left (ki z) hc)

theorem scalar (r : ℂ) : controlled (algebraMap ℂ Operators r) := by
  refine ⟨Complex.normSq r,Complex.normSq_nonneg r,Eventually.of_forall fun i z => ?_⟩
  rw [Algebra.algebraMap_eq_smul_one,Pi.smul_apply,Pi.one_apply,smul_mul_assoc,one_mul,
    sq_scale]

def bounded : StarSubalgebra ℂ Operators where
  carrier := {X | controlled X ∧ controlled (star X)}
  mul_mem' {x y} hx hy := ⟨hx.1.mul hy.1,by rw [star_mul]; exact hy.2.mul hx.2⟩
  add_mem' {x y} hx hy := ⟨hx.1.add hy.1,by rw [star_add]; exact hx.2.add hy.2⟩
  algebraMap_mem' r := ⟨scalar r,by rw [← algebraMap_star_comm]; exact scalar _⟩
  star_mem' {x} hx := ⟨hx.2,by rw [star_star]; exact hx.1⟩

theorem contains (u : H) : ∀ᶠ i : Index in atTop, u ∈ i := by
  filter_upwards [eventually_ge_atTop ({u} : Index)] with i hi
  exact hi (Finset.mem_singleton_self u)

theorem mode_mem (u : H) : (fun i => (model i).create u) ∈ bounded := by
  have hr : 0 ≤ (⟪u,u⟫_ℂ).re := inner_self_nonneg (𝕜 := ℂ) (x := u)
  constructor
  · refine ⟨_,hr,?_⟩
    filter_upwards [contains u] with i hi
    intro z
    exact (le_add_of_nonneg_right (sq_pos _ _)).trans_eq
      (sq_car _ _ z _ ((represents i).car u hi u hi))
  · refine ⟨_,hr,?_⟩
    filter_upwards [contains u] with i hi
    intro z
    exact (le_add_of_nonneg_left (sq_pos _ _)).trans_eq
      (sq_car _ _ z _ ((represents i).car u hi u hi))

def creator : H →ₗ[ℂ] bounded where
  toFun u := ⟨_,mode_mem u⟩
  map_add' u v := Subtype.ext (funext fun i => map_add (model i).create u v)
  map_smul' r u := Subtype.ext (funext fun i => map_smul (model i).create r u)

end Family

end
end LightSheet.LocalReset

/-!
# A single positive normalized expectation

Compactness of a closed bounded real interval gives limits of
positive squares along one fixed ultrafilter. Polarization gives
the expectation of every element of the algebra.
-/
namespace LightSheet.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open FourierTransform
open NullFermion (H sea vacuum)
open scoped SchwartzMap

namespace Family

def refining := Ultrafilter.of (atTop : Filter Index)

theorem large {p : Index → Prop} (h : ∀ᶠ i in atTop, p i) :
    ∀ᶠ i in (refining : Filter Index), p i :=
  h.filter_mono (Ultrafilter.of_le _)

def eval (x : bounded) (i : Index) := (model i).ω (x.val i)

theorem square_limit (x : bounded) :
    ∃ a : ℝ, 0 ≤ a ∧ Tendsto (eval (star x * x)) (refining : Filter Index) (𝓝 (a:ℂ)) := by
  obtain ⟨C,_,hc⟩ := (show controlled x.val from x.property.1)
  let f := fun i => sq (model i) (x.val i)
  have hb : ∀ᶠ i in (refining : Filter Index), f i ∈ Icc 0 C := by
    filter_upwards [large hc] with i hi
    refine ⟨sq_pos _ _,?_⟩
    have h1 : sq (model i) 1 = 1 := by simp [sq,(model i).unit]
    simpa only [h1,mul_one] using hi 1
  have he : (↑(Ultrafilter.map f refining) : Filter ℝ) ≤ 𝓟 (Icc 0 C) := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    exact hb
  obtain ⟨a,ha,ht⟩ := isCompact_iff_ultrafilter_le_nhds.mp isCompact_Icc _ he
  rw [Ultrafilter.coe_map] at ht
  refine ⟨a,ha.1,(Complex.continuous_ofReal.continuousAt.tendsto.comp
    (show Tendsto f (refining : Filter Index) (𝓝 a) from ht)).congr' ?_⟩
  apply Eventually.of_forall
  intro i
  obtain ⟨t,_,he⟩ := (model i).pos (x.val i)
  change ((sq (model i) (x.val i) : ℝ) : ℂ) = (model i).ω (star (x.val i) * x.val i)
  rw [sq,he,Complex.ofReal_re]

theorem polarization (M : Rep) (x : M.A) :
    let q := fun y => M.ω (star y * y)
    (q (1+x) - q (1-x) - Complex.I *
      (q (1 + Complex.I • x) - q (1 - Complex.I • x))) / 4 = M.ω x := by
  have aux (y : M.A) :
      M.ω (star (1+y) * (1+y)) - M.ω (star (1-y) * (1-y)) =
        2 * (M.ω y + M.ω (star y)) := by
    simp only [star_add,star_sub,star_one,add_mul,mul_add,sub_mul,mul_sub,
      one_mul,mul_one,map_add,map_sub]
    ring
  dsimp only
  rw [aux,aux,star_smul,Complex.star_def,Complex.conj_I,map_smul,map_smul,smul_eq_mul,
    smul_eq_mul]
  linear_combination -(M.ω x - M.ω (star x))/2 * Complex.I_sq

def value (x : bounded) := limUnder (refining : Filter Index) (eval x)

theorem converges (x : bounded) :
    Tendsto (eval x) (refining : Filter Index) (𝓝 (value x)) := by
  obtain ⟨_,_,hp⟩ := square_limit (1+x)
  obtain ⟨_,_,hm⟩ := square_limit (1-x)
  obtain ⟨_,_,hi⟩ := square_limit (1 + Complex.I • x)
  obtain ⟨_,_,hj⟩ := square_limit (1 - Complex.I • x)
  have h := ((hp.sub hm).sub ((hi.sub hj).const_mul Complex.I)).div_const 4
  have he := h.congr' (f₂ := eval x) (Eventually.of_forall fun i =>
    polarization (model i) (x.val i))
  rw [value,he.limUnder_eq]
  exact he

theorem exact_value {x : bounded} {a : ℂ} (h : ∀ᶠ i in atTop, eval x i = a) :
    value x = a := tendsto_nhds_unique (converges x)
      (tendsto_const_nhds.congr' ((large h).mono fun _ hi => hi.symm))

def expectation : bounded →ₗ[ℂ] ℂ where
  toFun := value
  map_add' x y := tendsto_nhds_unique (converges _) (((converges x).add (converges y)).congr'
    (Eventually.of_forall fun i => (map_add (model i).ω (x.val i) (y.val i)).symm))
  map_smul' z x := tendsto_nhds_unique (converges _) (((converges x).const_smul z).congr'
    (Eventually.of_forall fun i => (map_smul (model i).ω z (x.val i)).symm))

end Family

end
end LightSheet.LocalReset

/-!
# One field algebra for all continuum tests

Identify families that agree once a sufficiently large finite
set of modes has been included. This makes the canonical
anticommutators exact for every pair of vectors in L². The same
normalized positive functional works for all observables.
-/
namespace LightSheet.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open FourierTransform
open NullFermion (H sea vacuum)
open scoped SchwartzMap

namespace Family

def agree : RingCon bounded where
  r x y := ∀ᶠ i in atTop, x.val i = y.val i
  iseqv := {
    refl := fun _ => Eventually.of_forall fun _ => rfl
    symm := fun h => h.mono fun _ hi => hi.symm
    trans := fun h k => (h.and k).mono fun _ hi => hi.1.trans hi.2 }
  mul' := fun h k => (h.and k).mono fun _ hi => congrArg₂ (· * ·) hi.1 hi.2
  add' := fun h k => (h.and k).mono fun _ hi => congrArg₂ (· + ·) hi.1 hi.2

abbrev FieldAlg := agree.Quotient
def includeOp := agree.mkₐ ℂ

theorem onto : Function.Surjective includeOp := RingCon.mkₐ_surjective agree

instance : StarRing FieldAlg where
  star := Quotient.lift (fun x : bounded => includeOp (star x)) fun x y h =>
    agree.eq.mpr (show ∀ᶠ i in atTop, star (x.val i) = star (y.val i) from
      (show ∀ᶠ i in atTop, x.val i = y.val i from h).mono fun _ hi => congrArg star hi)
  star_involutive x := by
    obtain ⟨x,rfl⟩ := onto x
    exact congrArg includeOp (star_star x)
  star_mul x y := by
    obtain ⟨x,rfl⟩ := onto x
    obtain ⟨y,rfl⟩ := onto y
    exact congrArg includeOp (star_mul x y)
  star_add x y := by
    obtain ⟨x,rfl⟩ := onto x
    obtain ⟨y,rfl⟩ := onto y
    exact congrArg includeOp (star_add x y)

theorem inc_star (x : bounded) : star (includeOp x) = includeOp (star x) := rfl

instance : StarModule ℂ FieldAlg where
  star_smul r x := by
    obtain ⟨x,rfl⟩ := onto x
    rw [← map_smul,inc_star,star_smul,map_smul,inc_star]

theorem respect (x y : bounded) (h : agree x y) : expectation x = expectation y := by
  have he : ∀ᶠ i in atTop, x.val i = y.val i := h
  exact tendsto_nhds_unique ((converges x).congr' (f₂ := eval y)
    ((large he).mono fun i hi => congrArg (model i).ω hi)) (converges y)

def state : FieldAlg →ₗ[ℂ] ℂ where
  toFun := Quotient.lift expectation respect
  map_add' x y := by
    obtain ⟨x,rfl⟩ := onto x
    obtain ⟨y,rfl⟩ := onto y
    exact map_add expectation x y
  map_smul' r x := by
    obtain ⟨x,rfl⟩ := onto x
    rw [← map_smul]
    exact map_smul expectation r x

theorem state_inc (x : bounded) : state (includeOp x) = value x := rfl

def continuum : Rep where
  A := FieldAlg
  ω := state
  unit := by
    rw [← map_one includeOp,state_inc]
    exact exact_value (Eventually.of_forall fun i => (model i).unit)
  pos x := by
    obtain ⟨x,rfl⟩ := onto x
    obtain ⟨a,ha,he⟩ := square_limit x
    rw [inc_star,← map_mul,state_inc]
    exact ⟨a,ha,he.limUnder_eq⟩
  create := includeOp.toLinearMap.comp creator

theorem full_vacuum : VacuumOn continuum univ := by
  constructor
  · intro u v
    change includeOp (creator u) * includeOp (creator v) +
      includeOp (creator v) * includeOp (creator u) = 0
    rw [← map_mul includeOp,← map_mul includeOp,← map_add includeOp,← map_zero includeOp]
    apply agree.eq.mpr
    exact Eventually.of_forall fun i => (represents i).anti u v
  · intro u _ v _
    change includeOp (creator v) * star (includeOp (creator u)) +
      star (includeOp (creator u)) * includeOp (creator v) = ⟪u,v⟫_ℂ • (1 : FieldAlg)
    rw [inc_star,← map_mul includeOp,← map_mul includeOp,← map_add includeOp,← map_one includeOp,← map_smul]
    apply agree.eq.mpr
    filter_upwards [contains u,contains v] with i hu hv
    exact (represents i).car _ hu _ hv
  · intro u _ v _
    change state (includeOp (creator v) * star (includeOp (creator u))) = _
    rw [inc_star,← map_mul,state_inc]
    apply exact_value
    filter_upwards [contains u,contains v] with i hu hv
    exact (represents i).pair _ hu _ hv

end Family

end
end LightSheet.LocalReset

/-!
# The two output states of the same local fermion gate

Restrict the continuum covariance to any finite family of test
vectors, including the reset mode. We obtain a normalized positive
matrix functional both before and after discarding the auxiliary
mode. These are exact realisations for every finite family.
-/
namespace LightSheet.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open FourierTransform
open NullFermion (H sea vacuum)
open scoped SchwartzMap

def rest (f u : H) := u - ⟪f,u⟫_ℂ • f

def prepared (f : H) (b : Bool) (u v : H) :=
  vacuumPair (rest f u) (rest f v) + ⟪f,v⟫_ℂ * ⟪u,f⟫_ℂ * (if b then 1 else 0)

theorem rest_perp {f : H} (hf : ⟪f,f⟫_ℂ = 1) (u : H) : ⟪f,rest f u⟫_ℂ = 0 := by
  rw [rest,inner_sub_right,inner_smul_right,hf,mul_one,sub_self]

def lowerOp (M : Rep) (f : H) := star (M.create f)

namespace VacuumOn
variable {M : Rep} {S : Set H} {f u v : H} (h : VacuumOn M S)
include h

theorem mode (hf : f ∈ S) (hn : ⟪f,f⟫_ℂ = 1) : Mode (lowerOp M f) := by
  have h₁ := h.anti f f
  have h₂ := h.car f hf f hf
  rw [hn,one_smul] at h₂
  have hz : M.create f * M.create f = 0 := by
    have h₃ := congrArg (fun z => (1/2:ℂ) • z) h₁
    rw [smul_zero] at h₃
    refine Eq.trans ?_ h₃
    module
  exact (show Mode (M.create f) from ⟨hz,h₂⟩).dual

theorem away (hf : f ∈ S) (hu : u ∈ S) (ho : ⟪f,u⟫_ℂ = 0) :
    apart (lowerOp M f) (M.create u) ∧ apart (lowerOp M f) (lowerOp M u) := by
  have ha := h.car f hf u hu
  rw [ho,zero_smul] at ha
  have hb := h.anti f u
  have hc := congrArg star ha
  have hd := congrArg star hb
  simp only [star_add,star_mul,star_star,star_zero] at hc hd
  unfold apart lowerOp
  rw [star_star]
  exact ⟨⟨eq_neg_of_add_eq_zero_left ((add_comm _ _).trans ha),eq_neg_of_add_eq_zero_left hb⟩,
    eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hd),
    eq_neg_of_add_eq_zero_left hc⟩

theorem output (hf : f ∈ S) (hn : ⟪f,f⟫_ℂ = 1) (hu : rest f u ∈ S) (hv : rest f v ∈ S)
    (b : Bool) :
    M.ω (reset (lowerOp M f) b (M.create v * lowerOp M u)) = prepared f b u v := by
  have hx := (h.away hf hv (rest_perp hn v)).1
  have hy := (h.away hf hu (rest_perp hn u)).2
  have hh := (h.mode hf hn).covariance b _ _ hx hy ⟪f,v⟫_ℂ ⟪u,f⟫_ℂ
  have h₁ : M.create (rest f v) + ⟪f,v⟫_ℂ • star (lowerOp M f) = M.create v := by
    rw [rest,map_sub,map_smul,lowerOp,star_star,sub_add_cancel]
  have h₂ : lowerOp M (rest f u) + ⟪u,f⟫_ℂ • lowerOp M f = lowerOp M u := by
    simp only [lowerOp,rest,map_sub,map_smul,star_sub,star_smul,Complex.star_def,
      inner_conj_symm,sub_add_cancel]
  rw [h₁,h₂] at hh
  rw [hh,map_add,map_smul,smul_eq_mul,prepared]
  unfold lowerOp
  rw [h.pair _ hu _ hv]
  cases b <;> simp [M.unit]

end VacuumOn

theorem reduced_positive {M : Rep} {a : M.A} (h : Mode a) (b : Bool) (Z : M.A) :
    ∃ t : ℝ, 0 ≤ t ∧ M.ω (reset a b (star Z * Z)) = t := by
  rw [← (dilation h b).2.2]
  let j : Fin 2 := if b then 1 else 0
  have he (i : Fin 2) := M.pos (Z * swapGate a i j)
  obtain ⟨s,hs,hX⟩ := he 0
  obtain ⟨t,ht,hY⟩ := he 1
  simp only [star_mul,mul_assoc] at hX hY
  refine ⟨s+t,add_nonneg hs ht,?_⟩
  change M.ω (∑ i, star (swapGate a i j) * (star Z * Z) * swapGate a i j) = _
  rw [Fin.sum_univ_two,map_add,Complex.ofReal_add]
  simp only [mul_assoc,hX,hY]

def tests (f : H) (S : Set H) := insert f (S ∪ rest f '' S)

theorem simultaneous (f : H) (hn : ⟪f,f⟫_ℂ = 1) (S : Set H) (hs : S.Finite) :
    ∃ M : Rep, VacuumOn M (tests f S) ∧ Mode (lowerOp M f) ∧
      ∀ b, reset (lowerOp M f) b 1 = 1 ∧
      (∀ Z, ∃ t : ℝ, 0 ≤ t ∧ M.ω (reset (lowerOp M f) b (star Z*Z)) = t) ∧
      (∀ u ∈ S, ∀ v ∈ S, M.ω (reset (lowerOp M f) b (M.create v * lowerOp M u)) =
        prepared f b u v) := by
  obtain ⟨M,h⟩ := finite_vacuum (tests f S) ((hs.union (hs.image (rest f))).insert f)
  have hf : f ∈ tests f S := mem_insert _ _
  have ht := h.mode hf hn
  have hi {u} (hu : u ∈ S) : rest f u ∈ tests f S :=
    mem_insert_of_mem _ (Or.inr (mem_image_of_mem _ hu))
  exact ⟨M,h,ht,fun b => ⟨ht.unital b,reduced_positive (M := M) ht b,
    fun _ hu _ hv => h.output hf hn (hi hu) (hi hv) b⟩⟩

end
end LightSheet.LocalReset
