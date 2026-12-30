module

public import Cutting.Degeneration.PhaseAction
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
public import Cutting.Degeneration.ProjectiveMoment
public import Cutting.Degeneration.HopfTransport

/-!
# The period-one generators of the projective action

Differentiate the action itself in each of its circle factors. Lifting
the path to the punctured vector space avoids choosing an affine chart
which would exclude one of the faces.
-/

@[expose] public noncomputable section

open scoped ContDiff Manifold
open Filter Topology
namespace Cutting.Degeneration.Hopf

variable {κ : Type*}

open scoped Classical

def factor (j : κ) (ζ : Circle) : κ → Circle := fun k => if k = j then ζ else 1

def timeFactor (j : κ) (t : ℝ) : κ → Circle :=
  factor j (Circle.exp (2 * Real.pi * t))

@[simp] theorem timeFactor_zero (j : κ) : timeFactor j 0 = 1 := by
  funext k
  simp [timeFactor, factor]

theorem timeFactor_add (j : κ) (s t : ℝ) :
    timeFactor j (s+t) = timeFactor j s * timeFactor j t := by
  funext k
  by_cases h : k = j <;> simp [timeFactor, factor, h, mul_add, Circle.exp_add]

theorem timeFactor_one (j : κ) : timeFactor j 1 = 1 := by
  have h : Circle.exp (2 * Real.pi) = 1 := by
    apply Circle.ext
    simp [Circle.coe_exp, Complex.exp_two_pi_mul_I]
  funext k
  simp [timeFactor, factor, h]

theorem timeFactor_periodic (j : κ) : Function.Periodic (timeFactor j) 1 := by
  intro t
  rw [timeFactor_add, timeFactor_one, mul_one]

private theorem phase_deriv (z : ℂ) :
    HasDerivAt (fun t : ℝ => (Circle.exp (2 * Real.pi * t) : ℂ) * z)
      ((2 * Real.pi : ℂ) * Complex.I * z) 0 := by
  have h := (((Complex.ofRealCLM.hasDerivAt (x := 0)).const_mul (2 * Real.pi : ℂ)).mul_const
    Complex.I).cexp.mul_const z
  simpa [Circle.coe_exp, Complex.ofRealCLM_apply] using h

variable [Fintype κ]

theorem turn_deriv (j : κ) (z : V κ) :
    HasDerivAt (fun t => turn (timeFactor j t) z) (spin j z) 0 := by
  change HasDerivAt (fun t => (z.1, fun k => (timeFactor j t k : ℂ) * z.2 k))
    (0, (spin j z).2) 0
  refine (hasDerivAt_const (0 : ℝ) z.1).prodMk (hasDerivAt_pi.mpr ?_)
  intro k
  by_cases h : k = j
  · simpa only [timeFactor, factor, spin, ite_eq_left h] using phase_deriv (z.2 k)
  · simp only [timeFactor, factor, spin, ite_eq_right h]
    exact hasDerivAt_const _ _

/-- This gives the actual generator on every chart in which the
starting point lies, including a point on the hyperplane at infinity. -/
theorem toricRotate_deriv (i : Option κ) (w : κ → ℂ) (j : κ) :
    HasDerivAt (fun t => chartCoord i (toricRotate (timeFactor j t) (chartPoint i w)))
      (spinChart i j w) 0 := by
  let z := chartLift i w
  have hi : (swapCoord i z).1 ≠ 0 := by simp [z]
  have he : (fun t => chartCoord i (toricRotate (timeFactor j t) (chartPoint i w))) =
      dehom i ∘ (fun t => turn (timeFactor j t) z) := by
    funext t
    rw [chartPoint, toricRotate_mk, chartCoord_mk]
    rfl
  rw [he]
  have hd : DifferentiableAt ℝ (dehom i) (turn (timeFactor j 0) z) := by
    rw [timeFactor_zero, turn_one]
    exact (dehom_contDiffAt i hi).differentiableAt (by simp)
  have H := hd.hasFDerivAt.comp_hasDerivAt 0 (turn_deriv j z)
  rw [timeFactor_zero, turn_one] at H
  exact H

end Cutting.Degeneration.Hopf

/-!
## Smoothness of the projective action, including the faces

We allow both the circle factors and the point to vary. On the group
side we test smoothness in the ambient complex coordinates of the unit
circles. On the projective side we use the affine atlas of the reduction.
-/

open scoped ContDiff Manifold
open Filter Topology
namespace Cutting.Degeneration.Hopf

variable {κ : Type*} [Fintype κ]

/-- Joint continuity in the group element and the point. -/
theorem toricRotate_continuous (κ : Type*) [Fintype κ] :
    Continuous (fun x : (κ → Circle) × Projectivization ℂ (V κ) => toricRotate x.1 x.2) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨i,hi⟩ := exists_swapCoord_fst x.2.rep_ne_zero
  have hx : x.2 ∈ chartDomain i := hi
  have hw := (chartCoord_continuousOn i).continuousAt ((isOpen_chartDomain i).mem_nhds hx)
  let z := fun y : (κ → Circle) × Projectivization ℂ (V κ) =>
    turn y.1 (chartLift i (chartCoord i y.2))
  have hg : Continuous (fun y : (κ → Circle) × Projectivization ℂ (V κ) =>
      fun j => (y.1 j : ℂ)) :=
    continuous_pi fun j => continuous_subtypeVal.comp ((continuous_apply j).comp continuous_fst)
  have hz : ContinuousAt z x := (diagonal_smooth κ).continuous.continuousAt.comp
    (hg.continuousAt.prodMk ((chartLift_contDiff i).continuous.continuousAt.comp
      (hw.comp continuousAt_snd)))
  have hn (y) : z y ≠ 0 := turn_ne_zero _ (chartLift_ne_zero i _)
  have hv : ContinuousAt (fun y => (⟨z y,hn y⟩ : {v : V κ // v ≠ 0})) x := by
    exact (tendsto_subtype_rng (f := fun y => (⟨z y, hn y⟩ : {v : V κ // v ≠ 0}))
      (l := 𝓝 x) (x := ⟨z x, hn x⟩)).mpr hz
  have H : ContinuousAt (fun y => Projectivization.mk ℂ (z y) (hn y)) x :=
    (Projectivization.continuous_mk' (K := ℂ) (V := V κ)).continuousAt.comp hv
  refine H.congr ?_
  filter_upwards [continuousAt_snd.preimage_mem_nhds ((isOpen_chartDomain i).mem_nhds hx)]
    with y hy
  exact (toricRotate_mk _ _ _).symm.trans
    (congrArg (toricRotate y.1) ((affineChart i).left_inv hy))

/-- Smoothness in jointly varying phases and affine initial data. -/
theorem toricRotate_smooth_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → κ → Circle} {f : E → Projectivization ℂ (V κ)} {x : E}
    (hg : ContDiffAt ℝ ∞ (fun y j => (g y j : ℂ)) x)
    (hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,κ → ℂ) ∞ f x) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,κ → ℂ) ∞ (fun y => toricRotate (g y) (f y)) x := by
  obtain ⟨i,hi⟩ := exists_swapCoord_fst (f x).rep_ne_zero
  have hx : f x ∈ chartDomain i := hi
  have hw : ContDiffAt ℝ ∞ (chartCoord i ∘ f) x :=
    contMDiffAt_iff_contDiffAt.mp (((chartCoord_contMDiffOn i).contMDiffAt
      ((isOpen_chartDomain i).mem_nhds hx)).comp x hf)
  let z := fun y => turn (g y) (chartLift i (chartCoord i (f y)))
  have hz : ContDiffAt ℝ ∞ z x := (diagonal_smooth κ).contDiffAt.comp x
    (hg.prodMk ((chartLift_contDiff i).contDiffAt.comp x hw))
  have hn (y) : z y ≠ 0 := turn_ne_zero _ (chartLift_ne_zero i _)
  obtain ⟨j,hj⟩ := exists_swapCoord_fst (hn x)
  have hv := (dehom_contDiffAt j hj).comp x hz
  refine ((chartPoint_contMDiff j (dehom j (z x))).comp x
    (contMDiffAt_iff_contDiffAt.mpr hv)).congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun y => (swapCoord j (z y)).1) x :=
    ((swapCoord j).continuous.continuousAt.comp hz.continuousAt).fst
  filter_upwards [hf.continuousAt ((isOpen_chartDomain i).mem_nhds hx),
    hc.eventually_ne hj] with y hy hy'
  have he : chartPoint i (chartCoord i (f y)) = f y := (affineChart i).left_inv hy
  exact (congrArg (toricRotate (g y)) he.symm).trans
    ((toricRotate_mk _ _ _).trans (chartPoint_dehom j (z y) (hn y) hy').symm)

theorem toricRotate_smooth (g : κ → Circle) :
    ContMDiff 𝓘(ℝ,κ → ℂ) 𝓘(ℝ,κ → ℂ) ∞ (toricRotate g) := by
  intro p
  obtain ⟨i,hi⟩ := exists_swapCoord_fst p.rep_ne_zero
  have hx : p ∈ chartDomain i := hi
  have hs := toricRotate_smooth_lift (g := fun _ => g)
    contDiffAt_const (chartPoint_contMDiff i (chartCoord i p))
  refine (hs.comp p ((chartCoord_contMDiffOn i).contMDiffAt
    ((isOpen_chartDomain i).mem_nhds hx))).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_chartDomain i).mem_nhds hx] with q hq
  exact congrArg (toricRotate g) ((affineChart i).left_inv hq).symm

end Cutting.Degeneration.Hopf

/-!
## Conjugation in projective coordinates

For either of the two joint orbit spaces the presentation P supplies
a verified smooth atlas. We can use it to write the action on the
orbit space itself and compute its generators on all charts.
-/

open scoped ContDiff Manifold
open Filter Topology
namespace Cutting.Degeneration.Hopf

variable {κ : Type*} [Fintype κ]

variable {X : Type*} [TopologicalSpace X]
variable (P : X ≃ₜ Projectivization ℂ (V κ))

def modelAction (g : κ → Circle) (a : X) : X := P.symm (toricRotate g (P a))

def modelMoment (r : ℝ) (a : X) : κ → ℝ := toricMoment r (P a)

def modelChart (i : Option κ) (w : κ → ℂ) : X := P.symm (chartPoint i w)

omit [Fintype κ] in
theorem modelAction_apply (g : κ → Circle) (a : X) :
    P (modelAction P g a) = toricRotate g (P a) := P.apply_symm_apply _

omit [Fintype κ] in
theorem modelAction_one (a : X) : modelAction P 1 a = a := by
  rw [modelAction, toricRotate_one, P.symm_apply_apply]

omit [Fintype κ] in
theorem modelAction_mul (g h : κ → Circle) (a : X) :
    modelAction P (g*h) a = modelAction P g (modelAction P h a) := by
  apply P.injective
  rw [modelAction_apply, modelAction_apply, modelAction_apply, toricRotate_mul]

theorem modelAction_continuous :
    Continuous (fun z : (κ → Circle) × X => modelAction P z.1 z.2) :=
  P.symm.continuous.comp ((toricRotate_continuous κ).comp
    (continuous_fst.prodMk (P.continuous.comp continuous_snd)))

/-- Smoothness for varying circle factors, tested by their complex coordinates. -/
theorem modelAction_smooth_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → κ → Circle} {f : E → X} {x : E}
    (hg : ContDiffAt ℝ ∞ (fun y j => (g y j : ℂ)) x) :
    letI := transportAtlas (κ → ℂ) P
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,κ → ℂ) ∞ f x →
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,κ → ℂ) ∞ (fun y => modelAction P (g y) (f y)) x := by
  let _ := transportAtlas (κ → ℂ) P
  intro hf
  let e := transportDiffeomorph (κ → ℂ) P
  have hp : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,κ → ℂ) ∞ (P ∘ f) x :=
    e.contMDiff.contMDiffAt.comp x hf
  exact e.symm.contMDiff.contMDiffAt.comp x (toricRotate_smooth_lift hg hp)

theorem modelAction_smooth (g : κ → Circle) :
    letI := transportAtlas (κ → ℂ) P
    ContMDiff 𝓘(ℝ,κ → ℂ) 𝓘(ℝ,κ → ℂ) ∞ (modelAction P g) := by
  let _ := transportAtlas (κ → ℂ) P
  let e := transportDiffeomorph (κ → ℂ) P
  exact e.symm.contMDiff.comp ((toricRotate_smooth g).comp e.contMDiff)

theorem modelMoment_smooth (r : ℝ) :
    letI := transportAtlas (κ → ℂ) P
    ContMDiff 𝓘(ℝ,κ → ℂ) 𝓘(ℝ,κ → ℝ) ∞ (modelMoment P r) := by
  let _ := transportAtlas (κ → ℂ) P
  exact (toricMoment_smooth κ r).comp (transportDiffeomorph (κ → ℂ) P).contMDiff

theorem modelMoment_range {r : ℝ} (hr : 0 < r) :
    Set.range (modelMoment P r) = momentSimplex κ r := by
  change Set.range (toricMoment r ∘ P) = _
  rw [Set.range_comp, P.surjective.range_eq, Set.image_univ, toricMoment_range κ hr]

theorem modelMoment_chart (r : ℝ) (i : Option κ) (w : κ → ℂ) :
    modelMoment P r (modelChart P i w) = toricMoment r (chartPoint i w) := by
  rw [modelMoment, modelChart, P.apply_symm_apply]

theorem modelAction_chart (g : κ → Circle) (i : Option κ) (w : κ → ℂ) :
    P (modelAction P g (modelChart P i w)) = toricRotate g (chartPoint i w) := by
  rw [modelAction_apply, modelChart, P.apply_symm_apply]

theorem modelAction_deriv (i : Option κ) (w : κ → ℂ) (j : κ) :
    HasDerivAt (fun t => chartCoord i (P (modelAction P (timeFactor j t) (modelChart P i w))))
      (spinChart i j w) 0 := by
  simp only [modelAction_chart]
  exact toricRotate_deriv i w j

end Cutting.Degeneration.Hopf
