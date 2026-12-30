module

public import Cutting.Degeneration.FSCharts
public import Cutting.Degeneration.FubiniStudy
public import Cutting.Degeneration.HopfAtlas
public import Cutting.Degeneration.HopfOrbit
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The smooth structure on the quotient

Test smoothness by smooth local lifts to the original level, before
the radial change of coordinates. This criterion identifies the smooth
structure on the space of orbits independently of any choice of atlas.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Hopf

variable {κ : Type*} [Fintype κ]

open Cutting.Hypertoric
open scoped Manifold
open Filter Topology

variable {ι : Type*} [Fintype ι] [Nonempty ι] {ℓ : ι → ℝ} {c : ι → ℂ} {d : ℝ}
  (h : RegularLevel ℓ d) (hc : ∀ i, c i ≠ 0)

/-- A section in the original coordinates, defined over a whole affine chart. -/
def centralLift (h : RegularLevel ℓ d) (hc : ∀ i, c i ≠ 0)
    (i : Option κ) (w : κ → ℂ) : centralLevel κ ℓ c d :=
  (levelHomeo κ h hc).symm
    ⟨sphereSection (d - realSlack ℓ) i w, sphereSection_level (sub_pos.mpr h.1) i w⟩

theorem centralLift_smooth (i : Option κ) :
    ContDiff ℝ ∞ (fun w => (centralLift h hc i w).val) :=
  (radialProduct κ h.2 hc).symm.contDiff.comp
    (sphereSection_smooth (sub_pos.mpr h.1) i)

theorem centralLift_radial (i : Option κ) (w : κ → ℂ) :
    radialProduct κ h.2 hc (centralLift h hc i w).val =
      sphereSection (d - realSlack ℓ) i w :=
  (radialProduct κ h.2 hc).apply_symm_apply _

theorem centralLift_projects (i : Option κ) (w : κ → ℂ) :
    centralHomeo κ h hc (orbitMk (centralLift h hc i w)) = chartPoint i w := by
  let z : level κ (d - realSlack ℓ) :=
    ⟨sphereSection (d - realSlack ℓ) i w, sphereSection_level (sub_pos.mpr h.1) i w⟩
  change hopfHomeo κ (sub_pos.mpr h.1)
    (orbitMk ((levelHomeo κ h hc) ((levelHomeo κ h hc).symm z))) = _
  rw [Homeomorph.apply_symm_apply]
  exact sphereSection_projects (sub_pos.mpr h.1) i w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local smooth lift through the quotient map. The level has its
subspace smooth structure in the original ambient coordinates. -/
def HasLocalLift (f : E → Orbit (centralLevel κ ℓ c d)) (x : E) : Prop :=
  ∃ g : E → centralLevel κ ℓ c d, ContDiffAt ℝ ∞ (fun y => (g y).val) x ∧
    ∀ᶠ y in 𝓝 x, orbitMk (g y) = f y

/-- A map to the orbit space is smooth at x exactly when its
projective image is smooth there, using local lifts on the orbit side. -/
theorem central_smooth_iff (f : E → Orbit (centralLevel κ ℓ c d)) (x : E) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, κ → ℂ) ∞ (centralHomeo κ h hc ∘ f) x ↔ HasLocalLift f x := by
  let e := centralHomeo κ h hc
  constructor
  · intro hf
    obtain ⟨i, hi⟩ := exists_swapCoord_fst (e (f x)).rep_ne_zero
    have hx : (e ∘ f) x ∈ chartDomain i := hi
    have ha := (chartCoord_contMDiffOn i).contMDiffAt ((isOpen_chartDomain i).mem_nhds hx)
    have hw : ContDiffAt ℝ ∞ (chartCoord i ∘ (e ∘ f)) x :=
      contMDiffAt_iff_contDiffAt.mp (ha.comp x hf)
    refine ⟨fun y => centralLift h hc i (chartCoord i (e (f y))),
      (centralLift_smooth h hc i).contDiffAt.comp x hw, ?_⟩
    filter_upwards [hf.continuousAt ((isOpen_chartDomain i).mem_nhds hx)] with y hy
    apply e.injective
    exact (centralLift_projects h hc i _).trans ((affineChart i).left_inv hy)
  · rintro ⟨g, hg, he⟩
    let z : E → V κ := fun y => radialProduct κ h.2 hc (g y).val
    have hs : ContDiffAt ℝ ∞ z x :=
      (radialProduct κ h.2 hc).contDiff.contDiffAt.comp x hg
    have hz (y) : z y ≠ 0 := level_ne_zero (sub_pos.mpr h.1) (levelHomeo κ h hc (g y))
    obtain ⟨i, hi⟩ := exists_swapCoord_fst (hz x)
    have hw := (dehom_contDiffAt i hi).comp x hs
    refine ((chartPoint_contMDiff i (dehom i (z x))).comp x
      (contMDiffAt_iff_contDiffAt.mpr hw)).congr_of_eventuallyEq ?_
    have ht : ContinuousAt (fun y => (swapCoord i (z y)).1) x :=
      ((swapCoord i).continuous.continuousAt.comp hs.continuousAt).fst
    filter_upwards [he, ht.eventually_ne hi] with y hey hy
    change e (f y) = chartPoint i (dehom i (z y))
    rw [← hey]
    exact (centralHomeo_mk h hc (g y)).trans (chartPoint_dehom i (z y) (hz y) hy).symm

end Cutting.Degeneration.Hopf

/-!
## The reduced two-form at a regular residual value

Differentiate the actual cutting moment. Every lift in the kernel is
carried to a sphere tangent vector. In a projective chart the ambient
pairing on any two of these lifts is the scaled Fubini–Study pairing.
The explicit local sections give the converse calculation on all chart
vectors, so this property specifies the descended form uniquely.
-/

open scoped ContDiff
namespace Cutting.Degeneration.Hopf

variable {κ : Type*} [Fintype κ]

open Cutting.Hypertoric
open scoped Manifold
open Filter Topology

variable {ι : Type*} [Fintype ι] [Nonempty ι] {ℓ : ι → ℝ} {c : ι → ℂ} {d : ℝ}
  (h : RegularLevel ℓ d) (hc : ∀ i, c i ≠ 0)

/-- The level function in coordinates before the radial change. -/
def originalMoment (κ : Type*) [Fintype κ] (ℓ : ι → ℝ) (c : ι → ℂ) : V κ → ℝ :=
  cuttingMoment κ (centralMoment ℓ c ∘ Complex.normSq)

/-- The quotient map in affine coordinates on the open set where entry i is nonzero. -/
def projectCoord (h : RegularLevel ℓ d) (hc : ∀ i, c i ≠ 0) (i : Option κ) :
    V κ → (κ → ℂ) :=
  dehom i ∘ radialProduct κ h.2 hc

theorem projectCoord_mk (i : Option κ) (p : centralLevel κ ℓ c d) :
    chartCoord i (centralHomeo κ h hc (orbitMk p)) = projectCoord h hc i p.val := by
  rw [centralHomeo_mk]
  exact chartCoord_mk i _ (level_ne_zero (sub_pos.mpr h.1) (levelHomeo κ h hc p))

theorem originalMoment_fderiv (p u : V κ) :
    fderiv ℝ (originalMoment κ ℓ c) p u =
      (herm (radialProduct κ h.2 hc p) (fderiv ℝ (radialProduct κ h.2 hc) p u)).re := by
  let F := radialProduct κ h.2 hc
  have eq : originalMoment κ ℓ c = fun x => (2 : ℝ)⁻¹ * (sq ∘ F) x + realSlack ℓ := by
    funext x
    have ht := radialProduct_moment (κ := κ) h.2 hc x
    rw [cuttingMoment_standard] at ht
    unfold originalMoment
    dsimp only [Function.comp_apply, F]
    linarith
  have hd := (sq_contDiff.differentiable (by simp) (F p)).hasFDerivAt.comp p
    (F.contDiff.differentiable (by simp) p).hasFDerivAt
  rw [eq, ((hd.const_mul (2 : ℝ)⁻¹).add_const (realSlack ℓ)).fderiv]
  change (2 : ℝ)⁻¹ * (fderiv ℝ sq (F p) (fderiv ℝ F p u)) = _
  rw [sq_fderiv, inv_mul_cancel_left₀ two_ne_zero]

/-- Restrict the pullback of the original pair form to arbitrary
tangent vectors of the last level. This includes vertical vectors. -/
theorem central_pairing (p : centralLevel κ ℓ c d) (i : Option κ)
    (hi : (swapCoord i (radialProduct κ h.2 hc p.val)).1 ≠ 0) (u v : V κ)
    (hu : fderiv ℝ (originalMoment κ ℓ c) p.val u = 0)
    (hv : fderiv ℝ (originalMoment κ ℓ c) p.val v = 0) :
    productPlaneForm κ (centralPairForm ℓ c) p.val ![u, v] =
      (d - realSlack ℓ) * fsChart i (projectCoord h hc i p.val)
        ![fderiv ℝ (projectCoord h hc i) p.val u, fderiv ℝ (projectCoord h hc i) p.val v] := by
  let F := radialProduct κ h.2 hc
  have hp : sq (F p.val) = 2 * (d - realSlack ℓ) := (radial_mem_level h hc p.val).mpr p.property
  rw [originalMoment_fderiv h hc] at hu hv
  have he := congrFun (radialProduct_pullback (κ := κ) h.2 hc) p.val
  rw [← he, projectCoord, fderiv_comp p.val
    ((dehom_contDiffAt i hi).differentiableAt (by simp)) (F.contDiff.differentiable (by simp) _)]
  have hvec : (fderiv ℝ F p.val) ∘ ![u, v] =
      ![fderiv ℝ F p.val u, fderiv ℝ F p.val v] := by
    funext j
    fin_cases j <;> rfl
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hvec,
    sphere_pairing (sub_pos.mpr h.1) hp hu hv]
  exact congrArg ((d - realSlack ℓ) * ·)
    (fs_dehom i hi (fderiv ℝ F p.val u) (fderiv ℝ F p.val v)).symm

/-- In each affine chart the reduced form, defined by pulling the original
two-form along a section of the level, is precisely the scaled form. -/
theorem centralLift_pullback (i : Option κ) (w : κ → ℂ) :
    (productPlaneForm κ (centralPairForm ℓ c) (centralLift h hc i w).val).compContinuousLinearMap
      (fderiv ℝ (fun t => (centralLift h hc i t).val) w) =
      (d - realSlack ℓ) • fsChart i w := by
  let F := radialProduct κ h.2 hc
  let L := fun t => (centralLift h hc i t).val
  have hc' := fderiv_comp w (F.contDiff.differentiable (by simp) (L w))
    ((centralLift_smooth h hc i).differentiable (by simp) w)
  have he : F ∘ L = sphereSection (d - realSlack ℓ) i := funext (centralLift_radial h hc i)
  rw [he] at hc'
  have hp := congrFun (radialProduct_pullback (κ := κ) h.2 hc) (L w)
  rw [← hp]
  apply ContinuousAlternatingMap.ext
  intro b
  have hb : b = ![b 0, b 1] := by
    funext j
    fin_cases j <;> rfl
  rw [hb]
  change productPlaneForm κ standardForm (F (L w))
    (((fderiv ℝ F (L w)).comp (fderiv ℝ L w)) ∘ ![b 0, b 1]) =
      (d - realSlack ℓ) * fsChart i w ![b 0, b 1]
  rw [← hc', show F (L w) = _ from centralLift_radial h hc i w, fsChart_apply]
  exact sphereSection_pullback (sub_pos.mpr h.1) i w _ _

end Cutting.Degeneration.Hopf
