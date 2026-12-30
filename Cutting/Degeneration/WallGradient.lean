module

public import Cutting.Degeneration.ConstrainedDual
public import Cutting.Degeneration.WallTangents
public import Cutting.Degeneration.PositiveGradient
public import Cutting.Degeneration.BoundaryFlow
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Smooth gradient through changes in the set of zero pairs

The graph carries the pullback of the ambient metric. Its null space
is vertical and meets the tangent kernel trivially. We can therefore
solve for the gradient and multipliers together with a fixed size
linear system, and compare the result with the intrinsic gradient.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {p v : Ambient ι κ} {x V : Graph ι κ}

def graphMetric (ι κ : Type*) [Fintype ι] [Fintype κ] :=
  let P := ContinuousLinearMap.fst ℝ (Ambient ι κ) (Axis κ)
  (flatMetric ι κ).bilinearComp P P

def graphRe (ι κ : Type*) [Fintype ι] [Fintype κ] : Graph ι κ →L[ℝ] ℝ :=
  Complex.reCLM.comp ((ContinuousLinearMap.fst ℝ _ _).comp
    (ContinuousLinearMap.fst ℝ (Ambient ι κ) (Axis κ)))

def wallGrad (L : Axis κ →L[ℂ] (ι → ℂ)) (x : Graph ι κ) : Graph ι κ :=
  constrainedDual (graphMetric ι κ) (wallD L x) (graphRe ι κ)

private theorem graphMetric_pos (hL : Function.Injective L) :
    ∀ V, wallD L x V = 0 → V ≠ 0 → 0 < graphMetric ι κ V V :=
  fun _ hd hn => flatMetric_pos fun h => hn (wallD_vertical hL h hd)

theorem wallGrad_spec (hL : Function.Injective L) (hs : Function.Surjective (wallD L x)) :
    wallD L x (wallGrad L x) = 0 ∧
    ∀ V, wallD L x V = 0 → flatMetric ι κ (wallGrad L x).1 V.1 = V.1.1.re :=
  constrainedDual_spec hs (graphMetric_pos hL) (graphRe ι κ)

theorem wallGrad_smooth (hL : Function.Injective L) (hs : Function.Surjective (wallD L x)) :
    ContDiffAt ℝ ∞ (wallGrad L) x :=
  (constrainedDual_smooth hs (graphMetric_pos hL) (graphRe ι κ)).comp x
    (wallD_smooth L).contDiffAt

theorem wallGrad_eq (hL : Function.Injective L) (hp : p ∈ family L) (ht : p.1 ≠ 0)
    (hs : Function.Surjective (wallD L (graphLift hL p))) :
    (wallGrad L (graphLift hL p)).1 = familyGradient L p := by
  obtain ⟨hd,hg⟩ := wallGrad_spec hL hs
  refine IsFamilyGradient.unique ⟨wall_velocity ((graphLift_zero hL).mpr hp) hs hd, ?_⟩
    (positive_gradient_spec hL hp ht)
  intro v hv
  obtain ⟨V,hV,rfl⟩ := wall_lift_velocity hL hv
  exact hg V hV

theorem wallGrad_pos (hL : Function.Injective L) (ht : x.1.1 ≠ 0)
    (hs : Function.Surjective (wallD L x)) :
    0 < flatMetric ι κ (wallGrad L x).1 (wallGrad L x).1 := by
  obtain ⟨V,hV,h₁⟩ := wallD_lift L ht
  have he := (wallGrad_spec hL hs).2 V hV
  apply flatMetric_pos
  intro h
  simp [h,h₁] at he

theorem wallGrad_parameter (hL : Function.Injective L) (hs : Function.Surjective (wallD L x)) :
    (wallGrad L x).1.1 = (flatMetric ι κ (wallGrad L x).1 (wallGrad L x).1 : ℂ) := by
  obtain ⟨hd,hg⟩ := wallGrad_spec hL hs
  apply Complex.ext
  · exact (hg _ hd).symm
  · let u := (wallGrad L x).1
    have ha := hg (Complex.I • wallGrad L x) (by rw [wallD_I, hd, smul_zero])
    change flatMetric ι κ u (Complex.I • u) = (Complex.I * u.1).re at ha
    have hb := flatMetric_I u (Complex.I • u)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg,
      flatMetric_symm _ u, ha] at hb
    simp only [Complex.I_mul_re, neg_neg] at hb
    change u.1.im = (↑(flatMetric ι κ u u) : ℂ).im
    rw [Complex.ofReal_im]
    linarith

end Cutting.Degeneration.Transport
