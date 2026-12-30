module

public import Cutting.Degeneration.RadialDensity
public import Cutting.Degeneration.PlaneForm
public import Cutting.Degeneration.PlaneDiffeomorph

/-!
# The radial symplectomorphism on the full central plane

The density with respect to dx ∧ dy is B'(|q|²)/π. Its positivity
and the Cartesian Jacobian calculation give a smooth inverse even
at the origin. Both sides of the pullback identity are differential
forms in the sense of Mathlib's exterior derivative on normed spaces.
-/

@[expose] public noncomputable section

open scoped ContDiff Manifold
namespace Cutting.Degeneration

variable {ι : Type*} [Fintype ι] {ℓ : ι → ℝ} {c : ι → ℂ}

/-- Period-one reduced form in the Cartesian coordinate q.
The identity with the restriction of the pair forms is proved in
`PairReduction`. -/
def reducedForm (ℓ : ι → ℝ) (c : ι → ℂ) : ℂ → ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
  planeForm (fun q => areaDerivative ℓ c (Complex.normSq q) / Real.pi)

theorem reducedForm_apply (ℓ : ι → ℝ) (c : ι → ℂ) (q : ℂ) (v : Fin 2 → ℂ) :
    reducedForm ℓ c q v =
      areaDerivative ℓ c (Complex.normSq q) / Real.pi * planeDet (v 0) (v 1) := rfl

theorem reducedForm_contDiff (hl : ∀ i, ℓ i ≠ 0) (c : ι → ℂ) :
    ContDiff ℝ ∞ (reducedForm ℓ c) := by
  apply planeForm_contDiff
  refine contDiff_iff_contDiffAt.mpr fun q => ?_
  exact ((areaDerivative_contDiffAt hl c (Complex.normSq_nonneg q)).comp q
    normSq_contDiff.contDiffAt).div_const _

theorem reducedForm_closed (ℓ : ι → ℝ) (c : ι → ℂ) :
    extDeriv (reducedForm ℓ c) = 0 := planeForm_closed _

variable [Nonempty ι] (hl : ∀ i, ℓ i ≠ 0) (hc : ∀ i, c i ≠ 0)

include hl hc

theorem reducedForm_nondegenerate (q u : ℂ) (hu : ∀ v : ℂ, reducedForm ℓ c q ![u, v] = 0) :
    u = 0 :=
  planeForm_nondegenerate _ q
    (div_pos (areaDerivative_pos hl hc (Complex.normSq_nonneg q)) Real.pi_pos).ne' u hu

theorem radialMap_contDiff : ContDiff ℝ ∞ (radialMap ℓ c) :=
  radialDilation_contDiff (radialScale ℓ c) fun _ ht => radialScale_contDiffAt hl hc ht

theorem radialMap_fderiv_zero (u : ℂ) :
    fderiv ℝ (radialMap ℓ c) 0 u =
      (Real.sqrt (∑ i, Complex.normSq (c i) / (2 * |ℓ i|)) : ℂ) * u := by
  have h := radialDilation_fderiv_zero (radialScale ℓ c) u
    ((radialScale_contDiffAt hl hc le_rfl).differentiableAt (by simp))
  rw [radialScale, radialScaleSq_zero, radialSqrt_eq_sqrt] at h
  exact h

theorem radialMap_det (q u v : ℂ) :
    planeDet (fderiv ℝ (radialMap ℓ c) q u) (fderiv ℝ (radialMap ℓ c) q v) =
      2 * areaDerivative ℓ c (Complex.normSq q) * planeDet u v :=
  (radialDilation_det (radialScale ℓ c) q u v
    ((radialScale_contDiffAt hl hc (Complex.normSq_nonneg q)).differentiableAt (by simp))).trans
    (congrArg (· * planeDet u v) (radialScale_deriv_identity hl hc (Complex.normSq_nonneg q)))

/-- Equality of the pullback and the reduced form, including q = 0. -/
theorem radialMap_pullback :
    (fun q => (standardForm (radialMap ℓ c q)).compContinuousLinearMap
      (fderiv ℝ (radialMap ℓ c) q)) = reducedForm ℓ c := by
  funext q
  apply ContinuousAlternatingMap.ext
  intro v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, standardForm_apply,
    reducedForm_apply, Function.comp_apply, Function.comp_apply, radialMap_det hl hc]
  ring

theorem radialMap_fderiv_injective (q : ℂ) :
    Function.Injective (fderiv ℝ (radialMap ℓ c) q) := by
  intro u v huv
  have eq (w : ℂ) : planeDet u w = planeDet v w := by
    apply mul_left_cancel₀ (mul_pos zero_lt_two
      (areaDerivative_pos hl hc (Complex.normSq_nonneg q))).ne'
    rw [← radialMap_det hl hc, ← radialMap_det hl hc, huv]
  exact Complex.ext (by simpa [planeDet] using eq Complex.I)
    (by simpa [planeDet] using eq 1)

/-- The actual smooth equivalence, with inverse smooth at every point. -/
def radialDiffeomorph (hl : ∀ i, ℓ i ≠ 0) (hc : ∀ i, c i ≠ 0) : ℂ ≃ₘ[ℝ] ℂ :=
  planeDiffeomorph (radialMap ℓ c) (radialMap_contDiff hl hc)
    (radialMap_bijective hl hc) (radialMap_fderiv_injective hl hc)

@[simp] theorem radialDiffeomorph_apply (q : ℂ) :
    radialDiffeomorph hl hc q = radialMap ℓ c q := rfl

end Cutting.Degeneration
