module

public import Cutting.Degeneration.RotationRegular

/-!
# Smoothness of both systems of level equations

Each moment is a tuple of quadratic functions followed by the
continuous linear projection to the dual of the kernel torus.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι σ : Type} [Fintype ι]

local instance rangeClosed (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    IsClosed (U.range : Set (ι → ℝ)) := U.range.isClosed_of_finiteDimensional

theorem hyperMoment_smooth (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    ContDiff ℝ ∞ (hyperMoment U) := by
  let z : ι → ((ι → ℂ) × (ι → ℂ)) →L[ℝ] ℂ :=
    fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
  let w : ι → ((ι → ℂ) × (ι → ℂ)) →L[ℝ] ℂ :=
    fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  have hr := contDiff_pi.mpr (fun i =>
    (coordMoment_contDiff.comp (z i).contDiff).sub (coordMoment_contDiff.comp (w i).contDiff))
  have hp (i : ι) : ContDiff ℝ ∞ (fun p => z i p * w i p) :=
    (z i).contDiff.mul (w i).contDiff
  have hx := contDiff_pi.mpr (fun i => Complex.reCLM.contDiff.comp (hp i))
  have hy := contDiff_pi.mpr (fun i => Complex.imCLM.contDiff.comp (hp i))
  exact (U.range.mkQL.contDiff.comp hr).prodMk
    ((U.range.mkQL.contDiff.comp hx).prodMk (U.range.mkQL.contDiff.comp hy))

theorem combinedCutMoment_smooth (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    ContDiff ℝ ∞ (combinedCutMoment U) := by
  exact ((hyperMoment_smooth U).comp contDiff_fst).prodMk
    ((fibreRotationMoment_smooth.comp contDiff_fst).add
      (coordMoment_contDiff.comp contDiff_snd))

end Cutting.Degeneration.Transport
