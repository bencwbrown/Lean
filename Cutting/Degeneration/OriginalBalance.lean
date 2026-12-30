module

public import Cutting.Degeneration.RotationRegular

/-!
# The residual differential in the original cut coordinates

The real moment before restriction to K records one difference
per pair. A residual velocity u changes these differences by U u.
The allowed velocities lie in the kernel of the joint differential
on the cotangent space times the cutting line.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι σ : Type}

def originalBalance (p : ((ι → ℂ) × (ι → ℂ)) × ℂ) : ι → ℝ :=
  fun i => coordMoment (p.1.1 i) - coordMoment (p.1.2 i)

variable [Fintype ι]

theorem originalBalance_smooth :
    ContDiff ℝ ∞ (originalBalance (ι := ι)) := by
  refine contDiff_pi.mpr fun i => ?_
  unfold originalBalance
  exact (coordMoment_contDiff.comp (by fun_prop)).sub (coordMoment_contDiff.comp (by fun_prop))

theorem originalBalance_fderiv (p v : ((ι → ℂ) × (ι → ℂ)) × ℂ) (i : ι) :
    fderiv ℝ originalBalance p v i = dot (p.1.1 i) (v.1.1 i) - dot (p.1.2 i) (v.1.2 i) := by
  have h := hasFDerivAt_id (𝕜 := ℝ) p
  have hz := hasFDerivAt_pi'.mp h.fst.fst
  have hw := hasFDerivAt_pi'.mp h.fst.snd
  have hd := coordMoment_contDiff.differentiable (by simp)
  have hb := hasFDerivAt_pi.mpr fun j =>
    ((hd _).hasFDerivAt.comp p (hz j)).sub ((hd _).hasFDerivAt.comp p (hw j))
  erw [hb.fderiv]
  exact congrArg₂ (· - ·) (coordMoment_dot _ _) (coordMoment_dot _ _)

theorem combinedCutMoment_differentiable (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    Differentiable ℝ (combinedCutMoment U) := by
  let _ : IsClosed (U.range : Set (ι → ℝ)) := U.range.isClosed_of_finiteDimensional
  exact ((hyperMoment_differentiable U).comp differentiable_fst).prodMk
    (((fibreRotationMoment_smooth.differentiable (by simp)).comp differentiable_fst).add
      ((coordMoment_contDiff.differentiable (by simp)).comp differentiable_snd))

/-- The value is attained and every residual velocity can be lifted
at every representative while keeping both moment maps fixed. -/
def OriginalResidualRegular (U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) (lam : ι → ℤ)
    (d : ℝ) (x : σ → ℝ) : Prop :=
  (∃ p, combinedCutMoment U p = ((U.range.mkQ (fun i => (lam i : ℝ)), 0, 0), d) ∧
    originalBalance p = (fun i => U x i + (lam i : ℝ))) ∧
  ∀ p, combinedCutMoment U p = ((U.range.mkQ (fun i => (lam i : ℝ)), 0, 0), d) →
    originalBalance p = (fun i => U x i + (lam i : ℝ)) →
    ∀ u : σ → ℝ, ∃ v, fderiv ℝ (combinedCutMoment U) p v = 0 ∧
      fderiv ℝ originalBalance p v = U u

end Cutting.Degeneration.Transport
