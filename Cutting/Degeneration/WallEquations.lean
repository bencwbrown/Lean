module

public import Cutting.Degeneration.JointSubmersion
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# The complex family equations at arbitrary balances

For positive time we keep the axis coordinate, so the codomain of
the defining map is fixed even at zeros of pairs. The differential
is obtained by retaining the first two equations of the joint rank
calculation. There is no real moment condition on these velocities.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def wallEq (L : Axis κ →L[ℂ] (ι → ℂ)) (x : Graph ι κ) : (ι → ℂ) × (κ → ℂ) :=
  (products x.1 - L x.2, link x)

def wallD (L : Axis κ →L[ℂ] (ι → ℂ)) (x : Graph ι κ) :=
  fderiv ℝ (wallEq L) x

theorem wallEq_complex (L : Axis κ →L[ℂ] (ι → ℂ)) :
    ContDiff ℂ ∞ (wallEq L) := by
  have hp := (products_smooth (ι := ι) (κ := κ)).comp (contDiff_fst (F := Axis κ))
  have ht : ContDiff ℂ ∞ (link (ι := ι) (κ := κ)) := by
    unfold link
    fun_prop
  exact (hp.sub (L.contDiff.comp contDiff_snd)).prodMk ht

theorem wallEq_smooth (L : Axis κ →L[ℂ] (ι → ℂ)) :
    ContDiff ℝ ∞ (wallEq L) :=
  (wallEq_complex L).restrict_scalars ℝ

theorem wallD_smooth (L : Axis κ →L[ℂ] (ι → ℂ)) :
    ContDiff ℝ ∞ (wallD L) :=
  (wallEq_smooth L).fderiv_right (by simp)

theorem wallD_apply (L : Axis κ →L[ℂ] (ι → ℂ)) (x V : Graph ι κ) :
    wallD L x V =
      ((fun i => x.1.2.1 i * V.1.2.2.1 i + x.1.2.2.1 i * V.1.2.1 i) - L V.2,
        V.2.2 - (x.1.1 • (V.2.2 + V.1.2.2.2.1) + V.1.1 • (x.2.2 + x.1.2.2.2.1))) := by
  have H := ((systemMap_smooth L).differentiable (by simp) x).hasFDerivAt
  have he := H.fst.fst.prodMk H.fst.snd.fst
  have h := systemMap_fderiv L x V
  rw [wallD]
  erw [he.fderiv]
  exact congrArg (fun p : Equations ι κ × ℂ => (p.1.1,p.1.2.1)) h

theorem wallD_I (L : Axis κ →L[ℂ] (ι → ℂ)) (x V : Graph ι κ) :
    wallD L x (Complex.I • V) = Complex.I • wallD L x V := by
  have h := (wallEq_complex L).differentiable (by simp) x
  rw [wallD, (h.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact map_smul (fderiv ℂ (wallEq L) x) Complex.I V

end Cutting.Degeneration.Transport

