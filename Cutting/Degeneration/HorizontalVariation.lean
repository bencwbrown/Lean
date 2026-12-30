module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Horizontal transport for a pulled back two-form

Let φ parametrise a family in a vector space with constant skew
pairing B. The derivative of B(dφ V,dφ v) in a direction u contains
a second derivative of φ. The same term appears with opposite sign
after exchanging u and v. This proves the vertical Lie derivative
identity directly, with no choice of extensions of the variations.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {φ : E → F} {V : E → E} {b : E}

/-- Ambient representative of the chart field. -/
def pushedField (φ : E → F) (V : E → E) (x : E) : F :=
  fderiv ℝ φ x (V x)

private theorem horizontal_differential (B : F →L[ℝ] F →L[ℝ] ℝ)
    (hφ : ContDiffAt ℝ ∞ φ b) (hV : DifferentiableAt ℝ V b) (u v : E)
    (hv : ∀ᶠ x in 𝓝 b, B (pushedField φ V x) (fderiv ℝ φ x v) = 0) :
    B (fderiv ℝ (pushedField φ V) b u) (fderiv ℝ φ b v) +
      B (pushedField φ V b) (fderiv ℝ (fderiv ℝ φ) b u v) = 0 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) b :=
    (hφ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hW : DifferentiableAt ℝ (pushedField φ V) b := hd.clm_apply hV
  have he := (B.hasFDerivAt.comp b hW.hasFDerivAt).clm_apply
    (hd.hasFDerivAt.clm_apply (hasFDerivAt_const v b))
  have h := DFunLike.congr_fun
    (he.unique ((hasFDerivAt_const (0 : ℝ) b).congr_of_eventuallyEq hv)) u
  simpa only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add,
    Function.comp_apply, add_comm] using h

/-- A variation pushed into the ambient space has derivative d(dφ V)·u. -/
private theorem pushed_variation {p u : ℝ → E} {t : ℝ}
    (hφ : ContDiffAt ℝ ∞ φ (p t)) (hV : DifferentiableAt ℝ V (p t))
    (hp : HasDerivAt p (V (p t)) t)
    (hu : HasDerivAt u (fderiv ℝ V (p t) (u t)) t) :
    HasDerivAt (fun s => fderiv ℝ φ (p s) (u s))
      (fderiv ℝ (pushedField φ V) (p t) (u t)) t := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) (p t) :=
    (hφ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have he := (hd.hasFDerivAt.comp_hasDerivAt t hp).clm_apply hu
  rw [(hφ.isSymmSndFDerivAt (by simp)).eq (V (p t)) (u t), add_comm] at he
  rw [show pushedField φ V = (fun x => fderiv ℝ φ x (V x)) from rfl,
    fderiv_clm_apply hd hV]
  exact he

/-- Along the linearised ODE the pulled back pairing is stationary on
two vectors for which the contractions with V vanish locally. -/
theorem horizontal_variation (B : F →L[ℝ] F →L[ℝ] ℝ)
    (hB : ∀ X Y, B X Y = - B Y X) {p u v : ℝ → E} {t : ℝ}
    (hφ : ContDiffAt ℝ ∞ φ (p t)) (hV : DifferentiableAt ℝ V (p t))
    (hp : HasDerivAt p (V (p t)) t)
    (hu : HasDerivAt u (fderiv ℝ V (p t) (u t)) t)
    (hv : HasDerivAt v (fderiv ℝ V (p t) (v t)) t)
    (h₁ : ∀ᶠ x in 𝓝 (p t), B (pushedField φ V x) (fderiv ℝ φ x (u t)) = 0)
    (h₂ : ∀ᶠ x in 𝓝 (p t), B (pushedField φ V x) (fderiv ℝ φ x (v t)) = 0) :
    HasDerivAt (fun s => B (fderiv ℝ φ (p s) (u s)) (fderiv ℝ φ (p s) (v s))) 0 t := by
  have h₃ := horizontal_differential B hφ hV (u t) (v t) h₂
  have h₄ := horizontal_differential B hφ hV (v t) (u t) h₁
  rw [(hφ.isSymmSndFDerivAt (by simp)).eq (v t) (u t)] at h₄
  have he := (B.hasFDerivAt.comp_hasDerivAt t (pushed_variation hφ hV hp hu)).clm_apply
    (pushed_variation hφ hV hp hv)
  simp only [Function.comp_apply] at he
  rw [hB (fderiv ℝ φ (p t) (u t)), ← sub_eq_add_neg,
    add_right_cancel (h₃.trans h₄.symm), sub_self] at he
  exact he

end Cutting.Degeneration.Transport
