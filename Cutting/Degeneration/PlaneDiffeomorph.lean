module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A smooth inverse on the complex plane

A smooth bijection with injective real derivative has a smooth global
inverse. At each point the inverse function theorem gives a smooth local
inverse, and the inverse of the bijection agrees with it nearby.
-/

@[expose] public noncomputable section

open scoped Manifold ContDiff
namespace Cutting.Degeneration

variable (f : ℂ → ℂ) (hs : ContDiff ℝ ∞ f) (hb : Function.Bijective f)
  (hi : ∀ q, Function.Injective (fderiv ℝ f q))

include hs hi in
theorem planeInverse_contDiff : ContDiff ℝ ∞ (Equiv.ofBijective f hb).symm := by
  rw [contDiff_iff_contDiffAt]
  intro z
  obtain ⟨q, rfl⟩ := hb.surjective z
  let e : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ f q).toLinearMap (hi q)).toContinuousLinearEquiv
  have hd : HasFDerivAt f (e : ℂ →L[ℝ] ℂ) q :=
    (hs.differentiable (by simp) q).hasFDerivAt
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  apply (hs.contDiffAt.to_localInverse hd hn).congr_of_eventuallyEq
  exact (hs.contDiffAt.hasStrictFDerivAt hd hn).localInverse_unique
    (Filter.Eventually.of_forall fun w => (Equiv.ofBijective f hb).symm_apply_apply w)

/-- The real diffeomorphism with prescribed forward map. -/
def planeDiffeomorph (hs : ContDiff ℝ ∞ f) (hb : Function.Bijective f)
    (hi : ∀ q, Function.Injective (fderiv ℝ f q)) : ℂ ≃ₘ[ℝ] ℂ where
  toEquiv := Equiv.ofBijective f hb
  contMDiff_toFun := hs.contMDiff
  contMDiff_invFun := (planeInverse_contDiff f hs hb hi).contMDiff

@[simp] theorem planeDiffeomorph_apply (q : ℂ) :
    planeDiffeomorph f hs hb hi q = f q := rfl

theorem planeDiffeomorph_symm_contDiff :
    ContDiff ℝ ∞ (planeDiffeomorph f hs hb hi).symm :=
  (planeDiffeomorph f hs hb hi).symm.contDiff

end Cutting.Degeneration
