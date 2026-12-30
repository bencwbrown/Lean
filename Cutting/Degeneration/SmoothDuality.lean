module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.FinCases

/-!
# Smooth dependence of the inverse pairing

The coefficients of the contraction map depend linearly on the
two-form. At any point where the form is nondegenerate, inversion
is smooth on a neighbourhood. Hence so is the solution of the
contraction equation, with no prior regularity assumed of the solution.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped ContDiff

namespace Cutting.Degeneration.Transport

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

private def pairingMap :
    (F [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] F →L[ℝ] (F →L[ℝ] ℝ) :=
  (continuousMultilinearCurryFin1 ℝ F (F →L[ℝ] ℝ)).toLinearIsometry.toContinuousLinearMap ∘L
    (continuousMultilinearCurryRightEquiv' ℝ 1 F ℝ).toLinearIsometry.toContinuousLinearMap ∘L
      ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ

private theorem pairingMap_apply (A : F [⋀^Fin 2]→L[ℝ] ℝ) (u w : F) :
    pairingMap A u w = A ![u,w] := by
  change A (Fin.snoc (Fin.snoc 0 u) w) = _
  congr 1
  funext i
  fin_cases i <;> rfl

variable [FiniteDimensional ℝ F]

set_option backward.isDefEq.respectTransparency.types false in
theorem smooth_pairing_inverse {Ω : F → F [⋀^Fin 2]→L[ℝ] ℝ}
    {a : F → F →L[ℝ] ℝ} {v : F → F} {z : F}
    (hΩ : ContDiffAt ℝ ∞ Ω z) (ha : ContDiffAt ℝ ∞ a z)
    (nd : ∀ u : F, (∀ w : F, Ω z ![u,w] = 0) → u = 0)
    (h : ∀ᶠ y in 𝓝 z, ∀ w : F, Ω y ![v y,w] = a y w) :
    ContDiffAt ℝ ∞ v z := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  let B := fun y => pairingMap (Ω y)
  have hC : ContDiff ℝ ∞ (pairingMap (F := F)) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := F [⋀^Fin 2]→L[ℝ] ℝ)
      (F := F →L[ℝ] F →L[ℝ] ℝ) (pairingMap (F := F))
  have hB : ContDiffAt ℝ ∞ B z := hC.contDiffAt.comp z hΩ
  have hi : Function.Injective (B z).toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    apply nd
    intro w
    rw [← pairingMap_apply]
    exact DFunLike.congr_fun hu w
  have hd : Module.finrank ℝ F = Module.finrank ℝ (F →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (F →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (F →L[ℝ] ℝ)).finrank_eq,
      Module.finrank_linearMap_self]
  have inv : (B z).IsInvertible :=
    ⟨((B z).toLinearMap.linearEquivOfInjective hi hd).toContinuousLinearEquiv,rfl⟩
  have hs : ContDiffAt ℝ ∞ (fun y => (B y).inverse (a y)) z :=
    (inv.contDiffAt_map_inverse.comp z hB).clm_apply ha
  apply hs.congr_of_eventuallyEq
  filter_upwards [h,hB.continuousAt.eventually inv.eventually_nhds] with y hy hy'
  apply Eq.symm
  apply hy'.inverse_apply_eq.mpr
  exact ContinuousLinearMap.ext fun w => (hy w).symm.trans (pairingMap_apply _ _ _).symm

end Cutting.Degeneration.Transport
